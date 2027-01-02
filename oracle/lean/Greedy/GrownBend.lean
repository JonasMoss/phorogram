import Greedy.GrownLine

/-!
# The best cut of a bin on a slope

A bin that holds a point in the middle of a sloping stretch has a cut whose gain is of order w^3,
where w is its width. So the best cut gains as much, if the noise in the bin is small against w^2
(`best_quad`). If this cut is close to an end of the bin, the gain comes from noise, and the cut costs
w^3 (`best_cut`).
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {X : List ℝ} {A : Rule X} {l c r d : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ}

/-- A density between b and B with Lipschitz constant K on [0,1]. -/
structure Shape (f : ℝ → ℝ) (b B K : ℝ) : Prop where
  cont : Continuous f
  pos : 0 < b
  le_one : b ≤ 1
  one_le : 1 ≤ B
  lip_pos : 0 ≤ K
  lower : ∀ x ∈ Icc (0:ℝ) 1, b ≤ f x
  upper : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ B
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ K*|x-y|
  total : prim f 1 = 1

variable {b B K : ℝ}

theorem Shape.prim_low (h : Shape f b B K) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    b*(y-x) ≤ prim f y - prim f x := prim_ge h.cont h.lower hx hxy hy

theorem Shape.prim_high (h : Shape f b B K) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    prim f y - prim f x ≤ B*(y-x) := by
  rw [prim_sub h.cont]
  have := intervalIntegral.integral_mono_on (μ := volume) hxy (h.cont.intervalIntegrable _ _)
    intervalIntegrable_const fun z hz => h.upper z ⟨hx.trans hz.1, hz.2.trans hy⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The mean of f over an interval is close to any value of f nearby. -/
theorem Shape.mean (h : Shape f b B K) {x y z ρ : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hρ : ∀ t ∈ Icc x y, |t-z| ≤ ρ) :
    |prim f y - prim f x - f z*(y-x)| ≤ K*ρ*(y-x) := by
  rw [prim_sub h.cont]
  have e : (∫ t in x..y, f t) - f z*(y-x) = ∫ t in x..y, (f t - f z) := by
    rw [intervalIntegral.integral_sub (h.cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [e, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*ρ) fun t ht => ?_).trans
    (by rw [abs_of_nonneg (sub_nonneg.mpr hxy)])
  rw [uIoc_of_le hxy] at ht
  exact (h.lip t ⟨hx.trans ht.1.le, ht.2.trans hy⟩ z hz).trans
    (mul_le_mul_of_nonneg_left (hρ t ⟨ht.1.le, ht.2⟩) h.lip_pos)

/-- The signal of a cut. -/
theorem Shape.bend_le (h : Shape f b B K) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hc : Inside l c r) :
    bend f l c r^2 ≤ K^2*((c.x-l.x)*(r.x-c.x)*(r.x-l.x))*((c.x-l.x)*(r.x-c.x)*(r.x-l.x)) := by
  have d0 := sub_pos.mpr hc.1
  have e0 := sub_pos.mpr hc.2
  have hz : c.x ∈ Icc (0:ℝ) 1 := ⟨h0.trans hc.1.le, hc.2.le.trans h1⟩
  have a1 := h.mean h0 hc.1.le hz.2 hz (ρ := c.x-l.x) fun t ht => by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have a2 := h.mean hz.1 hc.2.le h1 hz (ρ := r.x-c.x) fun t ht => by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have key : |bend f l c r| ≤ K*((c.x-l.x)*(r.x-c.x)*(r.x-l.x)) := by
    have e : bend f l c r = (prim f c.x - prim f l.x - f c.x*(c.x-l.x))*(r.x-c.x) -
        (prim f r.x - prim f c.x - f c.x*(r.x-c.x))*(c.x-l.x) := by unfold bend; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos d0, abs_of_pos e0]
    have b1 := mul_le_mul_of_nonneg_right a1 e0.le
    have b2 := mul_le_mul_of_nonneg_right a2 d0.le
    calc _ ≤ _ := add_le_add b1 b2
      _ = _ := by ring
  have := pow_le_pow_left₀ (abs_nonneg _) key 2
  rw [sq_abs] at this
  exact this.trans (le_of_eq (by ring))

/-- The height of a bin with little noise. -/
theorem Shape.height_near (h : Shape f b B K) (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1)
    {δ : ℝ} (he : |err f l r| ≤ δ*(r.x-l.x)) : b-δ ≤ height l r ∧ height l r ≤ B+δ := by
  have hw := sub_pos.mpr hlr
  have a1 := h.prim_low h0 hlr.le h1
  have a2 := h.prim_high h0 hlr.le h1
  have a3 := abs_le.mp he
  rw [err, ← height_mul hlr] at a3
  constructor
  · refine le_of_mul_le_mul_right ?_ hw; linarith [a3.1]
  · refine le_of_mul_le_mul_right ?_ hw; linarith [a3.2]

/-- Some point in the middle of a sloping stretch is far from the chord. -/
theorem exists_bend (h : Shape f b B K) {u v κ : ℝ} (hs : SlopeOn f u v κ) {a z w h' : ℝ}
    (hh : 0 ≤ h') (ha : u ≤ a) (hz : a+4*h' ≤ v) (hw : 0 ≤ w) (C : ℝ) :
    ∃ y, a+h' ≤ y ∧ y ≤ a+3*h' ∧ w*(κ*h'^2)/4 ≤ |w*(prim f y - z) - (y-a)*C| := by
  have key : κ*h'^2 ≤ |prim f (a+3*h') + prim f (a+h') - 2*prim f (a+2*h')| := by
    have e1 : prim f (a+3*h') - prim f (a+2*h') = ∫ t in (a+h')..(a+2*h'), f (t+h') := by
      rw [prim_sub h.cont, intervalIntegral.integral_comp_add_right]; congr 1 <;> ring
    have e2 : prim f (a+2*h') - prim f (a+h') = ∫ t in (a+h')..(a+2*h'), f t := prim_sub h.cont _ _
    have c1 : Continuous fun t => f (t+h') := h.cont.comp (by fun_prop)
    have e3 : prim f (a+3*h') + prim f (a+h') - 2*prim f (a+2*h') =
        ∫ t in (a+h')..(a+2*h'), (f (t+h') - f t) := by
      rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (h.cont.intervalIntegrable _ _),
        ← e1, ← e2]; ring
    have hle : a+h' ≤ a+2*h' := by linarith
    have hκ := hs.pos
    rw [e3]
    rcases hs.slope with hs | hs
    · have := intervalIntegral.integral_mono_on (μ := volume) hle
        (intervalIntegrable_const (c := κ*h')) ((c1.sub h.cont).intervalIntegrable _ _)
        fun t ht => by have := hs t (t+h') (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
                       change κ*h' ≤ f (t+h') - f t; linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      refine le_trans ?_ (le_abs_self _)
      refine le_trans (le_of_eq ?_) this; ring
    · have := intervalIntegral.integral_mono_on (μ := volume) hle
        ((c1.sub h.cont).intervalIntegrable _ _) (intervalIntegrable_const (c := -(κ*h')))
        fun t ht => by have := hs t (t+h') (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
                       change f (t+h') - f t ≤ -(κ*h'); linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      refine le_trans ?_ (neg_le_abs _)
      refine le_trans (le_of_eq ?_) (neg_le_neg this); ring
  by_contra hn
  push Not at hn
  have n1 := hn (a+h') le_rfl (by linarith)
  have n2 := hn (a+2*h') (by linarith) (by linarith)
  have n3 := hn (a+3*h') (by linarith) le_rfl
  have h4 := mul_le_mul_of_nonneg_left key hw
  rw [← abs_of_nonneg hw, ← abs_mul, abs_of_nonneg hw] at h4
  set p1 := w*(prim f (a+h') - z) - (a+h'-a)*C
  set p2 := w*(prim f (a+2*h') - z) - (a+2*h'-a)*C
  set p3 := w*(prim f (a+3*h') - z) - (a+3*h'-a)*C
  have e : w*(prim f (a+3*h') + prim f (a+h') - 2*prim f (a+2*h')) = p3 + p1 - 2*p2 := by
    simp only [p1, p2, p3]; ring
  rw [e] at h4
  have h5 : |p3 + p1 - 2*p2| ≤ |p3| + |p1| + 2*|p2| := by
    refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_two]
  linarith

/-- Near every place z at distance h₀ from both ends of a bin, the rule allows a cut that divides
the observations as z does. -/
def Rich (A : Rule X) (h₀ γ : ℝ) : Prop := ∀ (l r : Cut X) (z : ℝ), 0 ≤ l.x → r.x ≤ 1 →
  h₀ ≤ z - l.x → h₀ ≤ r.x - z → ∃ d, A l d r ∧ d.k = (cutAt X z).k ∧ |d.x - z| ≤ γ

/-- All noise between two cuts of the bin is at most δ. -/
def Still (f : ℝ → ℝ) (l r : Cut X) (δ : ℝ) : Prop :=
  ∀ c d : Cut X, l.x ≤ c.x → c.x ≤ r.x → l.x ≤ d.x → d.x ≤ r.x → |err f c d| ≤ δ

/-- **The best cut of a bin on a slope gains at least a constant times w^3.** Here z is a point of
the bin at distance t from the ends of the sloping stretch. -/
theorem best_quad (h : Shape f b B K) {u v κ t ε γ h₀ z : ℝ} (hs : SlopeOn f u v κ) (hX : X ≠ [])
    (hsc : s = lsScore ∨ s = logScore) (hA : ∀ l c r, A l c r → Inside l c r) (hR : Rich A h₀ γ)
    (ht : 0 < t) (ht1 : t ≤ 1) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hl : l.x ≤ z) (hr : z ≤ r.x)
    (hlr : l.x < r.x) (hu : u+t ≤ z) (hv : z+t ≤ v) (hst : Still f l r (ε*(r.x-l.x)^2))
    (e1 : ε ≤ κ*(t/8)^2/16) (e2 : ε ≤ t/16) (e3 : ε ≤ b/2) (hγ : 0 ≤ γ)
    (g1 : 2*B*γ ≤ κ*(t/8)^2/16*(r.x-l.x)^2) (g2 : γ ≤ t/16*(r.x-l.x)) (g3 : h₀ ≤ t/8*(r.x-l.x))
    (hb : Best A (scoreGain s) l c r) :
    b/(8*(B+1))*(κ*(t/8)^2/8)^2*(r.x-l.x)^3 ≤ quad l c r := by
  have hw := sub_pos.mpr hlr
  have hw1 : r.x-l.x ≤ 1 := by linarith
  have hκ := hs.pos
  have hbp := h.pos
  have hB := h.one_le
  set w := r.x-l.x with hwdef
  set h' := t/8*w with hh'
  have hh'0 : 0 < h' := by positivity
  have h4t : 4*h' ≤ t := by simp only [hh']; nlinarith
  -- a stretch of length 4h' inside the bin and inside the slope
  obtain ⟨a, a1, a2, a3, a4⟩ : ∃ a, l.x ≤ a ∧ a+4*h' ≤ r.x ∧ u ≤ a ∧ a+4*h' ≤ v := by
    have h4w : 4*h' ≤ w/2 := by simp only [hh']; nlinarith
    rcases le_total (z-l.x) (r.x-z) with hc | hc
    · exact ⟨z, hl, by linarith, by linarith, by linarith⟩
    · exact ⟨z-4*h', by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨y, y1, y2, hy⟩ := exists_bend h hs hh'0.le a3 a4 hw.le
    (z := prim f l.x + (a-l.x)*(prim f r.x - prim f l.x)/w) (prim f r.x - prim f l.x)
  have ey : w*(prim f y - (prim f l.x + (a-l.x)*(prim f r.x - prim f l.x)/w)) -
      (y-a)*(prim f r.x - prim f l.x) =
      w*(prim f y - prim f l.x) - (y-l.x)*(prim f r.x - prim f l.x) := by field_simp; ring
  rw [ey] at hy
  obtain ⟨d, hd, -, hdy⟩ := hR l r y h0 h1 (by linarith) (by linarith)
  have hdy' := abs_le.mp hdy
  obtain ⟨d1, d2⟩ := hA _ _ _ hd
  have g2' : γ ≤ h'/2 := by simp only [hh']; linarith
  have w1 : h'/2 ≤ d.x-l.x := by linarith
  have w2 : h'/2 ≤ r.x-d.x := by linarith
  have y0 : 0 ≤ y := by linarith
  have y3 : y ≤ 1 := by linarith
  have d0 : 0 ≤ d.x := h0.trans d1.le
  have d3 : d.x ≤ 1 := d2.le.trans h1
  have hFr := h.prim_high h0 hlr.le h1
  have hFr0 := h.prim_low h0 hlr.le h1
  have hF : |prim f d.x - prim f y| ≤ B*γ := by
    rcases le_total d.x y with hc | hc
    · have p1 := h.prim_low d0 hc y3
      have p2 := h.prim_high d0 hc y3
      have p3 : 0 ≤ b*(y-d.x) := mul_nonneg hbp.le (by linarith)
      have p4 : B*(y-d.x) ≤ B*γ := by gcongr; linarith
      rw [abs_le]; constructor <;> linarith
    · have p1 := h.prim_low y0 hc d3
      have p2 := h.prim_high y0 hc d3
      have p3 : 0 ≤ b*(d.x-y) := mul_nonneg hbp.le (by linarith)
      have p4 : B*(d.x-y) ≤ B*γ := by gcongr; linarith
      rw [abs_le]; constructor <;> linarith
  -- the bend at d
  have hbend : w*(κ*h'^2)/4 - 2*B*γ*w ≤ |bend f l d r| := by
    have e : bend f l d r = w*(prim f d.x - prim f l.x) - (d.x-l.x)*(prim f r.x - prim f l.x) := by
      rw [hwdef]; unfold bend; ring
    have e' : w*(prim f y - prim f l.x) - (y-l.x)*(prim f r.x - prim f l.x) =
        bend f l d r - (w*(prim f d.x - prim f y) - (d.x-y)*(prim f r.x - prim f l.x)) := by
      rw [e]; ring
    rw [e'] at hy
    have q1 := hy.trans (abs_sub _ _)
    have q2 : |w*(prim f d.x - prim f y) - (d.x-y)*(prim f r.x - prim f l.x)| ≤ w*(B*γ) + γ*(B*w) := by
      refine (abs_sub _ _).trans ?_
      have hF0 : 0 ≤ prim f r.x - prim f l.x := (mul_nonneg hbp.le hw.le).trans hFr0
      rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_nonneg hF0]
      gcongr
    linarith
  have n1 := hst l d le_rfl hlr.le d1.le d2.le
  have n2 := hst d r d1.le d2.le hlr.le le_rfl
  have n3 := hst l r le_rfl hlr.le hlr.le le_rfl
  have hε : 0 ≤ ε := by
    have := (abs_nonneg _).trans n3
    by_contra hneg
    nlinarith [mul_pos_of_neg_of_neg (not_le.mp hneg) (neg_neg_of_pos (pow_pos hw 2))]
  -- the gain at d
  have hq : (κ*(t/8)^2/8)^2*w^3 ≤ quad l d r := by
    rw [quad_eq ⟨d1, d2⟩]
    have dp := sub_pos.mpr d1
    have ep := sub_pos.mpr d2
    have e : mass l d*(r.x-d.x) - mass d r*(d.x-l.x) =
        bend f l d r - -(err f l d*(r.x-d.x) - err f d r*(d.x-l.x)) := by unfold err bend; ring
    have q1 : |(-(err f l d*(r.x-d.x) - err f d r*(d.x-l.x)))| ≤ ε*w^3 := by
      rw [abs_neg]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos dp, abs_of_pos ep]
      calc _ ≤ ε*w^2*(r.x-d.x) + ε*w^2*(d.x-l.x) := by gcongr
        _ = ε*w^2*w := by rw [hwdef]; ring
        _ = _ := by ring
    have q2 : κ*(t/8)^2/8*w^3 ≤ |mass l d*(r.x-d.x) - mass d r*(d.x-l.x)| := by
      rw [e]
      refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
      have q3 : 2*B*γ*w ≤ κ*(t/8)^2/16*w^2*w := mul_le_mul_of_nonneg_right g1 hw.le
      have q4 : ε*w^3 ≤ κ*(t/8)^2/16*w^3 := by gcongr
      have q5 : w*(κ*h'^2)/4 = κ*(t/8)^2/4*w^3 := by rw [hh']; ring
      have q6 : κ*(t/8)^2/16*w^2*w = κ*(t/8)^2/16*w^3 := by ring
      linarith
    rw [le_div_iff₀ (by positivity)]
    have q3 := pow_le_pow_left₀ (by positivity) q2 2
    rw [sq_abs] at q3
    refine le_trans ?_ q3
    have q4 : (d.x-l.x)*(r.x-d.x)*w ≤ w^3 := by
      calc _ ≤ w*w*w := by gcongr <;> linarith
        _ = _ := by ring
    calc _ ≤ (κ*(t/8)^2/8)^2*w^3*w^3 := by gcongr
      _ = _ := by ring
  -- compare with the best cut
  have k1 := h.height_near h0 hlr h1 (δ := b/2) (n3.trans (by
    calc ε*w^2 ≤ b/2*w^2 := by gcongr
      _ = b/2*w*w := by ring
      _ ≤ b/2*1*w := by gcongr
      _ = _ := by ring))
  have small {a' : ℝ} (ha : h'/2 ≤ a') : ε*w^2 ≤ 1*a' := by
    calc ε*w^2 ≤ t/16*w^2 := by gcongr
      _ = t/16*w*w := by ring
      _ ≤ t/16*w*1 := by gcongr
      _ = h'/2 := by rw [hh']; ring
      _ ≤ _ := by linarith
  have k2 := h.height_near h0 d1 d3 (n1.trans (small w1))
  have k3 := h.height_near d0 d2 h1 (n2.trans (small w2))
  have k4 := quad_compare hX hsc hA hb hd (η := b/2) (M := B+1) (by positivity)
    (by linarith [h.le_one]) (by linarith [k1.1]) (by linarith) k2.2 k3.2
  have k5 := hq.trans k4
  have hB1 : 0 < B+1 := by linarith
  calc _ = b/(8*(B+1))*((κ*(t/8)^2/8)^2*w^3) := by ring
    _ ≤ b/(8*(B+1))*(4*(B+1)/(b/2)*quad l c r) := by gcongr
    _ = _ := by field_simp; norm_num

/-- A gain of order w^3 comes from noise, or the cut is not close to an end. -/
theorem best_cut (h : Shape f b B K) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hc : Inside l c r) {C β : ℝ}
    (hβ : 0 < β) (hq : C*(r.x-l.x)^3 ≤ quad l c r) (hβC : 4*K^2*β ≤ C) :
    C/4*(r.x-l.x)^3 ≤ noiseSq f l c r ∨ β*(r.x-l.x) ≤ c.x-l.x ∧ β*(r.x-l.x) ≤ r.x-c.x := by
  have h2 := (quad_noise hc (h.bend_le h0 h1 hc)).1
  have d1 := sub_pos.mpr hc.1
  have d2 := sub_pos.mpr hc.2
  have hw : 0 < r.x-l.x := by linarith
  set w := r.x-l.x
  by_contra hn
  rw [not_or, not_and_or] at hn
  obtain ⟨n1, n2⟩ := hn
  have key : (c.x-l.x)*(r.x-c.x) ≤ β*w*w := by
    rcases n2 with n2 | n2
    · have : r.x-c.x ≤ w := by linarith
      exact mul_le_mul (not_le.mp n2).le this d2.le (by positivity)
    · have : c.x-l.x ≤ w := by linarith
      rw [mul_comm]
      exact mul_le_mul (not_le.mp n2).le this d1.le (by positivity)
  have h3 : 2*(K^2*((c.x-l.x)*(r.x-c.x)*w)) ≤ C/2*w^3 := by
    calc _ ≤ 2*(K^2*(β*w*w*w)) := by gcongr
      _ = 4*K^2*β/2*w^3 := by ring
      _ ≤ _ := by gcongr
  linarith [not_le.mp n1]

end GrownTree
