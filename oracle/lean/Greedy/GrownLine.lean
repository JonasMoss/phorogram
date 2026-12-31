import Greedy.GrownLower

/-!
# What a best cut says about the other cuts

Both scores are convex in the count and the width of a part. So at a best cut there is a line through
the count function that no allowed cut crosses on the wrong side (`support`). `quad` is the gain of
least squares divided by n, and `quad_compare` says that a best cut for either score has nearly the
largest `quad`. `noiseSq` is the part of `quad` that comes from noise. It is what the cut costs.
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {X : List ℝ} {A : Rule X} {l c r d : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ}

theorem mass_add (l c r : Cut X) : mass l r = mass l c + mass c r := by unfold mass; ring

theorem mass_nonneg (h : l.x < r.x) : 0 ≤ mass l r := by
  rw [← height_mul h]; exact mul_nonneg (height_nonneg h) (sub_pos.mpr h).le

/-- A lower bound for a convex function of mass and width, linear in both. -/
theorem sq_line (h : l.x < r.x) (p : ℝ) : 2*p*mass l r - p^2*(r.x-l.x) ≤ sq l r := by
  have := mul_nonneg (sq_nonneg (height l r - p)) (sub_pos.mpr h).le
  rw [← height_mul h, sq]; linarith

theorem log_line (h : l.x < r.x) {p : ℝ} (hp : 0 < p) :
    mass l r * Real.log p + mass l r - p*(r.x-l.x) ≤ mass l r * Real.log (height l r) := by
  have h0 := height_nonneg h
  have h1 := (div_nonneg (sq_nonneg (height l r - p))
    (by have := le_max_right (height l r) p; positivity)).trans
    (entropy_ge h0 hp (le_max_left _ _) (le_max_right _ _))
  have h2 := mul_nonneg h1 (sub_pos.mpr h).le
  rw [← height_mul h]; linarith

/-- **The supporting line at a best cut.** -/
theorem support (hX : X ≠ []) (hs : s = lsScore ∨ s = logScore) (hA : ∀ l c r, A l c r → Inside l c r)
    (h : Best A (scoreGain s) l c r) (hp : 0 < height l c) (hq : 0 < height c r) :
    ∃ L : ℝ, min (height l c) (height c r) ≤ L ∧ L ≤ max (height l c) (height c r) ∧
      ∀ d, A l d r → (height l c - height c r) * (mass c d - L * (d.x - c.x)) ≤ 0 := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  obtain ⟨c1, c2⟩ := hA _ _ _ h.1
  have own1 := height_mul c1
  have own2 := height_mul c2
  set p := height l c
  set q := height c r
  have m1 (d : Cut X) : mass l d = mass l c + mass c d := mass_add _ _ _
  have m2 (d : Cut X) : mass d r = mass c r - mass c d := by rw [mass_add c d r]; ring
  rcases hs with rfl | rfl
  · refine ⟨(p+q)/2, by linarith [min_le_left p q, min_le_right p q],
      by linarith [le_max_left p q, le_max_right p q], fun d hd => ?_⟩
    obtain ⟨d1, d2⟩ := hA _ _ _ hd
    have h1 := h.2 d hd
    simp only [scoreGain, lsScore_sq hX c1, lsScore_sq hX c2, lsScore_sq hX d1, lsScore_sq hX d2] at h1
    have h2 : sq l d + sq d r ≤ sq l c + sq c r := le_of_mul_le_mul_left (by linarith) hn
    have h3 := sq_line d1 p
    have h4 := sq_line d2 q
    have h5 : sq l c = 2*p*mass l c - p^2*(c.x-l.x) := (own_height c1).symm
    have h6 : sq c r = 2*q*mass c r - q^2*(r.x-c.x) := (own_height c2).symm
    rw [m1] at h3; rw [m2] at h4
    linarith
  · by_cases hpq : p = q
    · exact ⟨p, min_le_left _ _, le_max_left _ _, fun d _ => by rw [hpq]; simp⟩
    have key : ∀ d, A l d r → (Real.log p - Real.log q) * mass c d ≤ (p-q)*(d.x-c.x) := by
      intro d hd
      obtain ⟨d1, d2⟩ := hA _ _ _ hd
      have h1 := h.2 d hd
      simp only [scoreGain, logScore_mass hX] at h1
      have h2 : mass l d * Real.log (height l d) + mass d r * Real.log (height d r) ≤
          mass l c * Real.log p + mass c r * Real.log q :=
        le_of_mul_le_mul_left (by linarith) hn
      have h3 := log_line d1 hp
      have h4 := log_line d2 hq
      rw [m1] at h3 h2; rw [m2] at h4 h2
      linarith
    have b1 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : Real.log p - Real.log q ≤ (p-q)/q := by
      have := Real.log_le_sub_one_of_pos (div_pos hp hq)
      rw [Real.log_div hp.ne' hq.ne'] at this
      rwa [sub_div, div_self hq.ne']
    have b2 := b1 hp hq
    have b3 := b1 hq hp
    rw [le_div_iff₀ hq] at b2
    rw [le_div_iff₀ hp] at b3
    refine ⟨(p-q)/(Real.log p - Real.log q), ?_, ?_, fun d hd => ?_⟩
    all_goals rcases lt_or_gt_of_ne hpq with hlt | hlt
    · have := Real.log_lt_log hp hlt
      rw [min_eq_left hlt.le, le_div_iff_of_neg (by linarith)]; linarith
    · have := Real.log_lt_log hq hlt
      rw [min_eq_right hlt.le, le_div_iff₀ (by linarith)]; linarith
    · have := Real.log_lt_log hp hlt
      rw [max_eq_right hlt.le, div_le_iff_of_neg (by linarith)]; linarith
    · have := Real.log_lt_log hq hlt
      rw [max_eq_left hlt.le, div_le_iff₀ (by linarith)]; linarith
    · have h1 := Real.log_lt_log hp hlt
      have h2 := key d hd
      have h3 : 0 < (p-q)/(Real.log p - Real.log q) :=
        div_pos_of_neg_of_neg (by linarith) (by linarith)
      set L := (p-q)/(Real.log p - Real.log q)
      have h4 : p - q = L * (Real.log p - Real.log q) := (div_mul_cancel₀ _ (by linarith)).symm
      have h5 : (Real.log p - Real.log q) * (mass c d - L*(d.x-c.x)) ≤ 0 := by
        rw [h4] at h2; linarith
      rw [h4, mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos h3.le h5
    · have h1 := Real.log_lt_log hq hlt
      have h2 := key d hd
      have h3 : 0 < (p-q)/(Real.log p - Real.log q) := div_pos (by linarith) (by linarith)
      set L := (p-q)/(Real.log p - Real.log q)
      have h4 : p - q = L * (Real.log p - Real.log q) := (div_mul_cancel₀ _ (by linarith)).symm
      have h5 : (Real.log p - Real.log q) * (mass c d - L*(d.x-c.x)) ≤ 0 := by
        rw [h4] at h2; linarith
      rw [h4, mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos h3.le h5

/-! ### Gains -/

/-- The gain of least squares, divided by n. -/
def quad (l c r : Cut X) : ℝ := sq l c + sq c r - sq l r

/-- The gain in noise. A retained cut adds it to the loss. -/
def noiseSq (f : ℝ → ℝ) (l c r : Cut X) : ℝ :=
  err f l c^2/(c.x-l.x) + err f c r^2/(r.x-c.x) - err f l r^2/(r.x-l.x)

/-- How far the primitive is from its chord. -/
def bend (f : ℝ → ℝ) (l c r : Cut X) : ℝ :=
  (prim f c.x - prim f l.x)*(r.x-c.x) - (prim f r.x - prim f c.x)*(c.x-l.x)

theorem split_sq {d e : ℝ} (hd : 0 < d) (he : 0 < e) (a b : ℝ) :
    a^2/d + b^2/e - (a+b)^2/(d+e) = (a*e-b*d)^2/(d*e*(d+e)) := by
  field_simp; ring

theorem quad_eq (h : Inside l c r) : quad l c r =
    (mass l c*(r.x-c.x) - mass c r*(c.x-l.x))^2/((c.x-l.x)*(r.x-c.x)*(r.x-l.x)) := by
  have h1 := sub_pos.mpr h.1
  have h2 := sub_pos.mpr h.2
  have e {a b : Cut X} (h : 0 < b.x-a.x) : sq a b = mass a b^2/(b.x-a.x) := by
    rw [← height_mul (sub_pos.mp h), sq]; field_simp
  have h3 := split_sq h1 h2 (mass l c) (mass c r)
  rw [show c.x-l.x+(r.x-c.x) = r.x-l.x by ring, ← mass_add] at h3
  rw [quad, e h1, e h2, e (by linarith), h3]

theorem noiseSq_eq (h : Inside l c r) : noiseSq f l c r =
    (err f l c*(r.x-c.x) - err f c r*(c.x-l.x))^2/((c.x-l.x)*(r.x-c.x)*(r.x-l.x)) := by
  have h1 := sub_pos.mpr h.1
  have h2 := sub_pos.mpr h.2
  have h3 := split_sq h1 h2 (err f l c) (err f c r)
  have h4 : err f l c + err f c r = err f l r := by unfold err; rw [mass_add l c r]; ring
  rw [show c.x-l.x+(r.x-c.x) = r.x-l.x by ring, h4] at h3
  rw [noiseSq, h3]

theorem noiseSq_nonneg (h : Inside l c r) : 0 ≤ noiseSq f l c r := by
  have h1 := sub_pos.mpr h.1
  have h2 := sub_pos.mpr h.2
  have h3 : 0 < r.x-l.x := by linarith
  rw [noiseSq_eq h]; positivity

/-- Signal and noise. -/
theorem quad_noise (h : Inside l c r) {S : ℝ}
    (hS : bend f l c r^2 ≤ S*((c.x-l.x)*(r.x-c.x)*(r.x-l.x))) :
    quad l c r ≤ 2*noiseSq f l c r + 2*S ∧ noiseSq f l c r ≤ 2*quad l c r + 2*S := by
  have h1 := sub_pos.mpr h.1
  have h2 := sub_pos.mpr h.2
  have h3 : 0 < r.x-l.x := by linarith
  have hD : 0 < (c.x-l.x)*(r.x-c.x)*(r.x-l.x) := by positivity
  rw [quad_eq h, noiseSq_eq h]
  have e : mass l c*(r.x-c.x) - mass c r*(c.x-l.x) =
      (err f l c*(r.x-c.x) - err f c r*(c.x-l.x)) + bend f l c r := by unfold err bend; ring
  rw [e]
  set N := err f l c*(r.x-c.x) - err f c r*(c.x-l.x)
  set B := bend f l c r
  set D := (c.x-l.x)*(r.x-c.x)*(r.x-l.x)
  constructor
  · rw [div_le_iff₀ hD]
    have : (2*(N^2/D) + 2*S)*D = 2*N^2 + 2*(S*D) := by field_simp
    rw [this]; nlinarith [sq_nonneg (N-B)]
  · rw [div_le_iff₀ hD]
    have : (2*((N+B)^2/D) + 2*S)*D = 2*(N+B)^2 + 2*(S*D) := by field_simp
    rw [this]; nlinarith [sq_nonneg (N+2*B)]

/-- The likelihood gain is at most a multiple of `quad`. -/
theorem gain_le_quad (hX : X ≠ []) (hs : s = lsScore ∨ s = logScore) (h : Inside l c r) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hh : η ≤ height l r) :
    scoreGain s l c r ≤ X.length * (2/η * quad l c r) := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  have hlr := h.1.trans h.2
  have hq : 0 ≤ quad l c r := by
    have h1 := sub_pos.mpr h.1
    have h2 := sub_pos.mpr h.2
    have h3 := sub_pos.mpr hlr
    rw [quad_eq h]; positivity
  rcases hs with rfl | rfl
  · simp only [scoreGain, lsScore_sq hX h.1, lsScore_sq hX h.2, lsScore_sq hX hlr]
    have : 1 ≤ 2/η := by rw [le_div_iff₀ hη]; linarith
    calc _ = X.length * (1*quad l c r) := by unfold quad; ring
      _ ≤ _ := by gcongr
  · simp only [scoreGain, logScore_mass hX]
    set H := height l r
    have hH : 0 < H := hη.trans_le hh
    have one {a b : Cut X} (hab : a.x < b.x) :
        mass a b * Real.log (height a b) ≤ mass a b * Real.log H + (sq a b/H - mass a b) := by
      rcases (height_nonneg hab).eq_or_lt with h0 | h0
      · have hm : mass a b = 0 := by rw [← height_mul hab, ← h0, zero_mul]
        simp [hm, sq, ← h0]
      · have h1 := Real.log_le_sub_one_of_pos (div_pos h0 hH)
        rw [Real.log_div h0.ne' hH.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (mass_nonneg hab)
        have h3 : mass a b*(height a b/H-1) = sq a b/H - mass a b := by
          rw [sq, ← height_mul hab]; ring
        linarith
    have a1 := one h.1
    have a2 := one h.2
    have a3 := mass_add l c r
    have a4 : sq l r/H = mass l r := by
      rw [sq, ← height_mul hlr]; change H^2*_/H = H*_; field_simp
    have a5 : mass l c*Real.log (height l c) + mass c r*Real.log (height c r) - mass l r*Real.log H
        ≤ quad l c r/H := by
      have e : quad l c r/H = sq l c/H + sq c r/H - mass l r := by rw [← a4]; unfold quad; ring
      rw [e, a3]; linarith
    have a6 : quad l c r/H ≤ quad l c r/η := div_le_div_of_nonneg_left hq hη hh
    calc _ = X.length * (2*(mass l c*Real.log (height l c) + mass c r*Real.log (height c r) -
          mass l r*Real.log H)) := by ring
      _ ≤ X.length * (2*(quad l c r/η)) := by gcongr; exact a5.trans a6
      _ = _ := by ring

/-- Compared to a cut with bounded heights, a best cut has at least a share of its `quad`. -/
theorem quad_compare (hX : X ≠ []) (hs : s = lsScore ∨ s = logScore)
    (hA : ∀ l c r, A l c r → Inside l c r) (h : Best A (scoreGain s) l c r) (hd : A l d r) {η M : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hh : η ≤ height l r) (hM : 1 ≤ M) (h1 : height l d ≤ M)
    (h2 : height d r ≤ M) : quad l d r ≤ 4*M/η * quad l c r := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  obtain ⟨d1, d2⟩ := hA _ _ _ hd
  have a1 := score_drop (T := .node d .leaf .leaf) (P := .leaf) hX hs hM (.stop _)
    (l := l) (r := r) ⟨⟨d1, h1⟩, ⟨d2, h2⟩⟩
  simp only [Tree.sum] at a1
  have a2 := (h.2 d hd).trans (gain_le_quad hX hs (hA _ _ _ h.1) hη hη1 hh)
  have a3 : X.length * quad l d r ≤ X.length * (4*M/η*quad l c r) := by
    calc X.length*quad l d r ≤ 2*M*scoreGain s l d r := a1
      _ ≤ 2*M*(X.length * (2/η*quad l c r)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left a3 hn

/-- The same without a bound on the heights, if the best gain is small. -/
theorem quad_compare_small (hX : X ≠ []) (hs : s = lsScore ∨ s = logScore)
    (hA : ∀ l c r, A l c r → Inside l c r) (h : Best A (scoreGain s) l c r) (hd : A l d r) {η H : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hh : η ≤ height l r) (hH : height l r ≤ H)
    (h1 : quad l c r ≤ η*(d.x-l.x)) (h2 : quad l c r ≤ η*(r.x-d.x)) :
    quad l d r ≤ 4*(√H+1)^2/η * quad l c r := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  obtain ⟨d1, d2⟩ := hA _ _ _ hd
  have hlr := d1.trans d2
  have a2 := (h.2 d hd).trans (gain_le_quad hX hs (hA _ _ _ h.1) hη hη1 hh)
  rcases hs with rfl | rfl
  · simp only [scoreGain, lsScore_sq hX d1, lsScore_sq hX d2, lsScore_sq hX hlr] at a2
    have a3 : quad l d r ≤ 2/η*quad l c r :=
      le_of_mul_le_mul_left (by unfold quad at a2 ⊢; linarith) hn
    have hq : 0 ≤ quad l c r := by
      obtain ⟨c1, c2⟩ := hA _ _ _ h.1
      have h1 := sub_pos.mpr c1
      have h2 := sub_pos.mpr c2
      have h3 := sub_pos.mpr hlr
      rw [quad_eq ⟨c1, c2⟩]; positivity
    refine a3.trans (mul_le_mul_of_nonneg_right ?_ hq)
    rw [div_le_div_iff_of_pos_right hη]
    nlinarith [Real.sqrt_nonneg H]
  · have hv : 0 < height l r := hη.trans_le hh
    simp only [scoreGain, logScore_mass hX] at a2
    have a3 : mass l d*Real.log (height l d) + mass d r*Real.log (height d r) -
        mass l r*Real.log (height l r) ≤ 1/η*quad l c r :=
      le_of_mul_le_mul_left (a := 2*(X.length:ℝ))
        (by rw [show 2/η*quad l c r = 2*(1/η*quad l c r) by ring] at a2; linarith) (by positivity)
    have ent {h v : ℝ} (h0 : 0 ≤ h) (hv : 0 < v) :
        (√h-√v)^2 ≤ h*Real.log h - h*Real.log v - h + v := by
      obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ a^2 = h := ⟨√h, Real.sqrt_nonneg _, Real.sq_sqrt h0⟩
      obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ b^2 = v := ⟨√v, Real.sqrt_pos.mpr hv, Real.sq_sqrt hv.le⟩
      rw [Real.sqrt_sq ha, Real.sqrt_sq hb.le]
      rcases ha.eq_or_lt with rfl | ha
      · simp
      · have h2 := Real.log_le_sub_one_of_pos (div_pos hb ha)
        rw [Real.log_div hb.ne' ha.ne'] at h2
        rw [Real.log_pow, Real.log_pow]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*a^2)
        have h4 : 2*a^2*(b/a - 1) = 2*a*b - 2*a^2 := by field_simp
        rw [h4] at h3
        push_cast
        nlinarith
    have e1 := mul_le_mul_of_nonneg_right (ent (height_nonneg d1) hv) (sub_pos.mpr d1).le
    have e2 := mul_le_mul_of_nonneg_right (ent (height_nonneg d2) hv) (sub_pos.mpr d2).le
    have m1 := height_mul d1
    have m2 := height_mul d2
    have m3 := height_mul hlr
    have m4 := mass_add l d r
    set u := height l r
    have tot : (√(height l d)-√u)^2*(d.x-l.x) + (√(height d r)-√u)^2*(r.x-d.x) ≤
        1/η*quad l c r := by
      refine le_trans (add_le_add e1 e2) (le_trans (le_of_eq ?_) a3)
      rw [← m1, ← m2] at m4
      rw [← m1, ← m2, ← m3]
      rw [← m3] at m4
      linear_combination (Real.log u + 1) * m4
    have small {y w : ℝ} (hy : 0 ≤ y) (hw : 0 < w) (hq : quad l c r ≤ η*w)
        (h : (√y-√u)^2*w ≤ 1/η*quad l c r) : y ≤ (√H+1)^2 := by
      have k1 : 1/η*quad l c r ≤ w := by
        rw [one_div, inv_mul_le_iff₀ hη]; exact hq
      have k2 : (√y-√u)^2 ≤ 1 := le_of_mul_le_mul_right (by linarith) hw
      have k3 : √y - √u ≤ 1 := by nlinarith
      have k4 : √u ≤ √H := Real.sqrt_le_sqrt hH
      calc y = √y^2 := (Real.sq_sqrt hy).symm
        _ ≤ _ := by gcongr; linarith
    have p1 := mul_nonneg (sq_nonneg (√(height l d)-√u)) (sub_pos.mpr d1).le
    have p2 := mul_nonneg (sq_nonneg (√(height d r)-√u)) (sub_pos.mpr d2).le
    refine quad_compare hX (.inr rfl) hA h hd hη hη1 hh ?_
      (small (height_nonneg d1) (sub_pos.mpr d1) h1 (by linarith))
      (small (height_nonneg d2) (sub_pos.mpr d2) h2 (by linarith))
    nlinarith [Real.sqrt_nonneg H]

end GrownTree
