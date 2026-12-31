import Greedy.GrownTame
import Greedy.GrownCalm

/-!
# Bins without a spike at an end are cut well

`NearSpike a w L z d`: the noise between z and d is large for a bin of width L that ends at z. If a bin has
no spike at its two ends, its best cut leaves a fixed share on both sides, and it is a peak of the
counts (`node_good`). `stop_tree` stops the tree at short bins and at bins with a spike, and adds
up the cubes of the widths. A spike at an old end is paid for by the long bin that made the end.
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {X : List ℝ} {l c r d : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ} {b B K : ℝ} {T P : Tree X}

/-- Large noise between z and d, on the scale of a bin of width L. -/
def NearSpike (f : ℝ → ℝ) (a w L : ℝ) (z d : Cut X) : Prop :=
  a*L^3*max |d.x-z.x| w < err f z d^2

/-- No spike at the ends of the bin from l to r. -/
def Smooth (f : ℝ → ℝ) (a w : ℝ) (l r : Cut X) : Prop :=
  ∀ d, l.x ≤ d.x → d.x ≤ r.x → ¬ NearSpike f a w (r.x-l.x) l d ∧ ¬ NearSpike f a w (r.x-l.x) r d

/-- For all allowed neighbours of z the noise stays on one side of a line. -/
def Peaky (f : ℝ → ℝ) (θ ρ : ℝ) (z : Cut X) : Prop :=
  ρ ≤ z.x ∧ z.x ≤ 1-ρ ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ d : Cut X, |d.x-z.x| ≤ ρ →
    σ*err f z d ≤ θ*|d.x-z.x|

theorem err_swap (l r : Cut X) : err f r l = -err f l r := by unfold err mass; ring

/-- **The best cut of a bin without spikes.** -/
theorem node_good (hS : Shape f b B K) {κ : ℝ} (hs : SlopeOn f 0 1 κ) :
    ∃ a β Λ : ℝ, 0 < a ∧ 0 < β ∧ β ≤ 1/2 ∧ 0 < Λ ∧ ∀ {X : List ℝ} {s : Cut X → Cut X → ℝ}
      {l c r : Cut X} {w : ℝ}, X ≠ [] → (s = lsScore ∨ s = logScore) → 0 < w → 0 ≤ l.x → r.x ≤ 1 →
      2*w ≤ r.x-l.x → Best (realRule w) (scoreGain s) l c r → Smooth f a w l r →
        β*(r.x-l.x) ≤ c.x-l.x ∧ β*(r.x-l.x) ≤ r.x-c.x ∧
        (Λ*(r.x-l.x) < b → ∀ ρ, ρ+w ≤ β*(r.x-l.x) → Peaky f (Λ*(r.x-l.x)) ρ c) := by
  have hbp := hS.pos
  have hB := hS.one_le
  have hκ := hs.pos
  have hK := hS.lip_pos
  set g := κ^2/(128*(B+1)) with hg
  have hg0 : 0 < g := by positivity
  set q := b/4*g with hq
  have hq0 : 0 < q := by positivity
  set a := min (b^2/64) (min (κ^2/1024) (q/16)) with ha
  have ha0 : 0 < a := by positivity
  have a1 : 64*a ≤ b^2 := by
    have : a ≤ b^2/64 := min_le_left _ _
    linarith
  have a2 : 1024*a ≤ κ^2 := by
    have : a ≤ κ^2/1024 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have a3 : 16*a ≤ q := by
    have : a ≤ q/16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  set β := min (1/2) (q/(4*(2*K^2+1))) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1/2 := min_le_left _ _
  have hβ2 : 2*K^2*β ≤ q/4 := by
    have h1 : β*(4*(2*K^2+1)) ≤ q := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    linarith
  set e := √a with he
  have he0 : 0 < e := Real.sqrt_pos.mpr ha0
  have hee : e^2 = a := Real.sq_sqrt ha0.le
  have he1 : 8*e ≤ b := by
    refine le_of_sq_le_sq ?_ hbp.le
    rw [mul_pow, hee]; linarith
  refine ⟨a, β, 2*K+2*e/β, ha0, hβ0, hβ1, by positivity,
    fun {X s l c r w} hX hsc hw h0 h1 hwL hb hsm => ?_⟩
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hb.1
  have hlr := c1.trans c2
  set L := r.x-l.x with hLdef
  have hL : 0 < L := sub_pos.mpr hlr
  have hL1 : L ≤ 1 := by linarith
  -- the noise from the left end
  have left (d : Cut X) (d1 : l.x ≤ d.x) (d2 : d.x ≤ r.x) : |err f l d| ≤ e*L^2 := by
    have := not_lt.mp (hsm d d1 d2).1
    refine abs_le_of_sq_le_sq (this.trans ?_) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr d1), mul_pow, hee]
    calc a*L^3*max (d.x-l.x) w ≤ a*L^3*L := by
          gcongr; exact max_le (by linarith) (by linarith)
      _ = _ := by ring
  have still : Still f l r (2*e*L^2) := fun u v u1 u2 v1 v2 => by
    have h3 : err f u v = err f l v - err f l u := by rw [err_add l u v]; ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    linarith [left u u1 u2, left v v1 v2]
  -- the middle cut
  set m := cutAt X ((l.x+r.x)/2) with hm
  have em : m.x = (l.x+r.x)/2 := rfl
  have m1 : l.x < m.x := by linarith
  have m2 : m.x < r.x := by linarith
  have w1 : m.x-l.x = L/2 := by linarith
  have w2 : r.x-m.x = L/2 := by linarith
  have hsmall : 2*e*L^2 ≤ b/2*(L/2) := by
    have : L^2 ≤ L := pow_le_of_le_one hL.le hL1 two_ne_zero
    calc 2*e*L^2 ≤ 2*e*L := by gcongr
      _ = 8*e*L/4 := by ring
      _ ≤ b*L/4 := by gcongr
      _ = _ := by ring
  have k1 := hS.height_near h0 m1 (m2.le.trans h1) (δ := b/2)
    (by rw [w1]; exact (still l m le_rfl hlr.le m1.le m2.le).trans hsmall)
  have k2 := hS.height_near (h0.trans m1.le) m2 h1 (δ := b/2)
    (by rw [w2]; exact (still m r m1.le m2.le hlr.le le_rfl).trans hsmall)
  have k3 := hS.height_near h0 hlr h1 (δ := b/2) ((still l r le_rfl hlr.le hlr.le le_rfl).trans
    (hsmall.trans (by gcongr; linarith)))
  have hb1 := hS.le_one
  have sq2 {x : ℝ} (hx : |x| ≤ 2*e*L^2) : x^2 ≤ 8*a*L^3*(L/2) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [← hee]; ring
  have hN := noise_two (f := f) (l := l) (c := m) (r := r) ⟨m1, m2⟩ (D := 8*a*L^3)
    (by rw [w1]; exact sq2 (still l m le_rfl hlr.le m1.le m2.le))
    (by rw [w2]; exact sq2 (still m r m1.le m2.le hlr.le le_rfl))
  have hmid := mid_gain hS hs hX hsc h0 h1 hlr em (by linarith [k1.2]) (by linarith [k2.2]) hN (by
    calc 128*(8*a*L^3) = 1024*a*L^3 := by ring
      _ ≤ _ := by gcongr)
  have hbest := hmid.trans (hb.2 m ⟨⟨m1, m2⟩, by linarith, by linarith⟩)
  have g1 := le_of_mul_le_mul_left (hbest.trans (gain_le_quad hX hsc ⟨c1, c2⟩ (η := b/2)
    (by positivity) (by linarith) (by linarith [k3.1]))) hn
  have hquad : q*L^3 ≤ quad l c r := by
    have e1 : 2/(b/2)*quad l c r = quad l c r/(b/4) := by field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)] at g1
    refine le_trans (le_of_eq ?_) g1
    rw [hq]; ring
  -- the noise next to the ends
  have n1 : err f l c^2 ≤ a*L^3*(c.x-l.x) := by
    have := not_lt.mp (hsm c c1.le c2.le).1
    rwa [abs_of_pos (sub_pos.mpr c1), max_eq_left c3] at this
  have n2 : err f c r^2 ≤ a*L^3*(r.x-c.x) := by
    have := not_lt.mp (hsm c c1.le c2.le).2
    rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr c2), max_eq_left c4, err_swap c r, neg_sq] at this
  have n3 := noise_two (f := f) (l := l) (c := c) (r := r) ⟨c1, c2⟩ n1 n2
  have large (h9 : (c.x-l.x)*(r.x-c.x) ≤ β*L*L) : False := by
    have j2 := (quad_noise ⟨c1, c2⟩ (hS.bend_le h0 h1 ⟨c1, c2⟩)).1
    have j4 : K^2*((c.x-l.x)*(r.x-c.x)*(r.x-l.x)) ≤ K^2*(β*L*L*L) := by gcongr
    have j5 : 2*K^2*β*L^3 ≤ q/4*L^3 := by gcongr
    have j6 : 16*a*L^3 ≤ q*L^3 := by gcongr
    have j7 : 0 < q*L^3 := by positivity
    linarith
  have hβL : β*L ≤ L/2 := by nlinarith
  have d0 := sub_pos.mpr c1
  have d1 := sub_pos.mpr c2
  have s1 : β*L ≤ c.x-l.x := by
    by_contra hneg
    exact large (mul_le_mul (not_le.mp hneg).le (by linarith) d1.le (by positivity))
  have s2 : β*L ≤ r.x-c.x := by
    by_contra hneg
    refine large ?_
    rw [mul_comm]
    exact mul_le_mul (not_le.mp hneg).le (by linarith) d0.le (by positivity)
  refine ⟨s1, s2, fun hΛ ρ hρ => ⟨by linarith, by linarith, ?_⟩⟩
  have hδ : 2*e*L^2 = 2*e/β*L*(β*L) := by field_simp
  have hδb : 2*e/β*L < b := by
    refine lt_of_le_of_lt ?_ hΛ
    gcongr; linarith
  obtain ⟨σ, hσ, hpk⟩ := peak_side hS hX hsc (fun _ _ _ h => h.1) h0 h1 hb
    (lt_of_lt_of_le (by positivity) hquad) hδb
    ((still l c le_rfl hlr.le c1.le c2.le).trans (by rw [hδ]; gcongr))
    ((still c r c1.le c2.le hlr.le le_rfl).trans (by rw [hδ]; gcongr))
  refine ⟨σ, hσ, fun d hd => (hpk d ?_).trans (le_of_eq (by ring))⟩
  have hd' := abs_le.mp hd
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Stopping at short bins and at bins that are not good.** -/
theorem stop_tree {A : Rule X} {gain : Cut X → Cut X → Cut X → ℝ} {β ρ H u : ℝ} (hβ : 0 < β)
    (hH : 0 < H) (hu : 0 ≤ u) (hA : ∀ l c r, A l c r → Inside l c r)
    (Good : Cut X → Cut X → Prop) (o Φ g : Cut X → ℝ) (ho : ∀ c, 0 ≤ o c) (ho1 : ∀ c, o c ≤ 1)
    (hΦ : ∀ c, 0 ≤ Φ c) (hg : ∀ c d : Cut X, c.x ≤ d.x → g c ≤ g d)
    (hcut : ∀ l c r : Cut X, 0 ≤ l.x → r.x ≤ 1 → ρ < r.x-l.x → Good l r → Best A gain l c r →
      β*(r.x-l.x) ≤ c.x-l.x ∧ β*(r.x-l.x) ≤ r.x-c.x ∧ (r.x-l.x ≤ H → o c = 0))
    (hfull : ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → ρ < r.x-l.x → ∃ c, A l c r)
    (hbad : ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → ρ < r.x-l.x → ¬ Good l r →
      (r.x-l.x)^3 ≤ Φ l + Φ r + (g r - g l) + u*(o l + o r))
    (hT : Grown A gain l T r) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hlr : l.x ≤ r.x)
    (hw : β*ρ ≤ r.x-l.x) :
    ∃ P, Prunes P T ∧ Leaves (fun l r => β*ρ ≤ r.x-l.x) l P r ∧
      P.sum (fun l r => (r.x-l.x)^3) l r ≤ P.sum (fun l r => ρ^2*(r.x-l.x) + (Φ l + Φ r)) l r +
        (g r - g l) + u*(o l + o r) + u*max 0 (2/(β*H)*(r.x-l.x)-2) := by
  classical
  have rest (l r : Cut X) : 0 ≤ u*(o l + o r) := mul_nonneg hu (add_nonneg (ho l) (ho r))
  have rest' (x : ℝ) : 0 ≤ u*max 0 x := mul_nonneg hu (le_max_left _ _)
  induction hT with
  | @leaf l r hn =>
    refine ⟨.leaf, .stop _, hw, ?_⟩
    have hs : r.x-l.x ≤ ρ := by
      by_contra hlt
      obtain ⟨c, hc⟩ := hfull l r h0 h1 (not_le.mp hlt)
      exact hn c hc
    have h3 : (r.x-l.x)^3 ≤ ρ^2*(r.x-l.x) := by
      have hL := sub_nonneg.mpr hlr
      calc (r.x-l.x)^3 = (r.x-l.x)^2*(r.x-l.x) := by ring
        _ ≤ _ := by gcongr
    simp only [Tree.sum]
    linarith [hΦ l, hΦ r, hg l r hlr, rest l r, rest' (2/(β*H)*(r.x-l.x)-2)]
  | @node l c r L R hb hL hR ihL ihR =>
    have hL0 := sub_nonneg.mpr hlr
    by_cases hs : r.x-l.x ≤ ρ
    · refine ⟨.leaf, .stop _, hw, ?_⟩
      have h3 : (r.x-l.x)^3 ≤ ρ^2*(r.x-l.x) := by
        calc (r.x-l.x)^3 = (r.x-l.x)^2*(r.x-l.x) := by ring
          _ ≤ _ := by gcongr
      simp only [Tree.sum]
      linarith [hΦ l, hΦ r, hg l r hlr, rest l r, rest' (2/(β*H)*(r.x-l.x)-2)]
    have hs := not_le.mp hs
    by_cases hG : Good l r
    swap
    · refine ⟨.leaf, .stop _, hw, ?_⟩
      have h3 := hbad l r h0 h1 hs hG
      have h4 : 0 ≤ ρ^2*(r.x-l.x) := by positivity
      simp only [Tree.sum]
      linarith [rest' (2/(β*H)*(r.x-l.x)-2)]
    obtain ⟨b1, b2, b3⟩ := hcut l c r h0 h1 hs hG hb
    obtain ⟨c1, c2⟩ := hA _ _ _ hb.1
    have b4 : β*ρ ≤ β*(r.x-l.x) := mul_le_mul_of_nonneg_left hs.le hβ.le
    obtain ⟨P, p1, p2, p3⟩ := ihL h0 (c2.le.trans h1) c1.le (b4.trans b1)
    obtain ⟨Q, q1, q2, q3⟩ := ihR (h0.trans c1.le) h1 c2.le (b4.trans b2)
    refine ⟨.node c P Q, .keep c p1 q1, ⟨p2, q2⟩, ?_⟩
    simp only [Tree.sum]
    have key : 2*o c + max 0 (2/(β*H)*(c.x-l.x)-2) + max 0 (2/(β*H)*(r.x-c.x)-2) ≤
        max 0 (2/(β*H)*(r.x-l.x)-2) := by
      have e : 2/(β*H)*(r.x-l.x) = 2/(β*H)*(c.x-l.x) + 2/(β*H)*(r.x-c.x) := by ring
      have x0 : 0 ≤ 2/(β*H)*(c.x-l.x) := by have := sub_pos.mpr c1; positivity
      have y0 : 0 ≤ 2/(β*H)*(r.x-c.x) := by have := sub_pos.mpr c2; positivity
      rcases le_or_gt (r.x-l.x) H with h5 | h5
      · rw [b3 h5, e]
        rcases max_cases 0 (2/(β*H)*(c.x-l.x)-2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases max_cases 0 (2/(β*H)*(r.x-c.x)-2) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rcases max_cases 0 (2/(β*H)*(c.x-l.x)+2/(β*H)*(r.x-c.x)-2) with ⟨h'', _⟩ | ⟨h'', _⟩ <;>
        rw [h, h', h''] <;> linarith
      · have big {y : ℝ} (hy : β*(r.x-l.x) ≤ y) : 2 ≤ 2/(β*H)*y := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : β*H ≤ β*(r.x-l.x) := by gcongr
          linarith
        have x1 := big b1
        have y1 := big b2
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), e]
        linarith [ho1 c]
    have := mul_le_mul_of_nonneg_left key hu
    linarith

end GrownTree
