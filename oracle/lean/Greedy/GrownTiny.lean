import Greedy.GrownPeel
import Greedy.GrownReads

/-!
# Very small least widths: every pruning pays

`tiny_cost`: suppose that a bin with an observation at its end always has a cut that gains at least
G. Then every pruning of a grown tree costs at least a constant times (G/n)^(2/3).
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {X : List ℝ} {l c r : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ} {b B K : ℝ} {T P : Tree X}

/-- The constants. Bins shorter than ρ count as short. A cut in the middle leaves both parts a share
β of the width. G/n is the gain of a peeled bin, and q is what the next cut then costs. -/
structure TinyCosts (b B K κ t ε w ρ β g q k₀ : ℝ) : Prop where
  t0 : 0 < t
  t1 : t ≤ 1
  ρ0 : 0 < ρ
  β0 : 0 < β
  β1 : β ≤ 1
  k0 : 0 ≤ k₀
  w0 : 0 < w
  ε1 : ε ≤ κ*(t/8)^2/16
  ε2 : ε ≤ t/16
  ε3 : ε ≤ b/2
  short : ρ/β ≤ t
  w1 : w ≤ t/8*ρ
  w2 : 4*w ≤ β*ρ
  hβ : 4*K^2*β ≤ b/(8*(B+1))*(κ*(t/8)^2/8)^2
  leaf : k₀ ≤ κ^2*t^3/96*ρ^2
  far : k₀ ≤ b/(8*(B+1))*(κ*(t/8)^2/8)^2/4*ρ^2
  child : k₀*(ρ/β) ≤ κ^2/12*(β*ρ)^3
  next : k₀*(ρ/β) ≤ q
  err : ε*ρ/β^2 ≤ b/2
  gain : 2*q+2*(K^2*(ρ/β)^3) ≤ b/4*g

/-- **Every pruning pays k₀ per unit of length of the good places.** -/
theorem tiny_cost (h : Shape f b B K) {κ t ε w ρ β g q k₀ u v : ℝ} (hs : SlopeOn f u v κ)
    (z : TinyCosts b B K κ t ε w ρ β g q k₀) (hX : X ≠ []) (hsc : s = lsScore ∨ s = logScore)
    (hG : Spike s w (B+1) (X.length*g)) {Z : Set ℝ} (hZ : ∀ x ∈ Z, u+t ≤ x ∧ x+t ≤ v)
    (hst : ∀ x ∈ Z, ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → l.x ≤ x → x ≤ r.x → ρ ≤ r.x-l.x →
      Still f l r (ε*(r.x-l.x)^2))
    (hP : Prunes P T) (hT : Grown (realRule w) (scoreGain s) l T r) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1)
    (hw : ρ ≤ r.x-l.x) : k₀ * len Z l r ≤ cost f l P r := by
  have hA : ∀ l c r : Cut X, realRule w l c r → Inside l c r := fun _ _ _ h => h.1
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  have hk0 := z.k0
  have hρ := z.ρ0
  have hβ := z.β0
  have hbp := h.pos
  have hB := h.one_le
  have hκ := hs.pos
  have ht := z.t0
  have hw0' := z.w0
  set C₀ := b/(8*(B+1))*(κ*(t/8)^2/8)^2 with hC₀
  have hC0 : 0 < C₀ := by rw [hC₀]; positivity
  have hρβ : ρ ≤ ρ/β := by rw [le_div_iff₀ hβ]; exact mul_le_of_le_one_right hρ.le z.β1
  induction hP generalizing l r with
  | stop T =>
    have haa : l.x < r.x := by linarith
    have hw' := sub_pos.mpr haa
    by_cases hz : ∃ x ∈ Z, l.x ≤ x ∧ x ≤ r.x
    · obtain ⟨x, hx, x1, x2⟩ := hz
      refine le_trans ?_ (bias_lower h.cont hs ht z.t1 (hZ x hx).1 (hZ x hx).2 x1 x2 haa
        (by linarith))
      calc k₀*len Z l r ≤ (κ^2*t^3/96*ρ^2)*(r.x-l.x) :=
            mul_le_mul z.leaf (len_le _ haa.le) measureReal_nonneg (by positivity)
        _ ≤ (κ^2*t^3/96*(r.x-l.x)^2)*(r.x-l.x) := by gcongr
        _ = _ := by ring
    · rw [len_zero hz, mul_zero]; exact bias_nonneg haa.le
  | @keep c L L' R R' hL hR' ihL ihR =>
    cases hT with
    | node hb hgL hgR =>
    have hc := hA _ _ _ hb.1
    have c1 := hc.1
    have c2 := hc.2
    have hcL := cost_nonneg (f := f) hA (hgL.legal.prune hL) c1
    have hcR := cost_nonneg (f := f) hA (hgR.legal.prune hR') c2
    have hN := noiseSq_nonneg (f := f) hc
    simp only [cost]
    have hlr := c1.trans c2
    have hw0 := sub_pos.mpr hlr
    by_cases hz : ∃ x ∈ Z, l.x ≤ x ∧ x ≤ r.x
    swap
    · rw [len_zero hz, mul_zero]; positivity
    obtain ⟨x, hx, x1, x2⟩ := hz
    have hS := hst x hx l r h0 h1 x1 x2 hw
    have hq := best_quad (γ := 0) (h₀ := t/8*ρ) h hs hX hsc hA
      (rich_real z.w1 (by positivity) le_rfl) ht z.t1 h0 h1 x1 x2 hlr (hZ x hx).1 (hZ x hx).2 hS
      z.ε1 z.ε2 z.ε3 le_rfl (by rw [mul_zero]; positivity) (by positivity) (by gcongr) hb
    rcases best_cut h h0 h1 hc hβ hq z.hβ with hN' | ⟨b1, b2⟩
    · -- the cut is close to an end
      have : k₀*len Z l r ≤ C₀/4*(r.x-l.x)^3 := by
        calc _ ≤ (C₀/4*ρ^2)*(r.x-l.x) :=
              mul_le_mul z.far (len_le _ hlr.le) measureReal_nonneg (by positivity)
          _ ≤ (C₀/4*(r.x-l.x)^2)*(r.x-l.x) := by gcongr
          _ = _ := by ring
      exact this.trans (hN'.trans (by linarith))
    -- both parts are long
    by_cases hlong : ρ ≤ c.x-l.x ∧ ρ ≤ r.x-c.x
    · have p1 := ihL hgL h0 (c2.le.trans h1) hlong.1
      have p2 := ihR hgR (h0.trans c1.le) h1 hlong.2
      have p3 := mul_le_mul_of_nonneg_left (len_add Z l c r) hk0
      linarith
    -- one part is short, so the bin is not much longer than ρ
    have hwβ : r.x-l.x ≤ ρ/β := by
      rw [le_div_iff₀ hβ]
      rcases not_and_or.mp hlong with h' | h' <;> linarith [not_le.mp h']
    have b3 : β*ρ ≤ β*(r.x-l.x) := by gcongr
    have hε : 0 ≤ ε := by
      have := (abs_nonneg _).trans (hS l r le_rfl hlr.le hlr.le le_rfl)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have rel {i j : Cut X} (i1 : l.x ≤ i.x) (i2 : j.x ≤ r.x) (ij : i.x < j.x)
        (iw : β*(r.x-l.x) ≤ j.x-i.x) : |err f i j| ≤ b/2*(j.x-i.x) := by
      refine (hS i j i1 (ij.le.trans i2) (i1.trans ij.le) i2).trans ?_
      calc ε*(r.x-l.x)^2 = ε*(r.x-l.x)*(r.x-l.x) := by ring
        _ ≤ ε*(ρ/β)*(r.x-l.x) := by gcongr
        _ = ε*ρ/β^2*(β*(r.x-l.x)) := by field_simp
        _ ≤ _ := mul_le_mul z.err iw (by positivity) (by positivity)
    have heights {i j : Cut X} (i1 : l.x ≤ i.x) (i2 : j.x ≤ r.x) (ij : i.x < j.x)
        (iw : β*(r.x-l.x) ≤ j.x-i.x) : b/2 ≤ height i j ∧ height i j ≤ B+1 := by
      have := h.height_near (h0.trans i1) ij (i2.trans h1) (rel i1 i2 ij iw)
      exact ⟨by linarith [this.1], by linarith [this.2, h.le_one]⟩
    have hpt := cut_at_point hX hsc hb (lt_of_lt_of_le (by positivity) hq)
      (lt_of_lt_of_le (by positivity) (heights le_rfl c2.le c1 b1).1)
      (lt_of_lt_of_le (by positivity) (heights c1.le le_rfl c2 b2).1)
      (by linarith [z.w2]) (by linarith [z.w2])
    -- the part with the observation pays for the whole bin
    have pays (a a' : Cut X) (Q G : Tree X) (hQ : Prunes Q G)
        (hG' : Grown (realRule w) (scoreGain s) a G a') (i1 : l.x ≤ a.x) (i2 : a'.x ≤ r.x)
        (ij : a.x < a'.x) (iw : β*(r.x-l.x) ≤ a'.x-a.x)
        (hd : ∃ d, realRule w a d a' ∧ Peels w a d a') : k₀*(ρ/β) ≤ cost f a Q a' := by
      cases hQ with
      | stop =>
        have a1 : u ≤ a.x := by linarith [(hZ x hx).1, z.short]
        have a2 : a'.x ≤ v := by linarith [(hZ x hx).2, z.short]
        have := const_lower h.cont ij.le hκ.le (hs.slope.imp
          (fun h x y hx hxy hy => h x y (a1.trans hx) hxy (hy.trans a2))
          (fun h x y hx hxy hy => h x y (a1.trans hx) hxy (hy.trans a2)))
          ((prim f a'.x - prim f a.x)/(a'.x-a.x))
        refine z.child.trans (le_trans ?_ this)
        have : β*ρ ≤ a'.x-a.x := b3.trans iw
        gcongr
      | @keep e E E' F F' hE hF =>
      cases hG' with
      | node hbe hgE hgF =>
      have he := hA _ _ _ hbe.1
      have hcE := cost_nonneg (f := f) hA (hgE.legal.prune hE) he.1
      have hcF := cost_nonneg (f := f) hA (hgF.legal.prune hF) he.2
      simp only [cost]
      obtain ⟨d, hd, hpe⟩ := hd
      obtain ⟨g1, g2⟩ := heights i1 i2 ij iw
      have k1 := (hG a d a' (hA _ _ _ hd) (lt_of_lt_of_le (by positivity) g1) g2 hpe).trans
        (hbe.2 d hd)
      have k2 := k1.trans (gain_le_quad hX hsc he (by positivity) (by linarith [h.le_one]) g1)
      have k3 : g ≤ 2/(b/2)*quad a e a' := le_of_mul_le_mul_left k2 hn
      have k4 : b/4*g ≤ quad a e a' := by
        calc b/4*g ≤ b/4*(2/(b/2)*quad a e a') := by gcongr
          _ = _ := by field_simp; norm_num
      have sig : bend f a e a'^2 ≤ K^2*(ρ/β)^3*((e.x-a.x)*(a'.x-e.x)*(a'.x-a.x)) := by
        refine (h.bend_le (h0.trans i1) (i2.trans h1) he).trans ?_
        have p1 := sub_pos.mpr he.1
        have p2 := sub_pos.mpr he.2
        have : (e.x-a.x)*(a'.x-e.x)*(a'.x-a.x) ≤ (ρ/β)^3 := by
          calc _ ≤ (ρ/β)*(ρ/β)*(ρ/β) := by gcongr <;> linarith
            _ = _ := by ring
        gcongr
      have k5 := (quad_noise he sig).1
      linarith [z.gain, z.next]
    have hlen : k₀*len Z l r ≤ k₀*(ρ/β) := by gcongr; exact (len_le _ hlr.le).trans hwβ
    rcases peel hpt hw0' (l := l) (r := r) (by linarith [z.w2]) (by linarith [z.w2]) with hd | hd
    · have := pays l c _ _ hL hgL le_rfl c2.le c1 b1 hd
      linarith
    · have := pays c r _ _ hR' hgR c1.le le_rfl c2 b2 hd
      linarith

/-- The conditions can be met if g is large against 1/n and w is small. Here ρ^3 is of order g. -/
theorem tiny_numbers {b B K κ t : ℝ} (hb : 0 < b) (hB : 1 ≤ B) (hκ : 0 < κ) (ht : 0 < t)
    (ht1 : t ≤ 1) : ∃ ε > 0, ∃ ξ > 0, ξ ≤ 1 ∧ ∃ k > 0, ∃ ω > 0, ∀ y w : ℝ, 0 < y → y ≤ 1 → 0 < w →
      w ≤ ω*y → ∃ β q, TinyCosts b B K κ t ε w (ξ*y) β (y^3) q (k*y^2) := by
  set C₀ := b/(8*(B+1))*(κ*(t/8)^2/8)^2 with hC₀
  have hC0 : 0 < C₀ := by positivity
  set ε := min (κ*(t/8)^2/16) (min (t/16) (b/2)) with hε
  have hε0 : 0 < ε := by positivity
  set β := min 1 (C₀/(4*K^2+1)) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := min_le_left _ _
  set ξ := min 1 (min (β*t) (min (β^2*b/(2*ε)) (b*β^3/(16*K^2+1)))) with hξ
  have hξ0 : 0 < ξ := by positivity
  have x1 : ξ ≤ 1 := min_le_left _ _
  have x2 : ξ ≤ β*t := (min_le_right _ _).trans (min_le_left _ _)
  have x3 : ξ ≤ β^2*b/(2*ε) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have x4 : ξ ≤ b*β^3/(16*K^2+1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set k := min (κ^2*t^3/96*ξ^2) (min (C₀/4*ξ^2) (min (κ^2/12*β^4*ξ^2) (b/16*β/ξ))) with hk
  have hk0 : 0 < k := by positivity
  have k1 : k ≤ κ^2*t^3/96*ξ^2 := min_le_left _ _
  have k2 : k ≤ C₀/4*ξ^2 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : k ≤ κ^2/12*β^4*ξ^2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : k ≤ b/16*β/ξ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε0, ξ, hξ0, x1, k, hk0, min (t/8*ξ) (β*ξ/4), by positivity,
    fun y w hy hy1 hw hwy => ⟨β, b/16*y^3, ?_⟩⟩
  have w1 : w ≤ t/8*ξ*y := hwy.trans (by gcongr; exact min_le_left _ _)
  have w2 : w ≤ β*ξ/4*y := hwy.trans (by gcongr; exact min_le_right _ _)
  exact
    { t0 := ht, t1 := ht1, ρ0 := by positivity, β0 := hβ0, β1 := hβ1, k0 := by positivity
      w0 := hw
      ε1 := min_le_left _ _
      ε2 := (min_le_right _ _).trans (min_le_left _ _)
      ε3 := (min_le_right _ _).trans (min_le_right _ _)
      short := by
        rw [div_le_iff₀ hβ0]
        calc ξ*y ≤ ξ*1 := by gcongr
          _ ≤ _ := by linarith
      w1 := by linarith
      w2 := by linarith
      hβ := by
        have : β ≤ C₀/(4*K^2+1) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      leaf := by
        calc k*y^2 ≤ κ^2*t^3/96*ξ^2*y^2 := by gcongr
          _ = _ := by ring
      far := by
        calc k*y^2 ≤ C₀/4*ξ^2*y^2 := by gcongr
          _ = _ := by ring
      child := by
        calc k*y^2*(ξ*y/β) ≤ κ^2/12*β^4*ξ^2*y^2*(ξ*y/β) := by gcongr
          _ = _ := by field_simp
      next := by
        calc k*y^2*(ξ*y/β) ≤ b/16*β/ξ*y^2*(ξ*y/β) := by gcongr
          _ = _ := by field_simp
      err := by
        rw [le_div_iff₀ (by positivity)] at x3
        rw [div_le_iff₀ (by positivity)]
        calc ε*(ξ*y) ≤ ε*(ξ*1) := by gcongr
          _ ≤ _ := by linarith
      gain := by
        rw [le_div_iff₀ (by positivity)] at x4
        have h1 : ξ^3 ≤ ξ := pow_le_of_le_one hξ0.le x1 (by norm_num)
        have h2 : K^2*ξ^3 ≤ b*β^3/16 := by
          have : K^2*ξ^3 ≤ K^2*ξ := by gcongr
          linarith
        have h3 : K^2*(ξ*y/β)^3 ≤ b/16*y^3 := by
          have : K^2*(ξ*y/β)^3 = K^2*ξ^3*(y^3/β^3) := by field_simp
          rw [this]
          calc _ ≤ b*β^3/16*(y^3/β^3) := by gcongr
            _ = _ := by field_simp
        linarith }

end GrownTree
