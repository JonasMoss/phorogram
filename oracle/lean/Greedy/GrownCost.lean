import Greedy.GrownCell

/-!
# Every pruning pays

The loss of a tree is the bias of its bins plus the noise of its cuts (`loss_cost`). `cost_lower` adds
this up along a pruning of a grown tree. A long bin pays by its bias. A cut far from the middle pays
by its noise. A cut near the middle that leaves a short part is followed by a bin that pays by its
bias, or by a cut that pays by its noise. This holds at all places z in a set Z of good places, and Z
does not depend on the tree.
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {X : List ℝ} {A : Rule X} {l c r d e : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ}
  {b B K : ℝ} {τ : ℕ → ℝ} {T P : Tree X}

/-- Squared distance from f to its mean on a bin. -/
def bias (f : ℝ → ℝ) (l r : Cut X) : ℝ :=
  ∫ x in l.x..r.x, ((prim f r.x - prim f l.x)/(r.x-l.x) - f x)^2

/-- Bias of the bins plus noise of the cuts. -/
def cost (f : ℝ → ℝ) : Cut X → Tree X → Cut X → ℝ
  | l, .leaf, r => bias f l r
  | l, .node c L R, r => cost f l L c + cost f c R r + noiseSq f l c r

theorem loss_bias (hf : Continuous f) (h : l.x < r.x) :
    loss f l [] r = bias f l r + err f l r^2/(r.x-l.x) := by
  have i1 := hf.intervalIntegrable (μ := volume) l.x r.x
  have i2 := (hf.pow 2).intervalIntegrable (μ := volume) l.x r.x
  have hw := sub_pos.mpr h
  have e1 : height l r = (err f l r + (prim f r.x - prim f l.x))/(r.x-l.x) := by
    rw [eq_div_iff hw.ne', height_mul h, err]; ring
  simp only [loss, hist, bias]
  rw [bin_eq i1 i2, bin_eq i1 i2, ← prim_sub hf, e1]
  field_simp; ring

theorem bias_nonneg (h : l.x ≤ r.x) : 0 ≤ bias f l r :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem loss_cost (hf : Continuous f) (h : Leaves (fun l r => l.x < r.x) l T r) :
    T.sum (fun l r => loss f l [] r) l r = cost f l T r + err f l r^2/(r.x-l.x) := by
  induction T generalizing l r with
  | leaf => exact loss_bias hf h
  | node c L R hL hR => simp only [Tree.sum, cost, hL h.1, hR h.2, noiseSq]; ring

theorem cost_nonneg (hA : ∀ l c r, A l c r → Inside l c r) (h : Legal A l T r) (hlr : l.x < r.x) :
    0 ≤ cost f l T r := by
  induction T generalizing l r with
  | leaf => exact bias_nonneg hlr.le
  | node c L R hL hR =>
    have hc := hA _ _ _ h.1
    exact add_nonneg (add_nonneg (hL h.2.1 hc.1) (hR h.2.2 hc.2)) (noiseSq_nonneg hc)

/-- A bin with a point in the middle of the slope has bias of order w^3. -/
theorem bias_lower (hf : Continuous f) {u v κ t z : ℝ} (hs : SlopeOn f u v κ) (ht : 0 < t)
    (ht1 : t ≤ 1) (hu : u+t ≤ z) (hv : z+t ≤ v) (hl : l.x ≤ z) (hr : z ≤ r.x) (hlr : l.x < r.x)
    (h1 : r.x-l.x ≤ 1) : κ^2*t^3/96*(r.x-l.x)^3 ≤ bias f l r := by
  have hw := sub_pos.mpr hlr
  have h2 : t/2*(r.x-l.x) ≤ t := by nlinarith
  have h3 : t/2*(r.x-l.x) ≤ (r.x-l.x)/2 := by nlinarith
  have h4 : 0 < t/2*(r.x-l.x) := by positivity
  obtain ⟨a, a1, a2, a3, a4⟩ : ∃ a, l.x ≤ a ∧ a+t/2*(r.x-l.x) ≤ r.x ∧ u ≤ a ∧
      a+t/2*(r.x-l.x) ≤ v := by
    rcases le_total (z-l.x) (r.x-z) with hc | hc
    · exact ⟨z, hl, by linarith, by linarith, by linarith⟩
    · exact ⟨z-t/2*(r.x-l.x), by linarith, by linarith, by linarith, by linarith⟩
  have h5 := const_lower hf (a := a) (b := a+t/2*(r.x-l.x)) (by linarith) hs.pos.le (hs.slope.imp
    (fun h x y hx hxy hy => h x y (a3.trans hx) hxy (hy.trans a4))
    (fun h x y hx hxy hy => h x y (a3.trans hx) hxy (hy.trans a4)))
    ((prim f r.x - prim f l.x)/(r.x-l.x))
  refine le_trans (le_of_eq ?_) (h5.trans ?_)
  · ring
  · refine intervalIntegral.integral_mono_interval a1 (by linarith) a2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
    exact ((continuous_const.sub hf).pow 2).intervalIntegrable _ _

/-- The length of Z in a bin. -/
def len (Z : Set ℝ) (l r : Cut X) : ℝ := volume.real (Z ∩ Ioc l.x r.x)

theorem len_le (Z : Set ℝ) (h : l.x ≤ r.x) : len Z l r ≤ r.x-l.x := by
  refine (measureReal_mono inter_subset_right (by simp)).trans (le_of_eq ?_)
  rw [Real.volume_real_Ioc_of_le h]

theorem len_add (Z : Set ℝ) (l c r : Cut X) : len Z l r ≤ len Z l c + len Z c r := by
  refine (measureReal_mono (s₂ := (Z ∩ Ioc l.x c.x) ∪ (Z ∩ Ioc c.x r.x)) (fun x hx => ?_) ?_).trans
    (measureReal_union_le _ _)
  · rcases le_or_gt x c.x with h | h
    · exact .inl ⟨hx.1, hx.2.1, h⟩
    · exact .inr ⟨hx.1, h, hx.2.2⟩
  · exact ne_of_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(measure_mono inter_subset_right).trans_lt (by simp),
        (measure_mono inter_subset_right).trans_lt (by simp)⟩))

theorem len_zero {Z : Set ℝ} (h : ¬ ∃ z ∈ Z, l.x ≤ z ∧ z ≤ r.x) : len Z l r = 0 := by
  have : Z ∩ Ioc l.x r.x = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
    exact fun hx => h ⟨x, hx.1, hx.2.1.le, hx.2.2⟩
  simp [len, this]

/-- The constants of the argument and what they have to satisfy. Bins shorter than ρ count as short,
and a cut is near the middle if both parts keep a share β of the width. A cut in a short bin is
expensive if its noise is at least q₀. -/
structure Costs (b B K κ t ε γ h₀ ρ β q₀ q D k₀ : ℝ) : Prop where
  t0 : 0 < t
  t1 : t ≤ 1
  ρ0 : 0 < ρ
  β0 : 0 < β
  β1 : β ≤ 1
  k0 : 0 ≤ k₀
  ε1 : ε ≤ κ*(t/8)^2/16
  ε2 : ε ≤ t/16
  ε3 : ε ≤ b/2
  γ0 : 0 ≤ γ
  γ1 : 2*B*γ ≤ κ*(t/8)^2/16*ρ^2
  γ2 : γ ≤ t/16*ρ
  h : h₀ ≤ t/8*ρ
  hβ : 4*K^2*β ≤ b/(8*(B+1))*(κ*(t/8)^2/8)^2
  leaf : k₀ ≤ κ^2*t^3/96*(β*ρ)^2
  far : k₀ ≤ b/(8*(B+1))*(κ*(t/8)^2/8)^2/4*ρ^2
  next : k₀*ρ ≤ q₀
  err : ε*ρ/β^2 ≤ b/2
  D : 2*K*(ρ/β)+ε*ρ/β^2 ≤ D
  gap : 2*q₀+2*(K^2*ρ^3) ≤ b/2*(h₀/2)
  q : 2*(8*(√(B+1)+1)^2/b*(2*q₀+2*(K^2*ρ^3))) + 2*(K^2*ρ^3) ≤ q

/-- **Every pruning of a grown tree pays k₀ per unit of length of the good places.** -/
theorem cost_lower (h : Shape f b B K) (hR : Reads f X τ) {n t' : ℕ} (hn : X.length = n)
    {M ε γ h₀ ρ β q₀ q D C k₀ u v κ t : ℝ} (hs : SlopeOn f u v κ)
    (z : Sizes n t' M b B γ h₀ (β*ρ) D q C) (z' : Costs b B K κ t ε γ h₀ ρ β q₀ q D k₀)
    (hsc : s = lsScore ∨ s = logScore) (hA : ∀ l c r, A l c r → Inside l c r) (hAr : Rich A h₀ γ)
    {Z : Set ℝ} (hZ : ∀ x ∈ Z, u+t ≤ x ∧ x+t ≤ v)
    (hst : ∀ x ∈ Z, ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → l.x ≤ x → x ≤ r.x → ρ ≤ r.x-l.x →
      Still f l r (ε*(r.x-l.x)^2))
    (hcell : ∀ x ∈ Z, ∀ c : Cut X, 0 ≤ c.x → c.x ≤ 1 → |c.x-x| ≤ ρ →
      ¬ BadCell n t' (steps M) (first M) (blocks M) ((C+9)*√(Real.log M)) (4*√(Real.log M)) (slope M)
        (calm (C+5) M) τ ⌊n*prim f c.x/t'⌋₊)
    (hP : Prunes P T) (hT : Grown A (scoreGain s) l T r) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1)
    (hw : ρ ≤ r.x-l.x) : k₀ * len Z l r ≤ cost f l P r := by
  have hX : X ≠ [] := by
    intro h; rw [h] at hn; have := z.n0; simp at hn; omega
  have hk0 := z'.k0
  have hρ := z'.ρ0
  have hβ := z'.β0
  have hbp := h.pos
  have hB := h.one_le
  have hκ := hs.pos
  have ht := z'.t0
  set C₀ := b/(8*(B+1))*(κ*(t/8)^2/8)^2 with hC₀
  have hC0 : 0 < C₀ := by rw [hC₀]; positivity
  -- a bin that is not cut pays by its bias
  have leafpay (a a' : Cut X) (haa : a.x < a'.x) (hle : a'.x-a.x ≤ 1) (hbig : β*ρ ≤ a'.x-a.x) :
      k₀*len Z a a' ≤ bias f a a' := by
    have hw' := sub_pos.mpr haa
    by_cases hz : ∃ x ∈ Z, a.x ≤ x ∧ x ≤ a'.x
    · obtain ⟨x, hx, x1, x2⟩ := hz
      have := bias_lower h.cont hs ht z'.t1 (hZ x hx).1 (hZ x hx).2 x1 x2 haa hle
      refine le_trans ?_ this
      calc k₀*len Z a a' ≤ (κ^2*t^3/96*(β*ρ)^2)*(a'.x-a.x) := by
            refine mul_le_mul z'.leaf (len_le _ haa.le) measureReal_nonneg (by positivity)
        _ ≤ (κ^2*t^3/96*(a'.x-a.x)^2)*(a'.x-a.x) := by gcongr
        _ = _ := by ring
    · rw [len_zero hz, mul_zero]; exact bias_nonneg haa.le
  induction hP generalizing l r with
  | stop T =>
    have : l.x < r.x := by linarith
    exact leafpay l r this (by linarith)
      ((mul_le_of_le_one_left hρ.le z'.β1).trans hw)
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
    have hρ2 : ρ^2 ≤ (r.x-l.x)^2 := by gcongr
    have hκt : 0 ≤ κ*(t/8)^2/16 := by positivity
    have hS := hst x hx l r h0 h1 x1 x2 hw
    have hq := best_quad h hs hX hsc hA hAr ht z'.t1 h0 h1 x1 x2 hlr (hZ x hx).1 (hZ x hx).2 hS
      z'.ε1 z'.ε2 z'.ε3 z'.γ0 (z'.γ1.trans (by gcongr)) (z'.γ2.trans (by gcongr))
      (z'.h.trans (by gcongr)) hb
    rcases best_cut h h0 h1 hc hβ hq z'.hβ with hN' | ⟨b1, b2⟩
    · -- the cut is close to an end
      have : k₀*len Z l r ≤ C₀/4*(r.x-l.x)^3 := by
        calc _ ≤ (C₀/4*ρ^2)*(r.x-l.x) :=
              mul_le_mul z'.far (len_le _ hlr.le) measureReal_nonneg (by positivity)
          _ ≤ (C₀/4*(r.x-l.x)^2)*(r.x-l.x) := by gcongr
          _ = _ := by ring
      exact this.trans (hN'.trans (by linarith))
    -- the cut is near the middle
    have b3 : β*ρ ≤ β*(r.x-l.x) := by gcongr
    -- a short part with a good place, if it is cut again
    have short (a a' : Cut X) (hside : a = l ∧ a' = c ∨ a = c ∧ a' = r) (Q G : Tree X)
        (hQ : Prunes Q G) (hG : Grown A (scoreGain s) a G a') (hlt : a'.x-a.x < ρ) :
        k₀*len Z a a' ≤ cost f a Q a' := by
      have haa : a.x < a'.x ∧ β*(r.x-l.x) ≤ a'.x-a.x ∧ l.x ≤ a.x ∧ a'.x ≤ r.x := by
        rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c1, b1, le_rfl, c2.le⟩
        · exact ⟨c2, b2, c1.le, le_rfl⟩
      obtain ⟨g1, g2, g3, g4⟩ := haa
      cases hQ with
      | stop => exact leafpay a a' g1 (by linarith) (b3.trans g2)
      | @keep e E E' F F' hE hF =>
      cases hG with
      | node hbe hgE hgF =>
      have he := hA _ _ _ hbe.1
      have hcE := cost_nonneg (f := f) hA (hgE.legal.prune hE) he.1
      have hcF := cost_nonneg (f := f) hA (hgF.legal.prune hF) he.2
      have hNe := noiseSq_nonneg (f := f) he
      simp only [cost]
      by_cases hz : ∃ y ∈ Z, a.x ≤ y ∧ y ≤ a'.x
      swap
      · rw [len_zero hz, mul_zero]; positivity
      obtain ⟨y, hy, y1, y2⟩ := hz
      have hq₀ : 0 ≤ q₀ := (mul_nonneg hk0 hρ.le).trans z'.next
      have pay : q₀ ≤ noiseSq f a e a' := by
        by_contra hcheap
        have hSy := hst y hy l r h0 h1 (g3.trans y1) (y2.trans g4) hw
        have hwβ : r.x-l.x ≤ ρ/β := by rw [le_div_iff₀ hβ]; linarith
        have hε : 0 ≤ ε := by
          have := (abs_nonneg _).trans (hSy l r le_rfl hlr.le hlr.le le_rfl)
          exact nonneg_of_mul_nonneg_left this (by positivity)
        have rel {i j : Cut X} (i1 : l.x ≤ i.x) (i2 : j.x ≤ r.x) (ij : i.x < j.x)
            (iw : β*(r.x-l.x) ≤ j.x-i.x) : |err f i j| ≤ ε*ρ/β^2*(j.x-i.x) := by
          refine (hSy i j i1 (ij.le.trans i2) (i1.trans ij.le) i2).trans ?_
          calc ε*(r.x-l.x)^2 = ε*(r.x-l.x)*(r.x-l.x) := by ring
            _ ≤ ε*(ρ/β)*(r.x-l.x) := by gcongr
            _ = ε*ρ/β^2*(β*(r.x-l.x)) := by field_simp
            _ ≤ _ := by gcongr
        have hδ : 0 ≤ ε*ρ/β^2 := by positivity
        have hDρ : ε*ρ/β^2 ≤ D := by
          have : 0 ≤ 2*K*(ρ/β) := by have := h.lip_pos; positivity
          linarith [z'.D]
        have hquad : 0 < quad l c r := lt_of_lt_of_le (by positivity) hq
        obtain ⟨σ, hσ, hpk⟩ := peak_side h hX hsc hA h0 h1 hb hquad (δ := ε*ρ/β^2)
          (by linarith [z'.err]) (rel le_rfl c2.le c1 b1) (rel c1.le le_rfl c2 b2)
        have hpk' : ∀ d, A l d r → σ*err f c d ≤ D*|d.x-c.x| := fun d hd => by
          refine (hpk d hd).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
          have : 2*K*(r.x-l.x) ≤ 2*K*(ρ/β) := by have := h.lip_pos; gcongr
          linarith [z'.D]
        have ea := rel g3 g4 g1 g2
        have quiet : QuietPart f A (h₀/2) q D a a' := by
          refine ⟨ea.trans (mul_le_mul_of_nonneg_right hDρ (sub_pos.mpr g1).le),
            fun d hd d1 d2 => ?_⟩
          exact (calm_all h hX hsc hA (h0.trans g3) (g4.trans h1) hbe (not_le.mp hcheap).le hq₀
            hlt.le (ea.trans (mul_le_mul_of_nonneg_right z'.err (sub_pos.mpr g1).le)) z'.gap hd d1
            d2).trans z'.q
        refine hcell y hy c (h0.trans c1.le) (c2.le.trans h1) ?_ (calm_cell h hR hn z hAr hA h0 h1
          (b3.trans b1) (b3.trans b2) ⟨σ, hσ, hpk'⟩ ?_)
        · rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [abs_le] <;> constructor <;> linarith
        · rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl quiet
          · exact .inr quiet
      have : k₀*len Z a a' ≤ q₀ := by
        refine le_trans ?_ z'.next
        gcongr
        exact (len_le _ g1.le).trans hlt.le
      linarith
    have part (a a' : Cut X) (hside : a = l ∧ a' = c ∨ a = c ∧ a' = r) (Q G : Tree X)
        (hQ : Prunes Q G) (hG : Grown A (scoreGain s) a G a')
        (ih : ρ ≤ a'.x-a.x → k₀*len Z a a' ≤ cost f a Q a') :
        k₀*len Z a a' ≤ cost f a Q a' := by
      rcases le_or_gt ρ (a'.x-a.x) with hle | hlt
      · exact ih hle
      · exact short a a' hside Q G hQ hG hlt
    have p1 := part l c (.inl ⟨rfl, rfl⟩) _ _ hL hgL fun hle => ihL hgL h0 (c2.le.trans h1) hle
    have p2 := part c r (.inr ⟨rfl, rfl⟩) _ _ hR' hgR fun hle => ihR hgR (h0.trans c1.le) h1 hle
    have p3 := mul_le_mul_of_nonneg_left (len_add Z l c r) hk0
    linarith

end GrownTree
