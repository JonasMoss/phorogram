module
public import Penalised.FastSlopeSumRunEvent
import Mathlib.Tactic

/-! Equal-grid comparisons for a block that may contain isolated short bins. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunCompare
open Real Set Filter Topology ShapeReplace ShapeCompare SlopeSumTrial SlopeSumMarked
open scoped Classical
theorem compare {n m : ℕ} {X : Fin n → ℝ} {D E S : Bins} {F : ℝ × ℝ → ℝ}
    {w h α z v l r y a L R J A H δ x t K : ℝ}
    (hfit : Trial w x t 1 (marked α z X F) D)
    (hk : 0 ≤ K) (hmark : ∀ e, |F e| ≤ K) (hsub : E ⊆ D)
    (he : Piece l r E) (hs : S ⊆ E) (hv : 0 < v)
    (hm : 2 ≤ m) (hc : S.card = m) (hsize : (E \ S).card ≤ m)
    (hL : 0 < L) (hh : 0 < h) (hR : 0 ≤ R) (hA : a^2 ≤ A) (hu : 1/v^α ≤ H)
    (hl : x ≤ l) (hr : r ≤ t) (hJ : (r-l)/h ≤ J)
    (hδ : 0 < δ) (hspan : δ*h ≤ r-l)
    (hw : w ≤ δ*h/((m:ℝ)+1)) (hcut : h/L^6 ≤ δ*h/((m:ℝ)+1))
    (hlong : ∀ e ∈ S, δ*h ≤ e.2-e.1)
    (htiny : ∀ e ∈ E \ S, e.2-e.1 ≤ h/L^6)
    (est : ShapeBlock.Estimates X α z v l r y a h w L R) :
    ShapeCubic.Comparisons S (spacing h) m (ShapeCompare.total S h/m) a (z/L)
      (ShapeCompare.error m A J R (((4*(m:ℝ)+1)*K+1)*H) L) := by
  have hlr := sub_pos.mp ((mul_pos hδ hh).trans_le hspan)
  have hsz : E.card ≤ 2*m := by
    have := Finset.card_sdiff_add_card_eq_card hs
    omega
  have hgap := (ShapeUnequal.collapse he hlr hs hh hL hJ hsize htiny).2.2
  have ht : h/L^6 ≤ δ*h :=
    hcut.trans (div_le_self (mul_pos hδ hh).le (by simp))
  have h₁ (e) (h₀ : e ∈ S) := est.long e.1 e.2
    (he.proper _ (hs h₀)).1 (he.proper _ (hs h₀)).2.2
    (hfit.feasible.2 _ (hsub (hs h₀))) (ht.trans (hlong e h₀))
  have h₂ (e) (h₀ : e ∈ E \ S) := est.tiny e.1 e.2
    (he.proper _ (Finset.mem_sdiff.mp h₀).1).1
    (he.proper _ (Finset.mem_sdiff.mp h₀).1).2.2
    (hfit.feasible.2 _ (hsub (Finset.mem_sdiff.mp h₀).1)) (htiny e h₀)
  have hcurr := ShapeUnequal.upper he hlr hs hh hL h₁ h₂
  refine triplet hm hc hh (fun e h₀ => (he.proper _ (hs h₀)).2.1) ?_
  intro j hj hj'
  have hmin := min_width hj hj' hδ hspan hh hw
  have hlen := min_width hj hj' hδ hspan hh hcut
  obtain ⟨P,hf,hcard,_,hcand⟩ := ShapeEqual.comparison hj hlr hmin
    (fun t u h₁ _ h₂ heq => est.long t u h₁ h₂
      (hmin.trans_eq heq.symm) (hlen.trans_eq heq.symm))
  have hcount := Finset.card_le_card hs
  have hp := SlopeSumTriplet.replacement hfit hsub he hl hr hlr rfl hv hu hk
    (by omega : j ≤ E.card+1) hf hcard (fun e _ => hmark e) (fun e _ => hmark e)
  have hcard' : (E.card:ℝ)+j ≤ 3*(m:ℝ)+1 := by exact_mod_cast (by omega : E.card+j ≤ 3*m+1)
  have hgap' := length_gap hj hA hgap
  have hn := (one_div_pos.mpr (rpow_pos_of_pos hv α)).le.trans hu
  have ht' : (2*(E.card:ℝ)+1) ≤ 4*(m:ℝ)+1 := by
    linarith only [show (E.card:ℝ) ≤ 2*m by exact_mod_cast hsz]
  have hm' := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right ht' hk) (le_refl (1:ℝ))) hn
  unfold ShapeCubic.cost ShapeCubic.equal ShapeCompare.error ShapeCompare.total spacing
  apply le_of_mul_le_mul_right _ hL
  simp only [add_mul, mul_assoc _ (z/L) L,div_mul_cancel₀ _ hL.ne']
  rw [mul_sub (a^2*L),show a^2*L*(((r-l)/h)^3/(12*(j:ℝ)^2)) =
    a^2*((r-l)/h)^3/(12*(j:ℝ)^2)*L by ring] at hcand
  linarith only [hp,hcurr,hcand,hm',mul_le_mul_of_nonneg_right hcard' hR,
    mul_le_mul_of_nonneg_right hgap' hL.le]


theorem limit {V : ℕ → ℝ} (hL : Tendsto V atTop atTop)
    (m : ℕ) (A J C K c H : ℝ) :
    Tendsto (fun i => ShapeCompare.error m A J (C*√(V i*log (V i)))
      (((4*(m:ℝ)+1)*(K+c*log (V i))+1)*H) (V i)) atTop (𝓝 0) := by
  have h₁ := ShapeLinear.normalised_limit hL ((3*(m:ℝ)+1)*C)
  have h₂ := (tendsto_const_nhds (x := ((4*(m:ℝ)+1)*K+1)*H)).div_atTop hL
  have h₃ : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have h₄ := (tendsto_const_nhds (x := A*3*J^2*m)).div_atTop
    ((tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp hL)
  have ht := ((h₁.add h₂).add (h₃.const_mul ((4*(m:ℝ)+1)*c*H))).add h₄
  simp only [mul_zero,add_zero] at ht
  exact ht.congr fun i => by simp only [ShapeCompare.error,Function.comp_apply];ring

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunCompare
