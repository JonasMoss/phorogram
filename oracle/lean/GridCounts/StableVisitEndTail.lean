module
public import GridCounts.StableVisitRough
public import GridCounts.StableGaussianTail
import Mathlib.Tactic

/-! # A conditional cutoff at both ends of a Gaussian bridge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
One may condition on the two ends of a subinterval in addition to the
preceding trace and the total increment. Each endpoint residual has
variance at most one step even on a long subinterval.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u l b c d e z H : ℝ}

private def visitEndData (l b c d e : ℝ) (p : Path × Path) :=
  (slopeTrace l b p, linePath p c-linePath p b,
    linePath p d-linePath p b, linePath p e-linePath p b)

private theorem visitEnd_indep (hl : l ≤ b) (hb : b ≤ d) (hd : d < z) (he : z < e)
    (hc : e ≤ c) :
    IndepFun (visitEndData l b c d e)
      (fun p => linePath p z - splitChord (linePath p) z d e) lineLaw := by
  let B := fun (t : ℝ≥0) p => linePath p (l+t) - linePath p l
  have h : IsPreBrownianReal B lineLaw := (linePath_brownian l).toIsPreBrownianReal
  let q (x : ℝ) := (x-l).toNNReal
  have hq (x : ℝ) (hx : l ≤ x) : (q x : ℝ) = x-l := Real.coe_toNNReal _ (sub_nonneg.mpr hx)
  have hld := hl.trans hb
  have hlz := hld.trans hd.le
  have hle := hlz.trans he.le
  have hq₁ : q d < q z := NNReal.coe_lt_coe.mp (by rw [hq d hld,hq z hlz]; linarith)
  have hq₂ : q z < q e := NNReal.coe_lt_coe.mp (by rw [hq z hlz,hq e hle]; linarith)
  have hB (x : ℝ) (hx : l ≤ x) (p : Path × Path) :
      B (q x) p = linePath p x - linePath p l := by
    unfold B
    rw [hq x hx,add_sub_cancel]
  have hY : (fun p => linePath p z - splitChord (linePath p) z d e) =
      sideDeviation B (q d) (q z) (q e) := by
    funext p
    unfold sideDeviation splitChord
    rw [hB z hlz,hB d hld,hB e hle,hq z hlz,hq d hld,hq e hle]
    simp only [sub_sub_sub_cancel_right]
    ring
  let t (x : ℝ) := if e ≤ x then q x else q (min d x)
  have ht (x) : t x ≤ q d ∨ q e ≤ t x := by
    unfold t
    split
    · exact .inr (Real.toNNReal_mono (sub_le_sub_right ‹e ≤ x› l))
    exact .inl (Real.toNNReal_mono (sub_le_sub_right (min_le_left d x) l))
  let f := fun w : ℝ → ℝ =>
    (fun v => w (min b (max l v)), w c-w b, w d-w b, w e-w b)
  have hf : Measurable f := Measurable.prodMk
    (Measurable.of_eval fun v => measurable_pi_apply _) (by fun_prop)
  have ht' (x : ℝ) (hx : l ≤ x) (hx' : x ≤ d ∨ e ≤ x) (p : Path × Path) :
      B (t x) p = linePath p x - linePath p l := by
    unfold t
    split
    · exact hB _ hx p
    rw [min_eq_right (hx'.resolve_right ‹¬ e ≤ x›)]
    exact hB _ hx p
  have hX : visitEndData l b c d e = f ∘ (fun p i => B (t i) p) := by
    funext p
    refine Prod.ext (funext fun v => ?_) ?_
    · exact (ht' _ (le_min hl (le_max_left l v)) (.inl ((min_le_left _ _).trans hb)) p).symm
    · simp only [visitEndData,Function.comp_apply,f,ht' c (hle.trans hc) (.inr hc),
        ht' b hl (.inl hb),ht' d hld (.inl le_rfl),ht' e hle (.inr le_rfl),
        sub_sub_sub_cancel_right]
  rw [hX,hY]
  exact (sideDeviation_indep h hq₁ hq₂ t ht).comp hf measurable_id


private theorem visitEnd_one (hu : 0 < u) (hH : 0 < H) (hl : l ≤ b) (hb : b ≤ d)
    (hd : d < z) (he : z < e) (hc : e ≤ c) (hv : (z-d)*(e-z)/(e-d) ≤ u)
    (E : Set ((ℝ → ℝ) × ℝ × ℝ × ℝ)) (hE : MeasurableSet E) :
    lineLaw.real {p | visitEndData l b c d e p ∈ E ∧
      H*√u < |linePath p z - splitChord (linePath p) z d e|} ≤
      lineLaw.real {p | visitEndData l b c d e p ∈ E} * (16/H^4) := by
  let Y := fun p => linePath p z - splitChord (linePath p) z d e
  let v := (z-d)*(e-z)/(e-d)
  have hv' : 0 < v := div_pos (mul_pos (sub_pos.mpr hd) (sub_pos.mpr he))
    (sub_pos.mpr (hd.trans he))
  have hT : MeasurableSet {x : ℝ | H*√u < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have hm := congrArg ENNReal.toReal
    ((visitEnd_indep hl hb hd he hc).measure_inter_preimage_eq_mul E _ hE hT)
  rw [ENNReal.toReal_mul] at hm
  refine le_trans hm.le (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  have hY : HasLaw Y (gaussianReal 0 v.toNNReal) lineLaw := (side_bridge_law (hl.trans hb) hd he).1
  let μ := normalProduct (0 : Fin 1 → ℝ) (fun _ => v.toNNReal)
  have hX : HasLaw (fun x : Fin 1 → ℝ => x 0) (gaussianReal 0 v.toNNReal) μ :=
    (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 v.toNNReal) 0).hasLaw
  change lineLaw.real {p | H*√u < |Y p|} ≤ _
  rw [hY.measureReal_eq (p := fun x => H*√u < |x|) hT,
    ← hX.measureReal_eq (p := fun x => H*√u < |x|) hT]
  have hs : 0 < H*√u := by positivity
  refine (stable_gaussian_tail (0 : Fin 1) hv' hs).trans ?_
  have hh : 32*v^2/(H*√u)^4 ≤ 32/H^4 := by
    rw [mul_pow,show (√u)^4 = u^2 by rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt hu.le]]
    field_simp
    exact pow_le_pow_left₀ hv'.le hv 2
  linarith only [(stable_two_tail hv' hs).trans hh,show 32/H^4 = 2*(16/H^4) by ring]

/-- Uniform Gaussian cutoff for the two endpoints under any measurable test
of the earlier trace, the total increment and the two subinterval heights. -/
theorem visitEnd_bound {α : ℝ} (ha : 0 < α) :
    ∃ H > (0 : ℝ), ∀ {u l b c d e : ℝ}, 0 < u → l ≤ b → b ≤ d → d < e → e ≤ c →
      ∀ E : Set ((ℝ → ℝ) × ℝ × ℝ × ℝ), MeasurableSet E →
        let G := {p | (slopeTrace l b p, linePath p c-linePath p b, linePath p d-linePath p b,
          linePath p e-linePath p b) ∈ E}
        lineLaw.real {p | p ∈ G ∧ visitEnd u (H*√u) (linePath p) d e} ≤ lineLaw.real G * α := by
  let H := 1+32/α
  have hH : 0 < H := by unfold H; positivity
  have hα : 16/H^4+16/H^4 ≤ α := by
    have hh : 1 ≤ H := le_add_of_nonneg_right (by positivity)
    rw [← add_div,div_le_iff₀' (by positivity),← div_le_iff₀ ha]
    exact le_trans (show (16+16)/α ≤ H by unfold H; linarith) (le_self_pow₀ hh (by decide))
  refine ⟨H,hH,?_⟩
  intro u l b c d e hu hl hb hde hc E hE G
  by_cases hs : d+u < e
  · let T := fun z => {p | p ∈ G ∧ H*√u < |linePath p z - splitChord (linePath p) z d e|}
    have hsub : {p | p ∈ G ∧ visitEnd u (H*√u) (linePath p) d e} ⊆ T (d+u) ∪ T (e-u) := by
      rintro p ⟨hp,_,ht|ht⟩
      · exact .inl ⟨hp,ht⟩
      · exact .inr ⟨hp,ht⟩
    have h₁ : lineLaw.real (T (d+u)) ≤ lineLaw.real G * (16/H^4) :=
      visitEnd_one hu hH hl hb (by linarith) hs hc
        ((div_le_iff₀ (sub_pos.mpr hde)).mpr (by nlinarith [sq_nonneg u])) E hE
    have h₂ : lineLaw.real (T (e-u)) ≤ lineLaw.real G * (16/H^4) :=
      visitEnd_one hu hH hl hb (show d < e-u by linarith) (by linarith) hc
        ((div_le_iff₀ (sub_pos.mpr hde)).mpr (by nlinarith [sq_nonneg u])) E hE
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add h₁ h₂).trans ?_))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hα measureReal_nonneg
  · simp only [visitEnd,hs,false_and,and_false,ofPred_false,measureReal_empty]
    exact mul_nonneg measureReal_nonneg ha.le

end OracleCount.GridCone
