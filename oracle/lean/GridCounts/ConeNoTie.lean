module
public import GridCounts.ConeTwoSided
import Mathlib.Tactic

/-! # Two different first knots almost surely give different costs

For oracle/notes/ratio-one-general.md, §3, Lemma 1. At a fixed price,
condition on all increments after the earlier first knot. The two whole
costs are quadratics in the preceding independent Gaussian increment.
The leading coefficients differ, so each section has at most two roots.
-/

open Set MeasureTheory ProbabilityTheory Real OracleCount.Penalised.Local
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem two_roots {a b : ℝ} (ha : 0 < a) (hb : a < b) (d f g : ℝ) :
    {z : ℝ | z^2/a + f = (z+d)^2/b + g}.Finite := by
  let E := {z : ℝ | z^2/a + f = (z+d)^2/b + g}
  rcases E.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · change E.Finite
    rw [he]
    exact finite_empty
  have hb' : 0 < b := ha.trans hb
  have eq (z : ℝ) (hz : z ∈ E) :
      z^2*b + f*(a*b) = (z+d)^2*a + g*(a*b) := by
    change z^2/a + f = (z+d)^2/b + g at hz
    field_simp at hz
    linarith only [hz]
  refine ((finite_singleton (2*a*d/(b-a)-x)).insert x).subset ?_
  intro z hz
  by_cases h : z = x
  · exact Or.inl h
  right
  have e : (z-x)*((z+x)*(b-a)-2*a*d) = 0 := by linarith only [eq z hz,eq x hx]
  have he := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h)
  exact (eq_sub_iff_add_eq.mpr ((eq_div_iff (sub_pos.mpr hb).ne').mpr (sub_eq_zero.mp he)))

abbrev lineLaw := wiener.prod wiener

/-- Increments after t, extended by zero to the left. -/
def futurePath (t : ℝ) (p : Path × Path) (z : ℝ) : ℝ :=
  linePath p (max t z) - linePath p t

private theorem future_law {s t : ℝ} (hst : s < t) :
    HasLaw (fun p => (futurePath t p, linePath p t - linePath p s))
      ((lineLaw.map (futurePath t)).prod (gaussianReal 0 (t-s).toNNReal)) lineLaw := by
  let B := fun (x : ℝ≥0) p => linePath p (s+x) - linePath p s
  let r := (t-s).toNNReal
  have hr : s+(r:ℝ) = t := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)]; ring
  have h := (linePath_brownian s).toIsPreBrownianReal
  have he : (fun p => linePath p t - linePath p s) = B r := by unfold B; rw [hr]
  simp_rw [fun p => congrFun he p]
  have hm : Measurable (futurePath t) := by
    refine Measurable.of_eval fun z => ?_
    unfold futurePath linePath
    fun_prop
  refine IndepFun.hasLaw_prod (hasLaw_map hm.aemeasurable) (h.hasLaw_eval r) ?_
  have hf : futurePath t = (fun f : ℝ≥0 → ℝ => fun z : ℝ => f (z-t).toNNReal) ∘
      (fun p x => B (r+x) p - B r p) := by
    funext p z
    have ht : s+((r+(z-t).toNNReal : ℝ≥0):ℝ) = max t z := by
      rw [NNReal.coe_add,← add_assoc,hr,Real.coe_toNNReal']
      rcases le_total t z with h|h
      · rw [max_eq_left (by linarith : 0 ≤ z-t),max_eq_right h]; ring
      · rw [max_eq_right (by linarith : z-t ≤ 0),max_eq_left h,add_zero]
    simp only [Function.comp_apply,B,ht,hr,sub_sub_sub_cancel_right,futurePath]
  rw [hf]
  exact (h.indepFun_shift r).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
    (measurable_pi_apply (⟨r,le_rfl⟩ : Iic r))

theorem no_first_tie {s t w : ℝ} (hst : s < t) (htw : t < w)
    {f g : (ℝ → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∀ᵐ p ∂lineLaw, (linePath p t-linePath p s)^2/(t-s) + f (futurePath t p) ≠
      (linePath p w-linePath p s)^2/(w-s) + g (futurePath t p) := by
  let Q := fun v : (ℝ → ℝ) × ℝ =>
    v.2^2/(t-s) + f v.1 ≠ (v.2+v.1 w)^2/(w-s) + g v.1
  have h := future_law hst
  have he : ∀ᵐ p ∂lineLaw, Q (futurePath t p,linePath p t-linePath p s) := by
    refine ae_of_ae_map h.aemeasurable (p := Q) ?_
    rw [h.map_eq]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    filter_upwards with y
    have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.mpr (sub_pos.mpr hst)).ne'
    rw [ae_iff]
    simp only [Q,ne_eq,not_not]
    exact (two_roots (sub_pos.mpr hst) (sub_lt_sub_right htw s) (y w) (f y) (g y)).measure_zero _
  filter_upwards [he] with p hp
  simpa only [Q,futurePath,max_eq_right htw.le,sub_add_sub_cancel', sub_add_sub_cancel] using hp

end OracleCount.GridCone
