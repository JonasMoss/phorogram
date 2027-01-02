module

public import PseudoRegular.ThinLocal
public import PseudoRegular.BrownianSegments
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d N : ℝ}


theorem fixedBlock_meas (h : IsBrownianReal W P) (a d x : ℝ) :
    Measurable (fun ω => brownianBlock h a d (x,ω)) :=
  (brownianBlock_meas h a d).comp (measurable_const.prodMk measurable_id)

private theorem endpoint_law (h : IsBrownianReal W P) (ha : 0 ≤ a) :
    P.map (fun ω => windowMk h 0 a ω 1) = (gaussianReal 0 1).map (fun z => √a * z) := by
  have he : (fun ω => windowMk h 0 a ω 1) =ᵐ[P] W a.toNNReal := by
    filter_upwards [windowMk_ae h 0 a, h.eval_zero_ae_eq_zero] with ω hw h0
    simp [hw,h0]
  rw [Measure.map_congr he,(h.hasLaw_eval a.toNNReal).map_eq,
    gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  ext
  simp [Real.coe_toNNReal _ ha,Real.sq_sqrt ha]

private theorem endpoint_indep (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    IndepFun (fun ω => windowMk h 0 a ω 1) (windowMk h a d) P := by
  let A : Bool → ℝ := fun i => if i then a else 0
  let D : Bool → ℝ := fun i => if i then d else a
  have hs : ∀ i j, i ≠ j → A i + D i ≤ A j ∨ A j + D j ≤ A i := by
    intro i j
    cases i <;> cases j <;> simp [A,D]
  have hh := (windowMk_indep h (a := A) (d := D)
    (by intro i; cases i; exact ha; exact hd) hs).indepFun (show false ≠ true by decide)
  exact hh.comp (show Measurable (fun X : Path => X 1) from ContinuousMap.measurable_iff_eval.mp measurable_id 1) measurable_id

/-- Joint starting height and increment path on the i-th block from
a fixed starting value at time zero, in local height units. -/
theorem fixedBlock_law (h : IsBrownianReal W P) (hd : 0 < d) (i : ℕ) (y : ℝ) :
    P.map (fun ω => brownianBlock h (i*d) d (√d*y,ω)) =
      ((gaussianReal 0 1).prod unitBrownianLaw).map
        (Prod.map (fun z => √d*(y + √i*z)) (fun X => √d • X)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let a := (i:ℝ)*d
  have ha : 0 ≤ a := by unfold a; positivity
  let f := fun ω => windowMk h 0 a ω 1
  have hf : Measurable f := ContinuousMap.measurable_iff_eval.mp (windowMk_meas h 0 a) 1
  have hg := windowMk_meas h a d
  have hi : IndepFun (fun ω => √d*y + f ω) (windowMk h a d) P :=
    (endpoint_indep h ha hd.le).comp (measurable_const.add measurable_id) measurable_id
  have he : P.map (fun ω => √d*y + f ω) = (gaussianReal 0 1).map
      (fun z => √d*(y+√i*z)) := by
    change P.map ((fun z => √d*y + z) ∘ f) = _
    rw [← Measure.map_map (by fun_prop) hf, endpoint_law h ha,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp only [Function.comp_apply,a,sqrt_mul (Nat.cast_nonneg i)]
    ring
  change P.map (fun ω => (√d*y + f ω,windowMk h a d ω)) = _
  have hm : Measurable (fun ω => √d*y + f ω) := measurable_const.add hf
  rw [hi.map_prod_eq_prod_map_map hm.aemeasurable hg.aemeasurable,
    he,windowMk_scaled h ha hd,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]

theorem fixedBlock_ae (h : IsBrownianReal W P) (x a d : ℝ) :
    ∀ᵐ ω ∂P, ∀ u : I, (brownianBlock h a d (x,ω)).1 + (brownianBlock h a d (x,ω)).2 u =
      x + W (a+d*u.val).toNNReal ω := by
  filter_upwards [windowMk_ae h 0 a,windowMk_ae h a d,h.eval_zero_ae_eq_zero] with ω hv hw h0 u
  simp only [brownianBlock, hv, hw, zero_add, show (1:I).val = (1:ℝ) from rfl, mul_one,
    Real.toNNReal_zero, h0]
  ring

theorem fixedBlock_image (h : IsBrownianReal W P) (x a : ℝ) (hd : 0 < d) :
    ∀ᵐ ω ∂P, levelBlock W (x,ω) a d =
      (fun t => d*t+a) '' (levelK (brownianBlock h a d (x,ω)) : Set ℝ) := by
  filter_upwards [fixedBlock_ae h x a d] with ω hv
  ext t
  constructor
  · rintro ⟨⟨h1,h2⟩,he⟩
    let u : I := ⟨(t-a)/d,div_nonneg (sub_nonneg.mpr h1) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩
    have hu : d*u.val+a=t := by
      change d*((t-a)/d)+a=t
      field_simp
      ring
    refine ⟨u.val,⟨u,?_,rfl⟩,hu⟩
    change (brownianBlock h a d (x,ω)).1 + (brownianBlock h a d (x,ω)).2 u = 0
    rw [hv u,add_comm a,hu]
    exact he
  rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
  change (brownianBlock h a d (x,ω)).1 + (brownianBlock h a d (x,ω)).2 u = 0 at hu
  rw [hv u,add_comm a] at hu
  exact ⟨⟨le_add_of_nonneg_left (mul_nonneg hd.le u.property.1),
    by linarith [mul_le_mul_of_nonneg_left u.property.2 hd.le]⟩,hu⟩

theorem fixedBlock_compact (h : IsBrownianReal W P) (x a : ℝ) (hd : 0 < d) :
    ∀ᵐ ω ∂P, IsCompact (levelBlock W (x,ω) a d) := by
  filter_upwards [fixedBlock_image h x a hd] with ω hv
  rw [hv]
  exact (levelK _).isCompact.image (by fun_prop)

theorem fixedBlock_cost (h : IsBrownianReal W P) (r : Bool) (x a : ℝ) (hd : 0 < d) :
    (fun ω => thinCost r 1 (levelBlock W (x,ω) a d)) =ᵐ[P]
      levelCost r d ∘ (fun ω => brownianBlock h a d (x,ω)) := by
  filter_upwards [fixedBlock_image h x a hd] with ω hv
  rw [hv]
  have he := thinCost_scale r (1/d^3) hd a (levelK (brownianBlock h a d (x,ω)))
  rw [mul_one_div_cancel (pow_ne_zero 3 hd.ne')] at he
  exact he

end OracleCount.PseudoRegular
