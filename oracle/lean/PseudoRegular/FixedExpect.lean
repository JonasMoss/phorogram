module

public import PseudoRegular.FixedBlock
public import PseudoRegular.UnitMax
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


theorem fixedBlock_cost_integrable (h : IsBrownianReal W P) (r : Bool) (x a : ℝ) (hd : 0 < d) :
    Integrable (fun ω => thinCost r 1 (levelBlock W (x,ω) a d)) P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm := (levelCost_meas r hd).comp (fixedBlock_meas h a d x)
  refine (integrable_const (d^3/12+1)).mono'
    (hm.aestronglyMeasurable.congr (fixedBlock_cost h r x a hd).symm) ?_
  filter_upwards [fixedBlock_compact h x a hd] with ω hc
  rw [Real.norm_of_nonneg (thinCost_nonneg zero_le_one hc)]
  exact (thinCost_le_visit r zero_le_one hc (t := a) (d := d) (fun _ ht => ht.1)).trans
    (mul_le_of_le_one_right (by positivity) (thinVisit_le_one _))

theorem fixedBlock_mean (h : IsBrownianReal W P) (r : Bool) (hd : 0 < d) (i : ℕ) (y : ℝ) :
    (∫ ω, thinCost r 1 (levelBlock W (√d*y,ω) (i*d) d) ∂P) =
      √d * ∫ z, thinMean r d (y + √i*z) ∂gaussianReal 0 1 := by
  let f := Prod.map (fun z => √d*(y+√i*z)) (fun X : Path => √d • X)
  have hm : Measurable f := by unfold f; fun_prop
  have he := fixedBlock_cost h r (√d*y) (i*d) hd
  have hi := (fixedBlock_cost_integrable h r (√d*y) (i*d) hd).congr he
  have hi' := (integrable_map_measure (levelCost_meas r hd).aestronglyMeasurable
    (fixedBlock_meas h _ _ _).aemeasurable).mpr hi
  rw [fixedBlock_law h hd] at hi'
  have hprod := (integrable_map_measure (levelCost_meas r hd).aestronglyMeasurable
    hm.aemeasurable).mp hi'
  have hp := integral_prod _ hprod
  simp only [Function.comp_apply] at hp
  rw [integral_congr_ae he]
  simp only [Function.comp_apply]
  rw [← integral_map (fixedBlock_meas h _ _ _).aemeasurable
    (levelCost_meas r hd).aestronglyMeasurable, fixedBlock_law h hd,
    integral_map hm.aemeasurable (levelCost_meas r hd).aestronglyMeasurable,
    hp, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => levelCost_integral_scale r hd _)

theorem fixedSet_mean (h : IsBrownianReal W P) (r : Bool) (hN : 0 < N) (x : ℝ) :
    (∫ ω, thinCost r 1 (levelSet W (√N*x,ω) N) ∂P) = √N * thinMean r N x := by
  simpa only [Nat.cast_zero,zero_mul,levelBlock_zero,Real.sqrt_zero,add_zero,
    integral_const,probReal_univ,one_smul] using fixedBlock_mean h r hN 0 x

theorem fixedBlock_visit (h : IsBrownianReal W P) (x a : ℝ) (hd : 0 < d) :
    (fun ω => thinVisit (levelBlock W (x,ω) a d)) =ᵐ[P]
      (fun p => thinVisit (levelK p)) ∘ (fun ω => brownianBlock h a d (x,ω)) := by
  filter_upwards [fixedBlock_image h x a hd] with ω hv
  rw [hv]
  simp only [thinVisit,Function.comp_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (Set.image_nonempty.mp h1)).elim
  · exact (h1 (h2.image _)).elim
  rfl

theorem fixedBlock_visit_integrable (h : IsBrownianReal W P) (x a : ℝ) (hd : 0 < d) :
    Integrable (fun ω => thinVisit (levelBlock W (x,ω) a d)) P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm := (thinVisit_meas.comp levelK_meas).comp (fixedBlock_meas h a d x)
  refine (integrable_const (1:ℝ)).mono'
    (hm.aestronglyMeasurable.congr (fixedBlock_visit h x a hd).symm) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (thinVisit_nonneg _)]
  exact thinVisit_le_one _

open PriceLimit

theorem unitBrownian_visit (y : ℝ) :
    (∫ X, thinVisit (levelK (y,X)) ∂unitBrownianLaw) ≤ 2*exp (-y^2/2) := by
  have hm : MeasurableSet {X : Path | |y| ≤ ‖X‖} :=
    measurableSet_le measurable_const measurable_id.norm
  have hu := unitBrownian_max (abs_nonneg y)
  rw [sq_abs, ← integral_indicator_one hm] at hu
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ (fun _ => thinVisit_nonneg _))
    ((integrable_const (1:ℝ)).indicator hm) ?_) hu
  filter_upwards with X
  refine (thinVisit_le_blockCap (y,X)).trans ?_
  simp [blockCap,indicator,abs_le,mem_Icc]

theorem fixedBlock_visit_upper (h : IsBrownianReal W P) (hd : 0 < d) (i : ℕ) (y : ℝ) :
    (∫ ω, thinVisit (levelBlock W (√d*y,ω) (i*d) d) ∂P) ≤
      2*((√((i:ℝ)+1))⁻¹ * exp (-(y^2/(2*((i:ℝ)+1))))) := by
  let f := Prod.map (fun z => √d*(y+√i*z)) (fun X : Path => √d • X)
  let g := fun p => thinVisit (levelK p)
  have hm : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := thinVisit_meas.comp levelK_meas
  have he := fixedBlock_visit h (√d*y) (i*d) hd
  have hi := (fixedBlock_visit_integrable h (√d*y) (i*d) hd).congr he
  have hi' := (integrable_map_measure hg.aestronglyMeasurable
    (fixedBlock_meas h _ _ _).aemeasurable).mpr hi
  rw [fixedBlock_law h hd] at hi'
  have hprod := (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hi'
  have hp := integral_prod _ hprod
  simp only [Function.comp_apply] at hp
  rw [integral_congr_ae he]
  simp only [Function.comp_apply]
  change (∫ ω, g (brownianBlock h (i*d) d (√d*y,ω)) ∂P) ≤ _
  rw [← integral_map (fixedBlock_meas h _ _ _).aemeasurable hg.aestronglyMeasurable,
    fixedBlock_law h hd,integral_map hm.aemeasurable hg.aestronglyMeasurable,hp]
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  refine (integral_mono hprod.integral_prod_left
    ((exp_sq_integrable hs y √i).const_mul 2) ?_).trans_eq ?_
  · intro z
    simp only [Function.comp_apply,g,f,Prod.map_apply,levelK_scale (sqrt_pos.mpr hd)]
    simpa only [show ∀ u : ℝ, -u^2/2 = -(1/2 * u^2) by intro; ring]
      using unitBrownian_visit (y+√i*z)
  · rw [integral_const_mul, exp_sq_integral hs,Real.sq_sqrt (Nat.cast_nonneg i),
      show (1:ℝ)+2*(1/2)*i = i+1 by ring,show (1/2:ℝ)*y^2/(i+1) = y^2/(2*(i+1)) by field_simp]

theorem fixedVisit_sum (h : IsBrownianReal W P) (hd : 0 < d) (m : ℕ) (y : ℝ) :
    (∫ ω, ∑ i ∈ Finset.range m, thinVisit (levelBlock W (√d*y,ω) (i*d) d) ∂P) ≤
      4*√m*exp (-(y^2/(2*m))) := by
  rw [integral_finsetSum _ (fun i _ => fixedBlock_visit_integrable h _ _ hd)]
  refine (Finset.sum_le_sum fun i _ => fixedBlock_visit_upper h hd i y).trans ?_
  rw [← Finset.mul_sum]
  linarith [visit_sum (R := m) y]

end OracleCount.PseudoRegular
