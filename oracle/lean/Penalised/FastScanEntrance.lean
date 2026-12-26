module
public import Penalised.FastScanShift
public import Penalised.FastScanUnit
import Mathlib.Tactic

/-! The marginal distribution at an interior time of the pinned triple.
The factorisation is in terms of the very same killed and first-passage
kernels as the mesh calculation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanEntrance
open Filter MeasureTheory ProbabilityTheory Set Real ScanBessel ScanRadial
open ScanSplit ScanShift ScanPassage ScanPin ScanUnit OracleCount.Penalised.Local

variable {j D b : ℝ}

theorem gaussian_product (hj : 0 < j) (hd : 0 < D) (x b : ℝ) :
    phi (varianceAt j D) (x-j/(j+D)*b) * phi (j+D) b =
      phi j x * phi D (x-b) := by
  have he : -(x-j/(j+D)*b)^2/(2*varianceAt j D) + -b^2/(2*(j+D)) =
      -x^2/(2*j) + -(x-b)^2/(2*D) := by
    unfold varianceAt
    field_simp
    ring
  unfold phi
  rw [mul_mul_mul_comm,mul_mul_mul_comm (√(2*π)*√j)⁻¹,← exp_add,← exp_add,he,
    varianceAt,Real.sqrt_div (by positivity),Real.sqrt_mul hj.le]
  field_simp

theorem transition_factor (hj : 0 < j) (hd : 0 < D) (hb : 0 < b) (x : ℝ) :
    weight (varianceAt j D) (j/(j+D)*b) x =
      first j x * killed D x b / first (j+D) b := by
  have he : phi D (b-x) = phi D (x-b) := by unfold phi;rw [sub_sq_comm]
  have he' : phi (j+D) (-b) = phi (j+D) b := by unfold phi;rw [neg_sq]
  have h₁ := gaussian_product hj hd x b
  have h₂ := gaussian_product hj hd x (-b)
  rw [he',mul_neg,sub_neg_eq_add,sub_neg_eq_add] at h₂
  have hp := phi_pos (add_pos hj hd) b
  unfold weight killed first
  rw [he,add_comm b x]
  field_simp at h₁ h₂ ⊢
  linear_combination x * (h₁ - h₂)

theorem first_positive (hj : 0 < j) (hb : 0 < b) : 0 < first j b :=
  mul_pos (div_pos hb hj) (phi_pos hj _)

theorem entrance_mass (hj : 0 < j) (hd : 0 < D) (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), first j x * killed D x b) = first (j+D) b := by
  have h := weight_mass (t := varianceAt j D) (a := j/(j+D)*b)
    (by unfold varianceAt; positivity) (by positivity)
  simp_rw [transition_factor hj hd hb,integral_div] at h
  exact (div_eq_one_iff_eq (first_positive (add_pos hj hd) hb).ne').mp h

theorem coord_law (hj : 0 < j) (hd : 0 < D) (v : ℝ) :
    MeasurePreserving (coord (j+D) v j) wiener
      (gaussian (varianceAt j D) (j/(j+D)*v)) := by
  have h := gaussianReal_add_const (height_law hj hd) (j/(j+D)*v)
  rw [zero_add] at h
  refine ⟨by unfold coord ScanBessel.incr; fun_prop,Eq.trans (Measure.map_congr ?_) h.map_eq⟩
  filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hw
  change W 0 = 0 at hw
  simp only [coord,ScanBessel.incr,height,hw,sub_zero]
  ring

theorem radius_smul {c : ℝ} (hc : 0 ≤ c) (v : Triple) :
    radius (c • v) = c*radius v := by
  have he : ScanRadial.sq (c • v) = c^2 * ScanRadial.sq v := by
    simp [ScanRadial.sq,mul_pow,mul_add]
  unfold radius
  rw [he,Real.sqrt_mul (by positivity),sqrt_sq hc]

theorem observation (hj : 0 < j) (hd : 0 < D) {v : Triple} (hv : 0 < radius v) :
    HasLaw (fun X => ray X (ScanPin.slope (j+D) v X) j)
      (transition (varianceAt j D) (j/(j+D)*radius v)) law := by
  let r := j/(j+D)
  have hr : 0 < r := by unfold r; positivity
  have he : radius (r • v) = r*radius v := radius_smul hr.le v
  let F := fun X : Paths => (coord (j+D) v.1 j X.1,
    coord (j+D) v.2.1 j X.2.1,coord (j+D) v.2.2 j X.2.2)
  have h : MeasurePreserving F law (triple (varianceAt j D) (r • v)) :=
    (coord_law hj hd v.1).prod ((coord_law hj hd v.2.1).prod (coord_law hj hd v.2.2))
  have h' := radius_law (v := r • v) (t := varianceAt j D)
    (by unfold varianceAt;positivity) (he.symm ▸ mul_pos hr hv)
  rw [he] at h'
  exact h'.comp (show HasLaw F (triple (varianceAt j D) (r • v)) law from
    ⟨h.measurable.aemeasurable,h.map_eq⟩)

theorem observation_integral (hj : 0 < j) (hd : 0 < D) {v : Triple} (hv : 0 < radius v)
    {f : ℝ → ℝ} (hm : Measurable f) :
    (∫ X, f (ray X (ScanPin.slope (j+D) v X) j) ∂law) =
    ∫ x in Ioi (0:ℝ), (first j x * killed D x (radius v) / first (j+D) (radius v)) * f x := by
  have h := (observation hj hd hv).integral_comp hm.aestronglyMeasurable
  rw [integrate (by unfold varianceAt;positivity) (by positivity)] at h
  simp_rw [transition_factor hj hd hv] at h
  exact h

end OracleCount.Penalised.Extreme.Fast.ScanEntrance
