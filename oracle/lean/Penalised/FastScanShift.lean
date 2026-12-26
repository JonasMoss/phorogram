module
public import Penalised.FastScanPassage
public import Penalised.FastScanMGF
public import Penalised.FastScanRadial
import Mathlib.Tactic

/-! Radial law of a shifted isotropic Gaussian in dimension three. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanShift
open MeasureTheory ProbabilityTheory Set Real Filter ScanPassage ScanRadial
open scoped NNReal

variable {t u a : ℝ}

def gaussian (t a : ℝ) := gaussianReal a t.toNNReal
instance (t a : ℝ) : IsProbabilityMeasure (gaussian t a) := by unfold gaussian; infer_instance

def Q (t u : ℝ) := 1-2*t*u

theorem q_pos (ht : 0 < t) (hu : u < 1/(2*t)) : 0 < Q t u := by
  unfold Q
  linarith [(lt_div_iff₀ (by positivity : 0 < 2*t)).mp hu]

def Z (t u a : ℝ) := exp (u*a^2/Q t u)/√(Q t u)

theorem tilt_density (ht : 0 < t) (hu : 0 < Q t u) (a x : ℝ) :
    phi t (x-a) * exp (u*x^2) = Z t u a * phi (t/Q t u) (x-a/Q t u) := by
  have he : -(x-a)^2/(2*t)+u*x^2 =
      u*a^2/Q t u + -(x-a/Q t u)^2/(2*(t/Q t u)) := by
    field_simp
    unfold Q
    ring
  unfold phi Z
  rw [mul_assoc,← exp_add,he,exp_add,Real.sqrt_div ht.le]
  field_simp

theorem integral_shift (ht : 0 < t) (a : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂gaussian t a) = ∫ x, phi t (x-a)*f x := by
  rw [gaussian,integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr ht).ne']
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ ht.le,smul_eq_mul,phi,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π)]

theorem tilt (ht : 0 < t) (hu : 0 < Q t u) (a : ℝ) (f : ℝ → ℝ) :
    (∫ x, exp (u*x^2)*f x ∂gaussian t a) =
      Z t u a * ∫ x, f x ∂gaussian (t/Q t u) (a/Q t u) := by
  rw [integral_shift ht,integral_shift (div_pos ht hu),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [← mul_assoc,tilt_density ht hu,mul_assoc])

theorem normal_square (ht : 0 < t) (hu : 0 < Q t u) (a : ℝ) :
    (∫ x, exp (u*x^2) ∂gaussian t a) = Z t u a := by
  simpa using tilt ht hu a (fun _ => 1)

theorem normal_first (ht : 0 < t) (hu : 0 < Q t u) (a : ℝ) :
    (∫ x, phi t (x-a)*(exp (u*x^2)*x)) = Z t u a * (a/Q t u) := by
  rw [← integral_shift ht,tilt ht hu a (fun x => x)]
  exact congrArg _ integral_id_gaussianReal

def weight (t a x : ℝ) := (x/a) * killed t a x

theorem weight_nonneg (ht : 0 < t) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    0 ≤ weight t a x := by
  unfold weight killed phi
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity))) (by positivity)

theorem radial_square (ht : 0 < t) (hu : 0 < Q t u) (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), weight t a x * exp (u*x^2)) = Z t u a / Q t u := by
  let f := fun x => phi t (x-a)*(exp (u*x^2)*x)
  have he : (∫ x, f x) = Z t u a * (a/Q t u) := normal_first ht hu a
  have hi : Integrable f := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (by unfold Z; positivity : 0 < Z t u a * (a/Q t u)).ne he
  have hn : Integrable (fun x => f (-x)) :=
    hi.comp_neg
  have h : (∫ x in Ioi (0:ℝ), f x+f (-x)) = Z t u a * (a/Q t u) := by
    rw [integral_add hi.integrableOn hn.integrableOn,integral_comp_neg_Ioi]
    simpa [compl_Ioi] using (integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hi).trans he
  calc
    _ = (∫ x in Ioi (0:ℝ), f x + f (-x))/a := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e : phi t (-x-a) = phi t (x+a) := by
        rw [show -x-a = -(x+a) by ring]
        unfold phi
        rw [neg_sq]
      simp only [weight,killed,f,e,neg_sq]
      ring
    _ = _ := by rw [h];field_simp

def triple (t : ℝ) (v : Triple) :=
  (gaussian t v.1).prod ((gaussian t v.2.1).prod (gaussian t v.2.2))

instance (t : ℝ) (v : Triple) : IsProbabilityMeasure (triple t v) := by
  unfold triple
  infer_instance

theorem triple_square (ht : 0 < t) (hu : 0 < Q t u) (v : Triple) :
    mgf (fun x => radius x ^ 2) (triple t v) u = Z t u (radius v) / Q t u := by
  have e (x : Triple) : exp (u*radius x^2) =
      exp (u*x.1^2)*(exp (u*x.2.1^2)*exp (u*x.2.2^2)) := by
    unfold radius ScanRadial.sq
    rw [sq_sqrt (by positivity),← exp_add,← exp_add]
    congr 1
    ring
  unfold mgf triple
  simp_rw [e]
  rw [integral_prod_mul (fun x => exp (u*x^2))
    (fun x : ℝ × ℝ => exp (u*x.1^2)*exp (u*x.2^2)),
    integral_prod_mul (fun x => exp (u*x^2)) (fun x => exp (u*x^2))]
  simp_rw [normal_square ht hu]
  unfold Z radius ScanRadial.sq
  rw [sq_sqrt (by positivity),mul_add,mul_add,add_div,add_div,exp_add,exp_add]
  field_simp
  rw [sq_sqrt hu.le]


def transition (t a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (weight t a x)

theorem support (t a : ℝ) : ∀ᵐ x ∂transition t a, 0 < x :=
  (ae_restrict_mem measurableSet_Ioi).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem weight_mass (ht : 0 < t) (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), weight t a x) = 1 := by
  simpa [Z,Q] using radial_square ht (u := 0) (by simp [Q]) ha

theorem transition_prob (ht : 0 < t) (ha : 0 < a) :
    IsProbabilityMeasure (transition t a) := by
  have hi : IntegrableOn (weight t a) (Ioi 0) := by
    by_contra hn
    have he := weight_mass ht ha
    rw [integral_undef hn] at he
    exact zero_ne_one he
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] weight t a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => weight_nonneg ht ha hx
  constructor
  rw [transition,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, weight_mass ht ha,ENNReal.ofReal_one]

theorem integrate (ht : 0 < t) (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ x, f x ∂transition t a) = ∫ x in Ioi (0:ℝ), weight t a x * f x := by
  rw [transition,integral_withDensity_eq_integral_toReal_smul
    (by unfold weight killed phi; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (weight_nonneg ht ha hx),smul_eq_mul]

/-- Radius of three independent normals with common variance t and
nonzero mean vector v. The law depends on v only through its length. -/
theorem radius_law (ht : 0 < t) {v : Triple} (hv : 0 < radius v) :
    HasLaw radius (transition t (radius v)) (triple t v) := by
  have hm : Measurable radius := by unfold radius ScanRadial.sq; fun_prop
  have := transition_prob ht hv
  refine ⟨hm.aemeasurable,?_⟩
  have h := ScanMGF.squares (μ := triple t v) (ν := transition t (radius v)) hm
    measurable_id (by positivity : 0 < 1/(2*t))
    (fun u hu => by
      have hp := q_pos ht hu
      rw [triple_square ht hp]
      unfold Z
      positivity)
    (fun u hu => by
      have hp := q_pos ht hu
      rw [triple_square ht hp,mgf, integrate ht hv]
      exact (radial_square ht hp hv).symm)
    (Eventually.of_forall fun _ => sqrt_nonneg _)
    ((support t (radius v)).mono fun _ hx => hx.le)
  rwa [Measure.map_id] at h

end OracleCount.Penalised.Extreme.Fast.ScanShift
