module
public import Penalised.FastSurvivalScale
import Mathlib.Tactic

/-! A two-sided tail bound for linear forms of the independent pressure-grid normals. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityGaussian
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGaussian RefreshNormal
open scoped Classical

variable {m : ℕ} (a : Vec m) {M v : ℝ}

def form (z : Vec m) := ∑ i, a i * z i

theorem mgf_form (t : ℝ) : mgf (form a) (joint (Fin m)) t =
    exp (t^2/2 * ∑ i, a i ^ 2) := by
  let f := fun i (x : ℝ) => exp ((t*a i)*x)
  have hf (i) : (∫ x, f i x ∂normal) = exp (t^2/2 * a i ^ 2) := by
    change mgf (fun x => x) normal (t*a i) = _
    rw [normal,mgf_fun_id_gaussianReal]
    simp
    ring_nf
  have e (z : Vec m) : exp (t*form a z) = ∏ i, f i (z i) := by
    simp only [form,Finset.mul_sum,exp_sum,f,mul_assoc]
  unfold mgf
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod f]
  simp_rw [hf,← exp_sum,Finset.mul_sum]

theorem one_tail (hm : 0 ≤ M) (hv : 0 < v) (ha : ∑ i, a i ^ 2 ≤ v) :
    (joint (Fin m)).real {z | M*√v < form a z} ≤ exp (-(M^2)/2) := by
  let t := M / √v
  have hi : Integrable (fun z => exp (t * form a z)) (joint (Fin m)) :=
    mgf_pos_iff.mp (by rw [mgf_form]; positivity)
  refine (measureReal_mono (μ := joint (Fin m)) ?_).trans
    ((measure_ge_le_exp_mul_mgf (M*√v) (div_nonneg hm (sqrt_nonneg _)) hi).trans ?_)
  · intro z hz
    exact le_of_lt (show M*√v < form a z from hz)
  rw [mgf_form,← exp_add]
  refine exp_le_exp.mpr ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ (M/√v)^2/2))).trans_eq ?_)
  rw [div_pow,sq_sqrt hv.le]
  field_simp
  ring

theorem tail (hm : 0 ≤ M) (hv : 0 < v) (ha : ∑ i, a i ^ 2 ≤ v) :
    (joint (Fin m)).real {z | M*√v < |form a z|} ≤ 2*exp (-(M^2)/2) := by
  have hn : ∑ i, (-a i)^2 ≤ v := by simpa using ha
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (one_tail a hm hv ha) (one_tail (fun i => -a i) hm hv hn)))
  intro z hz
  change M*√v < |form a z| at hz
  rw [abs_eq_max_neg,lt_max_iff] at hz
  exact hz.imp_right fun h => by simpa [form] using h

end OracleCount.Penalised.Extreme.Fast.RigidityGaussian
