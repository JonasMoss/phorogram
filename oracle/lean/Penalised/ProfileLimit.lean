module
public import Penalised.H1Profile
import Mathlib.Tactic

/-! Averaging the finite-horizon Brownian costs against an H¹ density.
The dominator works simultaneously at every integer horizon. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

namespace Local

theorem mean_div_bound (θ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (J : ℕ) :
    ‖mean θ p q J / J‖ ≤ slopeCap θ p := by
  have hv := V_nonneg
  have h₁ := (mean_bounds θ hp hq 1).2
  norm_num at h₁
  rw [Real.norm_eq_abs]
  by_cases hj : J = 0
  · simpa [hj] using slopeCap_nonneg θ hp
  have hu : mean θ p q J ≤ J * mean θ p q 1 := by
    induction J with
    | zero => contradiction
    | succ n ih =>
      by_cases hn : n = 0
      · simp [hn]
      push_cast
      linarith [mean_subadditive θ hp hq n 1,ih hn]
  have h₂ : mean θ p q J / J ≤ mean θ p q 1 :=
    (div_le_iff₀ (by positivity : 0 < (J:ℝ))).mpr (by linarith)
  unfold slopeCap
  exact abs_le.mpr (by constructor <;> nlinarith [mean_lower θ hp hq J])

theorem mean_meas (J : ℕ) (p q : ℝ) :
    Measurable (fun θ => mean θ p q J / J) :=
  ((mean_joint_measurable J).comp (show Measurable (fun θ : ℝ => (θ,p,q)) by fun_prop)).div_const _

end Local

def finiteProfile (f : ℝ → ℝ) (c p q : ℝ) (J : ℕ) :=
  ∫ x in Ioc (0:ℝ) 1, f x * (Local.mean (localSlope f c x) p q J / J)

theorem finiteProfile_int {f : ℝ → ℝ} (hf : H1Density f) (c : ℝ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (J : ℕ) :
    IntegrableOn (fun x => f x * (Local.mean (localSlope f c x) p q J / J)) (Ioc 0 1) := by
  apply weighted_int hf c (Local.mean_meas J p q) (K := p+3600*Local.V)
  intro θ
  simpa only [Local.slopeCap,add_assoc] using Local.mean_div_bound θ hp hq J

theorem finiteProfile_limit {f : ℝ → ℝ} (hf : H1Density f) (c : ℝ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    Tendsto (finiteProfile f c p q) atTop (𝓝 (profile f c p q)) := by
  let B := fun x => f x * Local.slopeCap (localSlope f c x) p
  have hB : IntegrableOn B (Ioc 0 1) := by
    apply weighted_int hf c (F := fun a => Local.slopeCap a p)
      (by unfold Local.slopeCap; fun_prop) (K := p+3600*Local.V)
    intro a
    rw [Real.norm_of_nonneg (Local.slopeCap_nonneg a hp)]
    simp only [Local.slopeCap,add_assoc,le_refl]
  unfold finiteProfile profile
  apply tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun J => (finiteProfile_int hf c hp hq J).aestronglyMeasurable) _ hB
  · exact Eventually.of_forall fun x => (Local.mean_limit (localSlope f c x) hp hq).const_mul (f x)
  filter_upwards with J
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h := hf.nonneg x (Ioc_subset_Icc_self hx)
  rw [norm_mul,Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (Local.mean_div_bound _ hp hq J) h

end OracleCount.Penalised
