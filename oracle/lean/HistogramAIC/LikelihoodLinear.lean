module
public import HistogramAIC.LikelihoodPilot
public import Count.UniformTime
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! The iid linear experiment for the pilot comparison in
oracle/notes/likelihood-count.md, "A finite-sample comparison in Lean". -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot

abbrev iid (n : ℕ) := Measure.pi (fun _ : Fin n => linearLaw)

theorem support : ∀ᵐ x ∂linearLaw, x ∈ Ioc (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem integrate_linear (g : ℝ → ℝ) :
    (∫ x, g x ∂linearLaw) = ∫ x in Ioc (0:ℝ) 1, density x * g x := by
  unfold linearLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold density; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  rw [ENNReal.toReal_ofReal (show 0 ≤ density x by unfold density; linarith [hx.1]), smul_eq_mul]

def centered (x : ℝ) := x - 7/12

theorem centered_mean : (∫ x, centered x ∂linearLaw) = 0 := by
  rw [integrate_linear, ← intervalIntegral.integral_of_le zero_le_one]
  let F := fun x : ℝ => centered x ^ 3 / 3 + 13/24 * centered x ^ 2
  have hd (x : ℝ) : HasDerivAt F (density x * centered x) x := by
    have h := (hasDerivAt_id' x).sub_const (7/12)
    convert ((h.pow 3).div_const 3).add ((h.pow 2).const_mul (13/24)) using 1
    · rfl
    unfold density centered
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by unfold density centered; fun_prop) _ _)]
  norm_num [F, centered]

theorem centered_second : (∫ x, centered x ^ 2 ∂linearLaw) = 11/144 := by
  rw [integrate_linear, ← intervalIntegral.integral_of_le zero_le_one]
  let F := fun x : ℝ => centered x ^ 4 / 4 + 13/36 * centered x ^ 3
  have hd (x : ℝ) : HasDerivAt F (density x * centered x ^ 2) x := by
    have h := (hasDerivAt_id' x).sub_const (7/12)
    convert ((h.pow 4).div_const 4).add ((h.pow 3).const_mul (13/36)) using 1
    · rfl
    unfold density centered
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by unfold density centered; fun_prop) _ _)]
  norm_num [F, centered]

variable {n : ℕ}

def sampleMean (X : Fin n → ℝ) := (∑ i, X i) / n

theorem mean_square (hn : 0 < n) :
    Integrable (fun X => (sampleMean X - 7/12)^2) (iid n) ∧
    (∫ X, (sampleMean X - 7/12)^2 ∂iid n) = 11 / (144*(n:ℝ)) := by
  have hY : MemLp centered 2 linearLaw := by
    refine MemLp.of_bound (by unfold centered; fun_prop) 1 ?_
    filter_upwards [support] with x hx
    rw [Real.norm_eq_abs, abs_le]
    unfold centered
    constructor <;> linarith [hx.1, hx.2]
  have hp (i : Fin n) : MemLp (fun X : Fin n → ℝ => centered (X i)) 2 (iid n) :=
    hY.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => linearLaw) i)
  let S := ∑ i, fun X : Fin n → ℝ => centered (X i)
  have hs : MemLp S 2 (iid n) := memLp_finsetSum' _ fun i _ => hp i
  have hm : (∫ X, S X ∂iid n) = 0 := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hp i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := measurePreserving_eval (fun _ : Fin n => linearLaw) i
    rw [← centered_mean]
    conv_rhs => rw [← hi.map_eq]
    rw [integral_map hi.measurable.aemeasurable (by rw [hi.map_eq]; exact hY.aestronglyMeasurable)]
  have hv := variance_sum_pi (μ := fun _ : Fin n => linearLaw)
    (X := fun _ => centered) fun _ => hY
  change variance S (iid n) = ∑ _i : Fin n, variance centered linearLaw at hv
  rw [variance_of_integral_eq_zero hs.aemeasurable hm,
    variance_of_integral_eq_zero hY.aemeasurable centered_mean, centered_second,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have he (X : Fin n → ℝ) : sampleMean X - 7/12 = S X / n := by
    simp only [sampleMean, S, Finset.sum_apply, centered, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [he, div_pow]
  refine ⟨hs.integrable_sq.div_const _, ?_⟩
  rw [integral_div, hv]
  field_simp

theorem iid_slope_mse (hn : 0 < n) :
    (∫ X, (slope (sampleMean X) - 1)^2 ∂iid n) ≤ 11/(n:ℝ) := by
  obtain ⟨hi, hv⟩ := mean_square hn
  refine slope_mse ?_ hi hv
  apply (hi.const_mul 144).mono' (by unfold slope sampleMean; fun_prop)
  filter_upwards with X
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact slope_sq _

end OracleCount.HistogramAIC.LikelihoodPilot
