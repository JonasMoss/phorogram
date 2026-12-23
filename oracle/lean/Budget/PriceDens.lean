module

public import Budget.PriceAverage
public import GridGeneral.BestBudget
import Mathlib.Tactic

/-! # The density of the priced limit

`priceD f g t x` = (f |g|)^(2/3) P(t/f). Every mesh is above its integral (`mesh_geP`), and fine
and long meshes come close to it (`mesh_limitP`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {T k : ℕ} {f g : ℝ → ℝ} {t x : ℝ}

/-- The limit cost per unit length at x. -/
def priceD (f g : ℝ → ℝ) (t x : ℝ) : ℝ := (f x * |g x|)^(2/3:ℝ) * priceP (t / f x)

theorem priceD_nonneg (hD : Dens f g) (ht : 0 ≤ t) (x : ℝ) : 0 ≤ priceD f g t x :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _)
    (priceP_nonneg (div_nonneg ht (hD.nonneg x)))

theorem priceD_le (hD : Dens f g) (ht : 0 ≤ t) (x : ℝ) :
    priceD f g t x ≤ g x ^ 2 / 12 + f x + t := by
  have h1 := priceRisk_ge ht (abs_nonneg (g x)) (hD.nonneg x) one_pos one_pos
  have h2 := priceRisk_one t |g x| (f x) 1 one_pos
  rw [Nat.cast_one, mul_one, mul_one] at h1
  rw [Nat.cast_one, mul_one, one_pow, mul_one, sq_abs] at h2
  exact h1.trans h2

theorem priceD_aemeas (hD : Dens f g) (ht : 0 ≤ t) : AEMeasurable (priceD f g t) unitVol := by
  have h := GridGeneral.dens_aemeas hD
  exact ((h.snd.mul h.fst).pow_const _).mul
    (priceP_measurable (h.snd.const_div t) fun x => div_nonneg ht (hD.nonneg x))

theorem dens_major (hD : Dens f g) (t : ℝ) :
    Integrable (fun x => g x ^ 2 / 12 + f x + t) unitVol :=
  (((GridGeneral.dens_sq_int hD).div_const _).add
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)).add
    (integrable_const t)

theorem priceD_integrable (hD : Dens f g) (ht : 0 ≤ t) : Integrable (priceD f g t) unitVol :=
  (dens_major hD t).mono' (priceD_aemeas hD ht).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (priceD_nonneg hD ht x)]; exact priceD_le hD ht x)

theorem unit_integral (u : ℝ → ℝ) : ∫ x in (0:ℝ)..1, u x = ∫ x, u x ∂unitVol := by
  rw [intervalIntegral.integral_of_le zero_le_one]; rfl

theorem priceRisk_measurable (t δ : ℝ) (m : ℕ) :
    Measurable fun p : ℝ × ℝ => priceRisk t p.1 p.2 δ m := (priceRisk_continuous t δ m).measurable

theorem riskP_aemeas (hD : Dens f g) (t δ : ℝ) (m : ℕ) :
    AEMeasurable (fun x => priceRisk t |g x| (f x) δ m) unitVol := by
  have h2 := GridGeneral.dens_aemeas hD
  have h3 := (priceRisk_measurable t δ m).comp_aemeasurable h2
  exact h3

theorem riskP_le (hD : Dens f g) (ht : 0 ≤ t) (hk : 0 < k) (T : ℕ) (x : ℝ) :
    ‖priceRisk t |g x| (f x) (1/k) (T*k)‖ ≤ T * (g x ^ 2 / 12 + f x + t) := by
  have h := priceRisk_le t (a := |g x|) (b := f x) (T := T) hk
  rw [sq_abs] at h
  rwa [Real.norm_of_nonneg (priceRisk_nonneg ht _ (hD.nonneg x) (by positivity) _)]

/-- Every mesh is above the constant. -/
theorem mesh_geP (hD : Dens f g) (ht : 0 ≤ t) (hT : 0 < T) (hk : 0 < k) :
    ∫ x in (0:ℝ)..1, priceD f g t x ≤
      (∫ x in (0:ℝ)..1, priceRisk t |g x| (f x) (1/k) (T*k)) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hT', unit_integral, unit_integral, ← integral_mul_const]
  refine integral_mono ((priceD_integrable hD ht).mul_const _)
    (((dens_major hD t).const_mul (T:ℝ)).mono' (riskP_aemeas hD t _ _).aestronglyMeasurable
      (ae_of_all _ (riskP_le hD ht hk T))) fun x => ?_
  refine le_of_eq_of_le ?_ (priceRisk_ge ht (abs_nonneg (g x)) (hD.nonneg x)
    (one_div_pos.mpr hk') (Nat.mul_pos hT hk))
  rw [priceD]; push_cast; field_simp

/-- The limit of the mesh values as T = k grows. -/
theorem mesh_limitP (hD : Dens f g) (ht : 0 ≤ t) :
    Tendsto (fun q : ℕ => (∫ x in (0:ℝ)..1, priceRisk t |g x| (f x) (1/q) (q*q)) / q) atTop
      (𝓝 (∫ x in (0:ℝ)..1, priceD f g t x)) := by
  simp_rw [unit_integral, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => g x ^ 2 / 12 + f x + t) (Eventually.of_forall fun q =>
      ((riskP_aemeas hD t _ _).div_const _).aestronglyMeasurable) ?_ (dens_major hD t) ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine ae_of_all _ fun x => ?_
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [norm_div, Real.norm_of_nonneg hq'.le, div_le_iff₀ hq', mul_comm _ (q:ℝ)]
    exact riskP_le hD ht hq q x
  · filter_upwards [GridGeneral.level_one hD 0] with x hx
    exact priceRisk_tendsto ht (abs_nonneg _) (hD.nonneg x) fun h => by rw [hx h, abs_zero]

/-- The scaled sum of the block values converges. -/
theorem blockSumP_tendsto (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), ∫ X, blockP t f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) atTop
        (𝓝 ((∫ x in (0:ℝ)..1, priceRisk t |g x| (f x) (1/k) (T*k)) / T)) := by
  have h := (blocks_ratio T).mul (averageP_limit ht hD hT hk)
  rw [one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

end OracleCount.Budget
