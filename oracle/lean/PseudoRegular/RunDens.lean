module

public import PseudoRegular.RunFine
public import PseudoRegular.RunCeiling
public import PseudoRegular.Constants
public import GridGeneral.BestBudget
import Mathlib.Tactic

/-! # The density of the priced limit

`runD f g t x` = (f |g|)^(2/3) U(t/f). Every mesh is above its integral (`mesh_geU`), and fine
and long meshes come close to it (`mesh_limitU`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {T k : ℕ} {f g : ℝ → ℝ} {t x : ℝ}

/-- The limit cost per unit length at x. -/
def runD (f g : ℝ → ℝ) (t x : ℝ) : ℝ := (f x * |g x|)^(2/3:ℝ) * priceU (t / f x)

theorem runD_nonneg (hD : Dens f g) (ht : 0 ≤ t) (x : ℝ) : 0 ≤ runD f g t x :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _)
    (priceU_nonneg (div_nonneg ht (hD.nonneg x)))

theorem runD_le (hD : Dens f g) (ht : 0 ≤ t) (x : ℝ) :
    runD f g t x ≤ g x ^ 2 / 12 + f x + t := by
  have h1 := runRisk_ge ht (abs_nonneg (g x)) (hD.nonneg x) one_pos one_pos
  have h2 := runRisk_one t |g x| (f x) 1 one_pos
  rw [Nat.cast_one, mul_one, mul_one] at h1
  rw [Nat.cast_one, mul_one, one_pow, mul_one, sq_abs] at h2
  exact h1.trans h2

theorem runD_aemeas (hD : Dens f g) (ht : 0 ≤ t) : AEMeasurable (runD f g t) unitVol := by
  have h := GridGeneral.dens_aemeas hD
  exact ((h.snd.mul h.fst).pow_const _).mul
    (priceU_measurable (h.snd.const_div t) fun x => div_nonneg ht (hD.nonneg x))

theorem run_major (hD : Dens f g) (t : ℝ) :
    Integrable (fun x => g x ^ 2 / 12 + f x + t) unitVol :=
  (((GridGeneral.dens_sq_int hD).div_const _).add
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)).add
    (integrable_const t)

theorem runD_integrable (hD : Dens f g) (ht : 0 ≤ t) : Integrable (runD f g t) unitVol :=
  (run_major hD t).mono' (runD_aemeas hD ht).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (runD_nonneg hD ht x)]; exact runD_le hD ht x)

theorem run_unit_integral (u : ℝ → ℝ) : ∫ x in (0:ℝ)..1, u x = ∫ x, u x ∂unitVol := by
  rw [intervalIntegral.integral_of_le zero_le_one]; rfl

theorem runRisk_measurable (t δ : ℝ) (m : ℕ) :
    Measurable fun p : ℝ × ℝ => runRisk t p.1 p.2 δ m := by
  let C := fun z : (ℝ × ℝ) × (ℕ → ℝ) => costU t z.1.1 z.1.2 δ z.2
  have hm (i j : ℕ) : Measurable (fun z => C z i j) := by
    unfold C costU runEdge
    apply Measurable.add_const
    split
    · rename_i hij
      let F := fun (p : ℕ × ℕ) (z : (ℝ × ℝ) × (ℕ → ℝ)) =>
        stretch (modelCost z.1.1 z.1.2 δ z.2) i p.1 p.2
      have hf (p) : Measurable (F p) := by
        unfold F stretch modelCost
        fun_prop
      suffices ∀ S : Finset (ℕ × ℕ), ∀ hs : S.Nonempty,
          Measurable (fun z => S.inf' hs (fun p => F p z)) from
        this _ (strides_nonempty hij)
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S _ ih =>
        intro hs
        by_cases hh : S.Nonempty
        · simp only [Finset.inf'_insert hh]
          exact (hf p).inf (ih hh)
        · have hS := Finset.not_nonempty_iff_eq_empty.mp hh
          subst S
          exact hf p
    · exact measurable_const
  exact ((opt_measurable (c := C) hm m).stronglyMeasurable.integral_prod_right' (ν := gaussLaw)).measurable

theorem riskU_aemeas (hD : Dens f g) (t δ : ℝ) (m : ℕ) :
    AEMeasurable (fun x => runRisk t |g x| (f x) δ m) unitVol := by
  have h2 := GridGeneral.dens_aemeas hD
  have h3 := (runRisk_measurable t δ m).comp_aemeasurable h2
  exact h3

theorem riskU_le (hD : Dens f g) (ht : 0 ≤ t) (hk : 0 < k) (T : ℕ) (x : ℝ) :
    ‖runRisk t |g x| (f x) (1/k) (T*k)‖ ≤ T * (g x ^ 2 / 12 + f x + t) := by
  have h := runRisk_le t (a := |g x|) (b := f x) (T := T) hk
  rw [sq_abs] at h
  rwa [Real.norm_of_nonneg (runRisk_nonneg ht _ (hD.nonneg x) (by positivity) _)]

/-- Every mesh is above the constant. -/
theorem mesh_geU (hD : Dens f g) (ht : 0 ≤ t) (hT : 0 < T) (hk : 0 < k) :
    ∫ x in (0:ℝ)..1, runD f g t x ≤
      (∫ x in (0:ℝ)..1, runRisk t |g x| (f x) (1/k) (T*k)) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hT', run_unit_integral, run_unit_integral, ← integral_mul_const]
  refine integral_mono ((runD_integrable hD ht).mul_const _)
    (((run_major hD t).const_mul (T:ℝ)).mono' (riskU_aemeas hD t _ _).aestronglyMeasurable
      (ae_of_all _ (riskU_le hD ht hk T))) fun x => ?_
  refine le_of_eq_of_le ?_ (runRisk_ge ht (abs_nonneg (g x)) (hD.nonneg x)
    (one_div_pos.mpr hk') (Nat.mul_pos hT hk))
  rw [runD]; push_cast; field_simp

/-- The limit of the mesh values as T = k grows. -/
theorem mesh_limitU (hD : Dens f g) (ht : 0 ≤ t) :
    Tendsto (fun q : ℕ => (∫ x in (0:ℝ)..1, runRisk t |g x| (f x) (1/q) (q*q)) / q) atTop
      (𝓝 (∫ x in (0:ℝ)..1, runD f g t x)) := by
  simp_rw [run_unit_integral, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => g x ^ 2 / 12 + f x + t) (Eventually.of_forall fun q =>
      ((riskU_aemeas hD t _ _).div_const _).aestronglyMeasurable) ?_ (run_major hD t) ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine ae_of_all _ fun x => ?_
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [norm_div, Real.norm_of_nonneg hq'.le, div_le_iff₀ hq', mul_comm _ (q:ℝ)]
    exact riskU_le hD ht hq q x
  · refine ae_of_all _ fun x => ?_
    have he (q : ℕ) : ((q*q:ℕ):ℝ)*(1/q) = q := by
      by_cases hq : q = 0
      · simp [hq]
      push_cast
      field_simp
    have hh := runRisk_tendsto (δ := fun q : ℕ => 1/(q:ℝ)) (m := fun q => q*q)
      ht (abs_nonneg (g x)) (hD.nonneg x) (by filter_upwards [eventually_gt_atTop 0] with q hq; positivity)
      tendsto_one_div_atTop_nhds_zero_nat (by simp only [he]; exact tendsto_natCast_atTop_atTop)
    simp only [he] at hh
    exact hh

def runG (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) * priceU (t / f x)

def capG (f : ℝ → ℝ) (l : ℝ) : ℝ := ⨆ t : {t : ℝ // 0 ≤ t}, (runG f t - l * t)

theorem runG_ext (f : ℝ → ℝ) (t : ℝ) :
    ∫ x in (0:ℝ)..1, runD (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) t x = runG f t := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  simp only [runD, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

end OracleCount.PseudoRegular
