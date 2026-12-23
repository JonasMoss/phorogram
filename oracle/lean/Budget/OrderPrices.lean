module

public import Budget.LimitFacts
import Mathlib.Tactic

/-! # Prices that depend on the place

Each bin gets the price τ(x) of its left end x. Here τ takes two values (`placePrice`). A block gets
the infimum of τ over an interval that contains it (`lowPrice`). Near almost every x the function τ
is constant, so the block means have the same limit as for one price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {T k : ℕ} {f g τ : ℝ → ℝ} {t t' u v x : ℝ}

/-- A price for each place, between 0 and M and constant near almost every place. -/
structure PriceFn (τ : ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ τ x
  le : ∀ x, τ x ≤ M
  loc : ∀ᵐ x ∂unitVol, ∀ᶠ y in 𝓝 x, τ y = τ x
  int : ∀ F : ℝ → ℝ → ℝ, (∀ s, 0 ≤ s → Integrable (F s) unitVol) →
    Integrable (fun x => F (τ x) x) unitVol

/-- The price t' on [u,v) and t elsewhere. -/
def placePrice (u v t' t x : ℝ) : ℝ := (Ico u v).indicator (fun _ => t' - t) x + t

theorem placePrice_in (h : x ∈ Ico u v) : placePrice u v t' t x = t' := by
  rw [placePrice, indicator_of_mem h, sub_add_cancel]

theorem placePrice_out (h : x ∉ Ico u v) : placePrice u v t' t x = t := by
  rw [placePrice, indicator_of_notMem h, zero_add]

theorem placePrice_fn (ht' : 0 ≤ t') (ht : 0 ≤ t) (u v : ℝ) :
    PriceFn (placePrice u v t' t) (max t' t) := by
  have key (F : ℝ → ℝ → ℝ) : (fun x => F (placePrice u v t' t x) x) =
      fun x => (Ico u v).indicator (F t') x + (Ico u v)ᶜ.indicator (F t) x := by
    funext x
    by_cases h : x ∈ Ico u v
    · rw [placePrice_in h, indicator_of_mem h, indicator_of_notMem (notMem_compl_iff.mpr h),
        add_zero]
    · rw [placePrice_out h, indicator_of_notMem h, indicator_of_mem (mem_compl h), zero_add]
  refine ⟨fun x => ?_, fun x => ?_, ?_, fun F hF => ?_⟩
  · by_cases h : x ∈ Ico u v
    · rwa [placePrice_in h]
    · rwa [placePrice_out h]
  · by_cases h : x ∈ Ico u v
    · rw [placePrice_in h]; exact le_max_left _ _
    · rw [placePrice_out h]; exact le_max_right _ _
  · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume u),
      ae_restrict_of_ae (Measure.ae_ne volume v)] with x h1 h2
    by_cases h : x ∈ Ico u v
    · filter_upwards [Ioo_mem_nhds (h.1.lt_of_ne h1.symm) h.2] with y hy
      rw [placePrice_in h, placePrice_in (Ioo_subset_Ico_self hy)]
    · rw [placePrice_out h]
      rcases lt_or_ge x u with h3 | h3
      · filter_upwards [Iio_mem_nhds h3] with y hy
        exact placePrice_out fun h4 => (not_le.mpr hy) h4.1
      · have h4 : v < x := (not_lt.mp fun h5 => h ⟨h3, h5⟩).lt_of_ne h2.symm
        filter_upwards [Ioi_mem_nhds h4] with y hy
        exact placePrice_out fun h5 => (not_lt.mpr (le_of_lt hy)) h5.2
  · rw [key F]
    exact ((hF t' ht').indicator measurableSet_Ico).add
      ((hF t ht).indicator measurableSet_Ico.compl)

/-! ### The infimum over an interval -/

/-- The infimum of the price over [a,b]. -/
def lowPrice (τ : ℝ → ℝ) (a b : ℝ) : ℝ := sInf (τ '' Icc a b)

section
variable {M a b a' b' : ℝ}

theorem PriceFn.bdd (h : PriceFn τ M) (s : Set ℝ) : BddBelow (τ '' s) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact h.nonneg x⟩

theorem lowPrice_nonneg (h : PriceFn τ M) (a b : ℝ) : 0 ≤ lowPrice τ a b :=
  Real.sInf_nonneg (by rintro _ ⟨x, -, rfl⟩; exact h.nonneg x)

theorem lowPrice_le (h : PriceFn τ M) (hx : x ∈ Icc a b) : lowPrice τ a b ≤ τ x :=
  csInf_le (h.bdd _) ⟨x, hx, rfl⟩

theorem lowPrice_max (h : PriceFn τ M) (a b : ℝ) : lowPrice τ a b ≤ M := by
  rcases (Icc a b).eq_empty_or_nonempty with h1 | ⟨x, hx⟩
  · rw [lowPrice, h1, image_empty, Real.sInf_empty]; exact (h.nonneg 0).trans (h.le 0)
  · exact (lowPrice_le h hx).trans (h.le x)

theorem lowPrice_anti (h : PriceFn τ M) (hab : a' ≤ b') (h1 : a ≤ a') (h2 : b' ≤ b) :
    lowPrice τ a b ≤ lowPrice τ a' b' :=
  csInf_le_csInf (h.bdd _) ((nonempty_Icc.mpr hab).image _) (image_mono (Icc_subset_Icc h1 h2))

theorem lowPrice_const {c : ℝ} (hab : a ≤ b) (h : ∀ y ∈ Icc a b, τ y = c) :
    lowPrice τ a b = c := by
  rw [lowPrice, image_congr h, (nonempty_Icc.mpr hab).image_const, csInf_singleton]

end

/-- The infimum over a small neighborhood of the block of x is τ(x) in the end. -/
theorem lowPrice_limit {M : ℝ} (h : PriceFn τ M) (hT : 0 < T) {κ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ κ n)
    (hκ : Tendsto κ atTop (𝓝 0)) : ∀ᵐ x ∂unitVol, ∀ᶠ n : ℕ in atTop,
      lowPrice τ ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n - κ n)
        (((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n + κ n) = τ x := by
  filter_upwards [h.loc, GridGeneral.unit_mem] with x h1 hx
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  have h3 := (inv_blocks_tendsto hT).add hκ
  rw [add_zero] at h3
  filter_upwards [h3.eventually_lt_const hρ, eventually_gt_atTop 0] with n h4 hn
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have h5 := floor_left hx.1 hN
  have h6 : x ≤ ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n := by
    rw [le_div_iff₀ hN', mul_comm]; exact (Nat.lt_floor_add_one _).le
  have h7 := h0 n
  refine lowPrice_const (by linarith) fun y hy => h2 ?_
  rw [add_div] at h6 hy
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-! ### Means -/

/-- **Prices that vary with the block.** The average block risk converges. -/
theorem averageV_limit {M : ℝ} (hP : PriceFn τ M) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    {θ : ℕ → ℕ → ℝ} (h0 : ∀ n J, 0 ≤ θ n J) (hM : ∀ n J, θ n J ≤ M)
    (hθ : ∀ᵐ x ∂unitVol, ∀ᶠ n : ℕ in atTop, θ n ⌊(blocks T n:ℝ) * x⌋₊ = τ x) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n),
      ∫ X, blockP (θ n J) f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n) / blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, priceRisk (τ x) |g x| (f x) (1/k) (T*k))) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let V (n J : ℕ) : ℝ := ∫ X, blockP (θ n J) f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x + M) ∂unitVol =
      (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 + M := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (f := fun x => (T:ℝ)^3 * g x ^ 2 + f x) ((hg.const_mul _).add hf)
      (integrable_const M), unit_const,
      integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg (· + M) (congrArg _ h1)
  have h := pratt (μ := unitVol) (φ := fun n x => V (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊ + M)
    (φ' := fun x => priceRisk (τ x) |g x| (f x) (1/k) (T*k))
    (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x + M)
    (fun n => (step_measurable _ _).aestronglyMeasurable)
    (fun n => (step_integrable _ _).add (integrable_const M))
    (((hg.const_mul _).add hf).add (integrable_const M))
    (fun n => ae_of_all _ fun x => integral_nonneg fun X => blockP_nonneg (h0 _ _) _ _ _ _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      (integral_blockP_le (h0 _ _) hD n.succ_pos hm (floor_lt hx.1 (hN n))).trans
        (add_le_add le_rfl (hM _ _)))
    (by
      filter_upwards [ae_hasDeriv hD, hθ] with x hx h1
      have h3 : Tendsto (fun n => V n ⌊(blocks T n:ℝ) * x⌋₊) atTop
          (𝓝 (priceRisk (τ x) |g x| (f x) (1/k) (T*k))) := by
        refine (blockP_limit_at (hP.nonneg x) hD hT hk hx.1 hx.2.1).congr' ?_
        filter_upwards [h1] with n h2
        simp only [V, h2]
      exact h3.comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      ((oneBin_tendsto hD hT hx.1 hx.2.2).add_const M).comp
        (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => integral_add (step_integrable (oneBin f g (blocks T (n+1)) (n+1))
        (blocks T (n+1))) (integrable_const M), unit_const,
        fun n => oneBin_integral hD (hN n) (n+1)]
      exact ((((scale_cube_tendsto hT).mul_const _).add_const 1).add_const M).comp
        (tendsto_add_atTop_nat 1))
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (V (n+1)) (hN n)

/-- Every mesh is above the constant. -/
theorem mesh_geV {M : ℝ} (hP : PriceFn τ M) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    ∫ x in (0:ℝ)..1, priceD f g (τ x) x ≤
      (∫ x in (0:ℝ)..1, priceRisk (τ x) |g x| (f x) (1/k) (T*k)) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hT', unit_integral, unit_integral, ← integral_mul_const]
  refine integral_mono ((hP.int _ fun s hs => priceD_integrable hD hs).mul_const _)
    (hP.int (fun s x => priceRisk s |g x| (f x) (1/k) (T*k)) fun s hs =>
      ((dens_major hD s).const_mul (T:ℝ)).mono' (riskP_aemeas hD s _ _).aestronglyMeasurable
        (ae_of_all _ (riskP_le hD hs hk T))) fun x => ?_
  refine le_of_eq_of_le ?_ (priceRisk_ge (hP.nonneg x) (abs_nonneg (g x)) (hD.nonneg x)
    (one_div_pos.mpr hk') (Nat.mul_pos hT hk))
  rw [priceD]; push_cast; field_simp

/-- The scaled sum of the block values converges. -/
theorem blockSumV_tendsto {M : ℝ} (hP : PriceFn τ M) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    {θ : ℕ → ℕ → ℝ} (h0 : ∀ n J, 0 ≤ θ n J) (hM : ∀ n J, θ n J ≤ M)
    (hθ : ∀ᵐ x ∂unitVol, ∀ᶠ n : ℕ in atTop, θ n ⌊(blocks T n:ℝ) * x⌋₊ = τ x) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n),
      ∫ X, blockP (θ n J) f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) atTop
        (𝓝 ((∫ x in (0:ℝ)..1, priceRisk (τ x) |g x| (f x) (1/k) (T*k)) / T)) := by
  have h := (blocks_ratio T).mul (averageV_limit hP hD hT hk h0 hM hθ)
  rw [one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

end OracleCount.Budget
