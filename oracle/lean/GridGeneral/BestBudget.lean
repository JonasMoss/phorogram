module

public import GridGeneral.BestMin
public import GridGeneral.PlacedWeight
public import Mathlib.Topology.Order.Separable

/-! # The number of knots bought at a price

At the price μ the best number of knots per length near x is θ(x) R(f(x)/μ), with
θ = (f'²/f)^(1/3) and R = `bestR`. The budget is its integral.

* `level_slope`: on countably many level sets of f the slope is zero almost everywhere.
* `spend_le`, `spend_integrable`: a majorant K(μ)(1 + f'²).
* `budget_cont`: the budget is continuous in μ > 0. The jumps of R do not matter, by `level_slope`.
* `exists_price`: if φ > `sharpC` and f is not constant, every budget l > 0 belongs to a price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {l μ : ℝ}

/-! ### Level sets -/

theorem level_one (hD : Dens f g) (c : ℝ) : ∀ᵐ x ∂unitVol, f x = c → g x = 0 := by
  let s : Set ℝ := {x | f x = c}
  have h1 : ∀ᵐ x ∂unitVol, x ∉ {x ∈ s | 𝓝[s \ {x}] x = ⊥} :=
    ae_restrict_of_ae ((countable_ofPred_isolated_within (s := s)).ae_notMem volume)
  filter_upwards [h1, ae_hasDeriv hD] with x h2 h3 hx
  have h4 : (𝓝[s \ {x}] x).NeBot := ⟨fun h => h2 ⟨hx, h⟩⟩
  have h5 : ∃ᶠ y in 𝓝[≠] x, f y = c := by
    have h6 : ∃ᶠ y in 𝓝[s \ {x}] x, f y = c :=
      (eventually_mem_nhdsWithin.mono fun y (hy : y ∈ s \ {x}) => hy.1).frequently
    exact h6.filter_mono (nhdsWithin_mono x fun y hy => hy.2)
  rw [← h3.2.1.deriv]
  exact deriv_zero_of_frequently_const h5

/-- On countably many level sets the slope is zero almost everywhere. -/
theorem level_slope (hD : Dens f g) {N : Set ℝ} (hN : N.Countable) :
    ∀ᵐ x ∂unitVol, f x ∈ N → g x = 0 := by
  filter_upwards [(ae_ball_iff hN).2 fun c _ => level_one hD c] with x h hx
  exact h (f x) hx rfl

/-! ### The spending -/

/-- Best number of knots per length near x at the price μ. -/
def spend (f g : ℝ → ℝ) (μ x : ℝ) : ℝ := unitOf |g x| (f x) * bestR (f x / μ)

/-- The number of knots at the price μ. -/
def budget (f g : ℝ → ℝ) (μ : ℝ) : ℝ := ∫ x, spend f g μ x ∂unitVol

theorem unitOf_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ unitOf a b := by
  unfold unitOf; positivity

theorem unitOf_zero (b : ℝ) : unitOf 0 b = 0 := by
  rw [unitOf, zero_pow two_ne_zero, zero_div, Real.zero_rpow (by norm_num)]

theorem spend_nonneg (hD : Dens f g) (μ x : ℝ) : 0 ≤ spend f g μ x :=
  mul_nonneg (unitOf_nonneg _ (hD.nonneg x)) (bestR_nonneg _)

/-- θ f^(1/3) is at most |f'|^(2/3). -/
theorem unitOf_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : unitOf a b * b^(1/3:ℝ) ≤ a^(2/3:ℝ) := by
  rw [unitOf, ← Real.mul_rpow (by positivity) hb]
  have h1 : a^2/b*b ≤ a^2 := by
    rcases hb.eq_or_lt with rfl | h
    · rw [mul_zero]; positivity
    · rw [div_mul_cancel₀ _ h.ne']
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

theorem rpow_two_thirds_le {a : ℝ} (ha : 0 ≤ a) : a^(2/3:ℝ) ≤ 1 + a^2 := by
  rcases le_total a 1 with h | h
  · exact (Real.rpow_le_one ha h (by norm_num)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · refine (Real.rpow_le_rpow_of_exponent_le h (show (2/3:ℝ) ≤ 2 by norm_num)).trans ?_
    rw [Real.rpow_two]; linarith

/-- The factor of the majorant. -/
def spendK (S μ : ℝ) : ℝ := 25/12 * ((1/μ)^(1/3:ℝ) + S^(2/3:ℝ) * (1/μ))

theorem spend_le (hD : Dens f g) (hμ : 0 < μ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    spend f g μ x ≤ spendK (supBd g) μ * (1 + g x ^ 2) := by
  have hb := hD.nonneg x
  have hbS := dens_sup hD hx
  have hS := (supBd_pos g).le
  have hu := unitOf_nonneg |g x| hb
  have hi : 0 ≤ 1/μ := by positivity
  set θ := unitOf |g x| (f x)
  have h1 : θ * f x ^ (1/3:ℝ) ≤ 1 + g x ^ 2 := by
    refine (unitOf_cube (abs_nonneg _) hb).trans ?_
    rw [← sq_abs (g x)]; exact rpow_two_thirds_le (abs_nonneg _)
  have h2 : θ * f x ≤ supBd g ^ (2/3:ℝ) * (1 + g x ^ 2) := by
    have e : f x = f x ^ (1/3:ℝ) * f x ^ (2/3:ℝ) := by
      rw [← Real.rpow_add_of_nonneg hb (by norm_num) (by norm_num)]; norm_num
    have h3 : f x ^ (2/3:ℝ) ≤ supBd g ^ (2/3:ℝ) := Real.rpow_le_rpow hb hbS (by norm_num)
    calc θ * f x = θ * f x ^ (1/3:ℝ) * f x ^ (2/3:ℝ) := by rw [mul_assoc, ← e]
      _ ≤ (1 + g x ^ 2) * supBd g ^ (2/3:ℝ) :=
        mul_le_mul h1 h3 (Real.rpow_nonneg hb _) (by positivity)
      _ = _ := mul_comm _ _
  have h4 := mul_le_mul_of_nonneg_left (bestR_le (div_nonneg hb hμ.le)) hu
  refine h4.trans ?_
  have e : (f x / μ)^(1/3:ℝ) = f x ^ (1/3:ℝ) * (1/μ)^(1/3:ℝ) := by
    rw [← Real.mul_rpow hb hi, mul_one_div]
  have h5 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hi (1/3))
  have h6 := mul_le_mul_of_nonneg_right h2 hi
  rw [e, spendK]
  calc θ * (25/12 * (f x ^ (1/3:ℝ) * (1/μ)^(1/3:ℝ) + f x / μ)) =
      25/12 * (θ * f x ^ (1/3:ℝ) * (1/μ)^(1/3:ℝ) + θ * f x * (1/μ)) := by ring
    _ ≤ 25/12 * ((1 + g x ^ 2) * (1/μ)^(1/3:ℝ) +
        supBd g ^ (2/3:ℝ) * (1 + g x ^ 2) * (1/μ)) := by gcongr
    _ = _ := by ring

theorem unit_aemeas (hD : Dens f g) : AEMeasurable (fun x => unitOf |g x| (f x)) unitVol :=
  have h1 := dens_aemeas hD
  ((h1.fst.pow_const 2).div h1.snd).pow_const _

theorem spend_aesm (hD : Dens f g) (μ : ℝ) : AEStronglyMeasurable (spend f g μ) unitVol :=
  ((unit_aemeas hD).mul (bestR_mono.measurable.comp_aemeasurable
    ((dens_aemeas hD).snd.div_const μ))).aestronglyMeasurable

theorem spend_major (hD : Dens f g) (K : ℝ) :
    Integrable (fun x => K * (1 + g x ^ 2)) unitVol :=
  ((integrable_const _).add (dens_sq_int hD)).const_mul K

theorem spend_integrable (hD : Dens f g) (hμ : 0 < μ) : Integrable (spend f g μ) unitVol := by
  refine (spend_major hD (spendK (supBd g) μ)).mono' (spend_aesm hD μ) ?_
  filter_upwards [unit_mem] with x hx
  rw [Real.norm_of_nonneg (spend_nonneg hD μ x)]
  exact spend_le hD hμ hx

theorem spendK_anti {S μ' : ℝ} (hS : 0 ≤ S) (hμ : 0 < μ) (h : μ ≤ μ') :
    spendK S μ' ≤ spendK S μ := by
  have hμ' := hμ.trans_le h
  have h1 := one_div_le_one_div_of_le hμ h
  have h2 : (1/μ')^(1/3:ℝ) ≤ (1/μ)^(1/3:ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  unfold spendK; gcongr

/-! ### The budget -/

/-- **The budget is continuous in the price.** -/
theorem budget_cont (hD : Dens f g) : ContinuousOn (budget f g) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun μ hμ => ?_
  have hμ : 0 < μ := hμ
  have hS := (supBd_pos g).le
  have hN : ((fun y => y * μ) '' jumps).Countable := jumps_countable.image _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => spendK (supBd g) (μ/2) * (1 + g x ^ 2))
    (Eventually.of_forall fun ν => spend_aesm hD ν) ?_ (spend_major hD _) ?_
  · filter_upwards [Ioi_mem_nhds (half_lt_self hμ)] with ν hν
    filter_upwards [unit_mem] with x hx
    rw [Real.norm_of_nonneg (spend_nonneg hD ν x)]
    refine (spend_le hD ((half_pos hμ).trans hν) hx).trans ?_
    exact mul_le_mul_of_nonneg_right (spendK_anti hS (half_pos hμ) (le_of_lt hν)) (by positivity)
  · filter_upwards [level_slope hD hN] with x hx
    by_cases hj : f x / μ ∈ jumps
    · have h0 : g x = 0 := hx ⟨_, hj, div_mul_cancel₀ _ hμ.ne'⟩
      simp only [spend, h0, abs_zero, unitOf_zero, zero_mul]
      exact tendsto_const_nhds
    · have hc : ContinuousAt bestR (f x / μ) := not_not.1 hj
      have h1 : ContinuousAt (fun ν => f x / ν) μ := continuousAt_const.div continuousAt_id hμ.ne'
      exact (hc.tendsto.comp h1.tendsto).const_mul _

theorem budget_small (hD : Dens f g) (hl : 0 < l) : ∃ μ > 0, budget f g μ ≤ l := by
  let I := ∫ x, (1 + g x ^ 2) ∂unitVol
  have h1 : Tendsto (fun μ : ℝ => 1/μ) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h2 : Tendsto (fun μ : ℝ => spendK (supBd g) μ * I) atTop (𝓝 0) := by
    have h3 := (h1.rpow_const (p := 1/3) (Or.inr (by norm_num))).add
      (h1.const_mul (supBd g ^ (2/3:ℝ)))
    have h4 := (h3.const_mul (25/12)).mul_const I
    rw [Real.zero_rpow (by norm_num), mul_zero, add_zero, mul_zero, zero_mul] at h4
    exact h4
  obtain ⟨μ, h3, hμ⟩ := ((h2.eventually_lt_const hl).and (eventually_gt_atTop 0)).exists
  refine ⟨μ, hμ, le_trans ?_ h3.le⟩
  rw [budget, ← integral_const_mul]
  exact integral_mono_ae (spend_integrable hD hμ) (spend_major hD _)
    (unit_mem.mono fun x hx => spend_le hD hμ hx)

/-- If f is not constant, a low price gives a large budget. -/
theorem budget_large (hD : Dens f g) (hC : ∀ r, 0 < r → sharpC < phi r)
    (hne : ¬ ∀ᵐ x ∂unitVol, g x = 0) (l : ℝ) : ∃ μ > 0, l ≤ budget f g μ := by
  let θ (x : ℝ) : ℝ := unitOf |g x| (f x)
  let A (k : ℕ) : Set ℝ := {x | g x ≠ 0 ∧ 1/((k:ℝ)+1) ≤ f x}
  -- the slope is not zero on a set where f is bounded below
  obtain ⟨k, hk⟩ : ∃ k, unitVol (A k) ≠ 0 := by
    by_contra h
    push Not at h
    refine hne ?_
    have h1 : ∀ᵐ x ∂unitVol, ∀ k, x ∉ A k := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1
      (h k)
    filter_upwards [h1, level_one hD 0] with x h2 h3
    by_contra hg
    have hf : 0 < f x := (hD.nonneg x).lt_of_ne fun h => hg (h3 h.symm)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hf
    exact h2 k ⟨hg, hk.le⟩
  set η : ℝ := 1/((k:ℝ)+1)
  have hη : 0 < η := by positivity
  let ψ : ℝ → ℝ := {x | η ≤ f x}.indicator θ
  have hs : MeasurableSet {x | η ≤ f x} := measurableSet_le measurable_const hD.cont.measurable
  have hθ0 (x : ℝ) : 0 ≤ θ x := unitOf_nonneg _ (hD.nonneg x)
  have hψ0 (x : ℝ) : 0 ≤ ψ x := indicator_nonneg (fun x _ => hθ0 x) x
  -- at the price f = η t the spending is at least M ψ
  have key (M t : ℝ) (ht : 0 < t) (h : ∀ s, t ≤ s → ∀ r, IsBest s r → M < r) (x : ℝ) :
      M * ψ x ≤ spend f g (η/t) x := by
    by_cases hx : η ≤ f x
    · have h1 : t ≤ f x / (η/t) := by
        rw [le_div_iff₀ (by positivity), mul_div_cancel₀ _ ht.ne']; exact hx
      have h2 := h _ h1 _ (bestR_spec (ht.trans_le h1))
      simp only [ψ, indicator_of_mem (show x ∈ {x | η ≤ f x} from hx), spend]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h2.le (hθ0 x)
    · simp only [ψ, indicator_of_notMem (show x ∉ {x | η ≤ f x} from hx), mul_zero]
      exact spend_nonneg hD _ x
  have hψi : Integrable ψ unitVol := by
    obtain ⟨t, ht, h⟩ := best_unbounded hC 1
    refine (spend_integrable hD (div_pos hη ht)).mono'
      ((unit_aemeas hD).indicator hs).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hψ0 x)]
    simpa only [one_mul] using key 1 t ht h x
  have hκ : 0 < ∫ x, ψ x ∂unitVol := by
    rw [integral_pos_iff_support_of_nonneg hψ0 hψi]
    refine (pos_iff_ne_zero.2 hk).trans_le (measure_mono fun x hx => ?_)
    have hf : η ≤ f x := hx.2
    rw [Function.mem_support]
    simp only [ψ, indicator_of_mem (show x ∈ {x | η ≤ f x} from hf)]
    exact (unitOf_pos (abs_pos.2 hx.1) (hη.trans_le hf)).ne'
  obtain ⟨t, ht, h⟩ := best_unbounded hC (l / ∫ x, ψ x ∂unitVol)
  refine ⟨η/t, div_pos hη ht, ?_⟩
  have h1 := integral_mono (hψi.const_mul (l / ∫ x, ψ x ∂unitVol))
    (spend_integrable hD (div_pos hη ht)) (key _ t ht h)
  rwa [integral_const_mul, div_mul_cancel₀ _ hκ.ne'] at h1

/-- **Every budget belongs to a price.** -/
theorem exists_price (hD : Dens f g) (hC : ∀ r, 0 < r → sharpC < phi r)
    (hne : ¬ ∀ᵐ x ∂unitVol, g x = 0) (hl : 0 < l) : ∃ μ > 0, budget f g μ = l := by
  obtain ⟨a, ha, h1⟩ := budget_small hD hl
  obtain ⟨b, hb, h2⟩ := budget_large hD hC hne l
  have hsub : uIcc a b ⊆ Ioi 0 := fun x hx => (lt_min ha hb).trans_le hx.1
  obtain ⟨μ, hμ, h3⟩ := intermediate_value_uIcc ((budget_cont hD).mono hsub)
    (show l ∈ uIcc (budget f g a) (budget f g b) from Icc_subset_uIcc ⟨h1, h2⟩)
  exact ⟨μ, hsub hμ, h3⟩

end OracleCount.GridGeneral
