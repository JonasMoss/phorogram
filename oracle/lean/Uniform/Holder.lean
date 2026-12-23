module

public import Uniform.Sharp

/-! # Densities with a Hölder continuous derivative

The simplest class on which one rule is uniformly as good as the oracle: the derivative is bounded
and Hölder continuous with common constants, and the density stays away from the uniform one. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot SharpRisk SharpCount

variable {f f' : ℝ → ℝ} {α L : ℝ}

/-- f is a probability density on [0,1] with derivative f' on [0,1] (one-sided at the ends), where
|f'| ≤ L and |f' x - f' y| ≤ L|x-y|^α. Values outside [0,1] play no role. -/
structure HolderDensity (α L : ℝ) (f f' : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : (∫ x in (0:ℝ)..1, f x) = 1
  deriv : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x
  bound : ∀ x ∈ Icc (0:ℝ) 1, |f' x| ≤ L
  holder : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f' x - f' y| ≤ L * |x - y|^α

theorem HolderDensity.deriv_eq (h : HolderDensity α L f f') {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    _root_.deriv f x = f' x :=
  ((h.deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv

theorem HolderDensity.L_nonneg (h : HolderDensity α L f f') : 0 ≤ L :=
  (abs_nonneg _).trans (h.bound 0 ⟨le_rfl, zero_le_one⟩)

theorem deriv_ae_eq (h : HolderDensity α L f f') :
    ∀ᵐ x : ℝ, x ∈ Ioc (0:ℝ) 1 → _root_.deriv f x = f' x := by
  have h2 : ∀ᵐ x : ℝ, x ≠ 1 := Measure.ae_ne volume 1
  filter_upwards [h2] with x hx1 hx
  exact h.deriv_eq ⟨hx.1, hx.2.lt_of_ne hx1⟩

/-- Such a density belongs to H¹[0,1]. -/
theorem HolderDensity.h1 (h : HolderDensity α L f f') : H1Density f := by
  have hL := h.L_nonneg
  have hac : AbsolutelyContinuousOnInterval f 0 1 := by
    have h1 : LipschitzOnWith L.toNNReal f (Icc 0 1) :=
      (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le h.deriv fun x hx => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal L hL, coe_nnNorm]; exact h.bound x hx
    rw [← uIcc_of_le zero_le_one] at h1
    exact h1.absolutelyContinuousOnInterval
  refine ⟨hac, ?_, h.nonneg, h.mass⟩
  refine (intervalIntegrable_const (c := L^2)).mono_fun
    ((intervalIntegrable_iff.mp hac.intervalIntegrable_deriv).1.pow 2) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
  filter_upwards [deriv_ae_eq h] with x hx hx'
  rw [hx hx', norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hL]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.bound x (Ioc_subset_Icc_self hx')) 2

/-- The energy is at most L². -/
theorem HolderDensity.energy (h : HolderDensity α L f f') :
    (∫ x in (0:ℝ)..1, _root_.deriv f x^2) ≤ L^2 := by
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one h.h1.sq
    (intervalIntegrable_const (c := L^2)) fun x hx => by
      rw [h.deriv_eq hx, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.bound x (Ioo_subset_Icc_self hx)) 2
  simpa using h1

/-- The means of the derivative over J cells are within L J^{-α} of it. -/
theorem HolderDensity.slopeErr_le (h : HolderDensity α L f f') (hα : 0 < α) {J : ℕ} (hJ : 0 < J) :
    slopeErr J f ≤ (L * (1/(J:ℝ))^α)^2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hL := h.L_nonneg
  have h1 : ∀ i ∈ Finset.range J, ∫ x in ((i:ℝ)/J)..(((i:ℝ)+1)/J),
      (J * (∫ t in ((i:ℝ)/J)..(((i:ℝ)+1)/J), _root_.deriv f t) - _root_.deriv f x)^2 ≤
        1/J * (L * (1/(J:ℝ))^α)^2 := fun i hi => by
    have hiJ := Finset.mem_range.mp hi
    have hsub := cell_subset hiJ
    refine (cell_mean_best hiJ h.h1.ac.intervalIntegrable_deriv h.h1.sq (f' (i/J))).trans ?_
    have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (cell_le J i)
      (cell_integrable (sub_sq_integrable (intervalIntegrable_const (c := f' (i/J)))
        intervalIntegrable_const h.h1.ac.intervalIntegrable_deriv h.h1.sq) hiJ)
      (intervalIntegrable_const (c := (L * (1/(J:ℝ))^α)^2)) fun x hx => by
        have hx1 := hsub (Ioo_subset_Icc_self hx)
        have hx0 := hsub (left_mem_Icc.mpr (cell_le J i))
        have hxo : x ∈ Ioo (0:ℝ) 1 :=
          ⟨hx0.1.trans_lt hx.1, hx.2.trans_le (hsub (right_mem_Icc.mpr (cell_le J i))).2⟩
        rw [h.deriv_eq hxo, ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((h.holder _ hx0 x hx1).trans ?_) 2
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hα.le) hL
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1]), ← cell_width J i]
        linarith [hx.2]
    rwa [intervalIntegral.integral_const, cell_width, smul_eq_mul] at h2
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **One rule for all smooth densities.** Fix α, L, η > 0. For every ε > 0 there is one sample size
N such that for all n ≥ N and all densities f that are differentiable on [0,1] with |f'| ≤ L and
|f' x - f' y| ≤ L|x-y|^α and that have a value of at least 1+η, the risk of the rule is at most 1+ε
times the risk of the oracle. The rule depends neither on f nor on α, L and η. -/
theorem uniform_holder {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)}
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hR : FittedRule s B) (hα : 0 < α) (L : ℝ) {η : ℝ}
    (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f f' : ℝ → ℝ, HolderDensity α L f f' →
      (∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x) → SharpWithin ε f n (B n) := by
  let S : Set (ℝ → ℝ) := {f | (∃ f', HolderDensity α L f f') ∧ ∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x}
  have hsl : SlopesClose S := by
    intro δ hδ
    have h0 : Tendsto (fun i : ℕ => (1/((2^i : ℕ):ℝ))^α) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i : ℕ => 1/((2^i : ℕ):ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
      have := h1.rpow_const (p := α) (.inr hα.le)
      rwa [Real.zero_rpow hα.ne'] at this
    have h1 := (h0.const_mul L).pow 2
    rw [mul_zero, zero_pow two_ne_zero] at h1
    obtain ⟨k, hk⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds hδ))
    refine ⟨k, fun i hi f hf => ?_⟩
    obtain ⟨⟨f', h⟩, -⟩ := hf
    exact (h.slopeErr_le hα (by positivity)).trans (hk i hi).le
  obtain ⟨N, hN⟩ := uniform_sharp hR (S := S) (Γ := L^2) (fun f ⟨⟨_, h⟩, _⟩ => h.h1)
    (fun f ⟨⟨_, h⟩, _⟩ => h.energy) hη (fun f hf => hf.2) hsl hε
  exact ⟨N, fun n hn f f' h hx => hN n hn f ⟨⟨f', h⟩, hx⟩⟩

end OracleCount.Uniform
