module

public import SharpCount.KappaLimit
public import SharpCount.LowerCount
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The constant of the sharp count (Lemma 18)

For the density f₀(x) = 1/(α+x) with α = 1/(e-1) one has |f₀'| = f₀², so the tube rate integrates to
the tube density itself. The number of up-crossings does not depend on the width a. So the tube
density has a limit as a → 0. The lower bound for the up-crossings makes it positive. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

/-! ### The comparison density -/

/-- The shift 1/(e-1). -/
def expShift : ℝ := 1/(Real.exp 1 - 1)

theorem expShift_pos : 0 < expShift := by
  have := Real.add_one_lt_exp (one_ne_zero)
  unfold expShift; exact div_pos one_pos (by linarith)

/-- The density 1/(α+x). -/
def expDens (x : ℝ) : ℝ := 1/(expShift+x)

theorem expDens_pos {x : ℝ} (hx : 0 ≤ x) : 0 < expDens x := by
  have := expShift_pos; unfold expDens; positivity

theorem expDens_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt expDens (-(expDens x)^2) x := by
  have h0 : expShift + x ≠ 0 := by have := expShift_pos; positivity
  have h := ((hasDerivAt_id x).const_add expShift).inv h0
  have e : expDens = fun x => (expShift + x)⁻¹ := by ext y; simp [expDens]
  rw [e]
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

theorem expDens_int : ∫ x in (0:ℝ)..1, expDens x = 1 := by
  have h0 := expShift_pos
  have h : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => Real.log (expShift+x)) (expDens x) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : expShift + x ≠ 0 := by have := hx.1; positivity
    exact ((hasDerivAt_id x).const_add expShift).log h1
  have hc : ContinuousOn expDens (uIcc 0 1) := fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx
    exact (expDens_deriv hx.1).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hc.intervalIntegrable,
    ← Real.log_div (by positivity) (by positivity)]
  have : (expShift+1)/(expShift+0) = Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (one_ne_zero)
    have h2 : Real.exp 1 - 1 ≠ 0 := by linarith
    unfold expShift; field_simp; ring
  rw [this, Real.log_exp]

theorem expDens_h1 : H1Density expDens := by
  have hc : ContinuousOn expDens (Icc 0 1) := fun x hx =>
    (expDens_deriv hx.1).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv expDens) (Icc 0 1) :=
    (hc.pow 2).neg.congr fun x hx => (expDens_deriv hx.1).deriv
  have hc' : ContinuousOn (fun x => deriv expDens x ^ 2) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact hd.pow 2
  have hd' : IntervalIntegrable (deriv expDens) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le zero_le_one]
  have h := (h1_iff (f := expDens)).mpr ⟨deriv expDens, hd', hc'.intervalIntegrable, fun x hx => ?_⟩
  · exact ⟨h.1, h.2, fun x hx => (expDens_pos hx.1).le, expDens_int⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := expDens)
      (fun y hy => ?_) (hd'.mono_set ?_)]
    · ring
    · rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2
    · rw [uIcc_of_le hx.1] at hy
      exact (expDens_deriv hy.1).differentiableAt.hasDerivAt

/-- The tube rate of f₀ is the tube density times f₀. -/
theorem expDens_rate (ω : ℝ → ℝ) (a : ℝ) :
    ∫ x in (0:ℝ)..1, tubeRate ω a |deriv expDens x| (expDens x) = ω a := by
  have h : ∀ x ∈ uIcc (0:ℝ) 1, tubeRate ω a |deriv expDens x| (expDens x) = expDens x * ω a := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h0 := expDens_pos hx.1
    rw [(expDens_deriv hx.1).deriv, abs_neg, abs_of_pos (by positivity), tubeRate,
      div_self (by positivity), Real.one_rpow, mul_one, cube_eq h0.le (by positivity) (by ring)]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_mul_const, expDens_int, one_mul]

theorem expDens_ne : ∃ x ∈ Icc (0:ℝ) 1, expDens x ≠ 1 := by
  by_contra! h
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  have := expShift_pos
  unfold expDens at h0 h1
  rw [div_eq_one_iff_eq (by positivity)] at h0 h1
  linarith

/-! ### The limit -/

/-- Events of positive probability in common, for one large sample size. -/
theorem common_sample {f : ℝ → ℝ} (h : H1Density f) {δ : ℝ} (hδ : δ < 1)
    {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Mostly f δ P) :
    ∃ n : ℕ, 0 < n ∧ ∃ X : Fin n → ℝ, P n X := by
  obtain ⟨n, ⟨E, hE, hp, hX⟩, hn⟩ := (Filter.Eventually.and hP (eventually_gt_atTop 0)).exists
  have := sampleLaw_prob h n
  refine ⟨n, hn, ?_⟩
  by_contra! hc
  have hE0 : E = ∅ := eq_empty_of_forall_notMem fun X hXE => hc X (hX X hXE)
  rw [hE0, compl_empty, probReal_univ] at hp
  linarith

/-- Up-crossings of the whole line lie in [0,1]. -/
theorem ups_unit {f : ℝ → ℝ} (h : H1Density f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ B, ups X B (Icc 0 1) = ups X B univ := by
  filter_upwards [sample_regular h n] with X hX B
  exact le_antisymm (ups_le_of_imp fun i _ => mem_univ _)
    (ups_le_of_imp fun i _ => Ioo_subset_Icc_self (hX.1.mem i))

/-- **Lemma 18.** The tube density has a positive limit as the width tends to zero. -/
theorem exists_kappa : ∃ κ : ℝ, 0 < κ ∧ Tendsto tubeDensity (𝓝[>] 0) (𝓝 κ) := by
  have h := expDens_h1
  have hrate {ϑ : ℝ} (hϑ : 0 < ϑ) := ups_rate h le_rfl zero_lt_one le_rfl
    (fun x hx => expDens_pos hx.1) hϑ (show (0:ℝ) < 1/4 by norm_num)
  simp only [expDens_rate] at hrate
  have hcau : Cauchy (map tubeDensity (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a₀, ha₀, ha⟩ := hrate (show 0 < ε/4 by positivity)
    refine ⟨tubeDensity '' Ioc 0 a₀, image_mem_map (Ioc_mem_nhdsGT ha₀), ?_⟩
    rintro _ ⟨a, ⟨h1, h2⟩, rfl⟩ _ ⟨a', ⟨h1', h2'⟩, rfl⟩
    obtain ⟨e, he, hE⟩ := ha a h1 h2
    obtain ⟨e', he', hE'⟩ := ha a' h1' h2'
    obtain ⟨n, hn, X, hX, hX'⟩ := common_sample h (by norm_num) (hE.and hE')
    obtain ⟨B, hB⟩ := exists_excess (f := expDens) (X := X) hn (lt_min he he')
    have k1 := hX B (hB.mono (min_le_left _ _))
    have k2 := hX' B (hB.mono (min_le_right _ _))
    rw [Real.dist_eq]
    rw [abs_sub_comm] at k1
    exact (abs_sub_le _ _ _).trans_lt (lt_of_le_of_lt (add_le_add k1 k2) (by linarith))
  obtain ⟨κ, hκ⟩ := cauchy_map_iff_exists_tendsto.mp hcau
  refine ⟨κ, ?_, hκ⟩
  obtain ⟨c, hc, hlow⟩ := ups_lower h expDens_ne
  obtain ⟨a₀, ha₀, ha⟩ := hrate (half_pos hc)
  refine (half_pos hc).trans_le (ge_of_tendsto hκ ?_)
  filter_upwards [Ioc_mem_nhdsGT ha₀] with a ⟨h1, h2⟩
  obtain ⟨e, he, hE⟩ := ha a h1 h2
  obtain ⟨n, hn, X, hX, hX', hu⟩ := common_sample h (by norm_num)
    (hE.and ((hlow.mostly (show (0:ℝ) < 1/4 by norm_num)).and
      ((WHP.of_ae (ups_unit h)).mostly (show (0:ℝ) < 1/4 by norm_num))))
  obtain ⟨B, hB⟩ := exists_excess (f := expDens) (X := X) hn (lt_min he hc)
  have k1 := hX B (hB.mono (min_le_left _ _))
  have k2 := hX' B (hB.mono (min_le_right _ _))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [hu B, abs_le] at k1
  have k3 : c ≤ (ups X B univ : ℝ)/(n:ℝ)^(2/3:ℝ) := by rwa [le_div_iff₀ (by positivity)]
  linarith [k1.2]

/-- The constant of the count. -/
def countC : ℝ := exists_kappa.choose

theorem countC_pos : 0 < countC := exists_kappa.choose_spec.1

theorem countC_lim : Tendsto tubeDensity (𝓝[>] 0) (𝓝 countC) := exists_kappa.choose_spec.2

/-- The tube density is bounded. -/
theorem tubeDensity_bounded : ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → tubeDensity a ≤ C := by
  obtain ⟨a₀, ha₀, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (countC_lim.eventually_le_const (lt_add_one countC))
  refine ⟨max (countC+1) (1/a₀), lt_max_of_lt_right (one_div_pos.mpr ha₀), fun a ha => ?_⟩
  rcases le_or_gt a a₀ with h1 | h1
  · exact (h ⟨ha, h1⟩).trans (le_max_left _ _)
  · exact ((tubeDensity_spec a ha).2.1.trans
      (one_div_le_one_div_of_le ha₀ h1.le)).trans (le_max_right _ _)

end OracleCount.SharpCount
