module

public import TameBins.CriticalWindowShape
import Mathlib.Tactic

/-!
# Block D: events for one sample size

`markov_one`: Markov's inequality for one sample size. `count_event`: the number of observations in
a window is close to its mean. `sub_event`: what is likely for samples of the scaled density is
likely for the observations in the window. `excess_unif`: `excess_of_near` with the bound for the
least loss only, and with one constant for all densities.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.CritD
open OracleCount OracleCount.LineCount GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {u w q : ℝ}

/-- Markov's inequality. -/
theorem markov_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {V : α → ℝ}
    (h0 : ∀ᵐ x ∂μ, 0 ≤ V x) (hi : Integrable V μ) {a c : ℝ} (hc : 0 < c)
    (hm : (∫ x, V x ∂μ) ≤ a*c) {S : Set α} (hS : ∀ᵐ x ∂μ, x ∈ S → c ≤ V x) :
    μ S ≤ ENNReal.ofReal a := by
  have h1 : μ S ≤ μ {x | ENNReal.ofReal c ≤ ENNReal.ofReal (V x)} := by
    refine measure_mono_ae ?_
    filter_upwards [hS] with x hx h
    exact ENNReal.ofReal_le_ofReal (hx h)
  have h2 := meas_ge_le_lintegral_div (μ := μ) hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  refine h1.trans (h2.trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0, ← ENNReal.ofReal_div_of_pos hc]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [div_le_iff₀ hc]

/-- The number of observations in a window. -/
theorem count_event (hf : Density f) (h : Win f u w q) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    samples f n {X | ¬ ((tally X (Ico u (u+w)) : ℝ) - n*q)^2 ≤ 4*(n*q)/δ} ≤
      ENNReal.ofReal (δ/2) := by
  have := hf.tail
  have hq := h.hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f)
    (measurableSet_Ico (a := u) (b := u+w))
  rw [h.real] at m3 m4
  refine markov_one (ae_of_all _ fun X => sq_nonneg _) m3 (by positivity)
    (m4.trans_eq (by field_simp; ring)) (ae_of_all _ fun X hX => (not_le.mp hX).le)

/-- **Transfer to a window**, for one sample size. -/
theorem sub_event (hf : Density f) (h : Win f u w q) {δ : ℝ} (hδ : 0 ≤ δ) (N₀ : ℕ)
    (G : ∀ k, Set (Fin k → ℝ)) (hG : ∀ k, MeasurableSet (G k))
    (hGm : ∀ k ≥ N₀, (GeneralPilot.sampleLaw (unitFun f u w q) k).real (G k)ᶜ ≤ δ) (n : ℕ) :
    samples f n {X | ¬ (N₀ ≤ tally X (Ico u (u+w)) →
      sub u w (inside X (Ico u (u+w))) X ∈ G _)} ≤ ENNReal.ofReal δ := by
  classical
  have := hf.tail
  have hφ := h.h1.law_ext
  let V (k : ℕ) (Y : Fin k → ℝ) : ℝ := if N₀ ≤ k then (G k)ᶜ.indicator (fun _ => 1) Y else 0
  have hpr := h.h1.dens.prob
  obtain ⟨i1, i2⟩ := sub_integral h.piece (n := n) hf (V := V) (b := fun _ => δ)
    (fun k => by
      by_cases hk : N₀ ≤ k
      · simp only [V, hk, ite_true]
        exact (integrable_const _).indicator (hG k).compl
      · simp only [V, hk, ite_false]; exact integrable_zero _ _ _)
    (fun k => by
      by_cases hk : N₀ ≤ k
      · simp only [V, hk, ite_true]
        rw [integral_indicator_const _ (hG k).compl, smul_eq_mul, mul_one, hφ]
        exact hGm k hk
      · simp only [V, hk, ite_false, integral_zero]; exact hδ)
  rw [integral_const, probReal_univ, one_smul] at i2
  refine markov_one (c := 1) (ae_of_all _ fun X => ?_) i1 one_pos (by linarith)
    (ae_of_all _ fun X hX => ?_)
  · simp only [V]; split_ifs
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    · exact le_rfl
  · simp only [mem_ofPred_eq, not_imp] at hX
    obtain ⟨hk, hbad⟩ := hX
    have h3 : N₀ ≤ (inside X (Ico u (u+w))).card := hk
    simp only [V, h3, ite_true]
    rw [indicator_of_mem (show _ ∈ (G _)ᶜ from hbad)]

/-- `excess_of_near` with the first half of `Budget`, for all densities at once. -/
theorem excess_unif {M e : ℝ} (hM : 0 ≤ M) (he : 0 < e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℝ → ℝ, H1Density f → ∀ (n : ℕ) (X : Fin n → ℝ), 1 ≤ cube n →
      (n:ℝ)*oracleLoss f X ≤ M*cube n →
      ∀ (g : ℝ → ℝ) (B : Bins) (τ : ℝ), MemLp g 2 unitVol → 0 ≤ τ → PilotNear g X B τ →
        cube n^2*sqDist g f ≤ ε → cube n^2*τ ≤ ε → Excess f X B e := by
  let η := e/(4*(M+1))
  have hη : 0 < η := by positivity
  let K := 2/η+4
  have hK : 0 < K := by positivity
  let ε := min 1 (e/(6*K))
  have hε : 0 < ε := by positivity
  have hεK : K*(3*ε) ≤ e/2 := by
    have h1 : ε ≤ e/(6*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨ε, hε, fun f h n X hT hB g B τ hg h0 hN h3 h4 => ⟨hN.1, ?_⟩⟩
  change _ ≤ _ + e*cube n
  have hT0 := cube_nonneg n
  have h1 := hN.excess h0 (h1_memLp h) hg hη
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h5 : n*(2*sqDist g f + τ/2) ≤ 3*ε*cube n := by
    calc (n:ℝ)*(2*sqDist g f + τ/2)
        = cube n*(2*(cube n^2*sqDist g f) + cube n^2*τ/2) := by
          nth_rw 1 [← cube_pow n]; ring
      _ ≤ cube n*(2*ε+ε/2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hT0 hε.le]
  have h6 := mul_le_mul_of_nonneg_left h5 hK.le
  have h7 := mul_le_mul_of_nonneg_right hεK hT0
  have h8 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*η)
  have h9 : 2*η*(M*cube n) ≤ e/2*cube n := by
    have : 2*η*M ≤ e/2 := by
      simp only [η]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 2*η*(M*cube n) = 2*η*M*cube n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hT0
  have e1 : (n:ℝ)*(2*η*oracleLoss f X + (2/η+4)*(2*sqDist g f + τ/2)) =
    2*η*(n*oracleLoss f X) + K*(n*(2*sqDist g f + τ/2)) := by simp only [K]; ring
  rw [e1] at h2
  linarith

end TameBins.Profile.Tails.CritD
