module

public import SharpCount.UpsLimit
public import SharpCount.ContentsRules
import Mathlib.Tactic

/-! # Theorem B: the sharp count

The number of occupied bins of all near fits is close to countC n^{2/3} times the integral of
(f|f'|)^{1/3}. It is at most the number of up-crossings, and the deficit is small. The two main
cases are the true density itself and the spline chosen by cross-validation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

/-- The occupied bins of every partition are at most as many as its up-crossings. -/
theorem occupied_le_ups (h : H1Density f) (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B →
    (occupied X B : ℝ) ≤ ups X B univ := by
  filter_upwards [sample_regular h n] with X hX B hB
  rw [ups_eq hB hX.1.mem (reg_injective hX.1)]
  push_cast
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- **Theorem B.** The number of occupied bins of all near fits at once. -/
theorem sharp_count (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g)
    (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) →
      |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε := by
  intro δ hδ
  obtain ⟨e, he, hups⟩ := ups_limit h (half_pos hε) (half_pos hδ)
  have hrest := ((near_excess h hg h0 hτ he).and ((deficit h hg hs h0 hτ (half_pos hε)).and
    (WHP.of_ae (occupied_le_ups h)))).mostly (half_pos hδ)
  refine (hups.and hrest).transfer (add_halves δ).le ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1, h2, h3, h4⟩ B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
  have k1 := h1 B (h2 B hB)
  have k2 : (ups X B univ : ℝ)/(n:ℝ)^(2/3:ℝ) ≤ (occupied X B : ℝ)/(n:ℝ)^(2/3:ℝ) + ε/2 := by
    rw [div_le_iff₀ hT, add_mul, div_mul_cancel₀ _ hT.ne']
    exact h3 B hB
  have k3 : (occupied X B : ℝ)/(n:ℝ)^(2/3:ℝ) ≤ (ups X B univ : ℝ)/(n:ℝ)^(2/3:ℝ) :=
    div_le_div_of_nonneg_right (h4 B hB.1) hT.le
  rw [abs_le] at k1 ⊢
  constructor <;> linarith [k1.1, k1.2]

/-- **The sharp count of the oracle.** -/
theorem oracle_sharp_count (h : H1Density f) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear f X B (τ n) →
      |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε :=
  sharp_count h (closeP_self h) (slopeClose_self h) h0 hτ hε

/-- **The sharp count of a rule computed from the sample**: the histogram fitted to the linear
spline chosen by cross-validation on the same sample. -/
theorem cv_sharp_count (h : H1Density f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (cvSpline n (s n) X) X B (τ n) →
      |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε :=
  have hr := cvSpline_risk h hs hmin
  sharp_count h (closeP_of_risk h hr)
    (slopeClose_of_spline h top_range (fun n _ => cvSpline_coef (hs n) _) hr) h0 hτ hε

end OracleCount.SharpCount
