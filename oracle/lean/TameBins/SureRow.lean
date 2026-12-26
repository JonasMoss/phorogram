module

public import TameBins.SureRuns
public import TameBins.SureEnv
import Mathlib.Tactic

/-!
# Shells with a common knot, for `n` observations

`row_good`: off an event with probability at most `1/n²`, each run of `n ^ δ` shells of a row has a shell
with a common knot.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw poissonSample)
open Edge (Slow lam)
open Edge.Dense (off)

/-- The length of a run. -/
def runLen (δ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ δ⌉₊

/-- **Every run has a shell with a common knot.** -/
theorem row_good : ∃ Λ : ℝ, 2 ≤ Λ ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (δ : ℝ), Density f → Slow f I → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (y : ℕ → ℝ), N ≤ n → (∀ j, y (j + 1) = 2 * y j) → y 0 ∈ off I →
      y N ∈ I → (∀ j < N, Λ ≤ lam f n (y j)) → ∃ G : Set (Fin n → ℝ),
        (samples f n).real Gᶜ ≤ 1 / (n : ℝ) ^ 2 ∧ ∀ X ∈ G, Function.Injective X ∧ (∀ i, X i ≠ 0) ∧
          ∀ i, i + runLen δ n ≤ N → ∃ j, i ≤ j ∧ j < i + runLen δ n ∧ Shell f I X (y j) := by
  obtain ⟨Λ, C, c, hΛ, hC, hc, H⟩ := run_shells
  refine ⟨Λ, hΛ, fun f I δ hf hs hδ => ?_⟩
  have := hf.prob
  obtain ⟨C₁, hC₁, htr⟩ := Rigid.outer_transfer (law f)
  have e1 := exp_small hc (show 0 < δ / 2 by positivity) (C₁ * C) (1 / 2 + 1 + 2) one_pos
  filter_upwards [e1, eventually_ge_atTop 1] with n e1 hn N y hNn hy h0 hN hlam
  have hn0 : 0 < n := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have := hf.prob_samples n
  obtain ⟨S, -, hS, hrun⟩ := H f I n N y hf hs hn0 hy h0 hN hlam
  set R := runLen δ n with hR
  have hR1 : (n : ℝ) ^ δ ≤ R := Nat.le_ceil _
  have pos (j) : 0 < y j := by
    induction j with
    | zero => exact h0.2
    | succ j ih => rw [hy]; linarith
  have mono : Monotone y := monotone_nat_of_le_succ fun j => by rw [hy]; linarith [pos j]
  have mem {j} (hj : j ≤ N) : y j ∈ off I :=
    ⟨hs.interval.out h0.1 hN ⟨mono (Nat.zero_le j), mono hj⟩, pos j⟩
  let B (i : ℕ) : Set (Fin n → ℝ) := draw n ⁻¹' {w | ∀ k ∈ Finset.Ico i (i + R), w ∉ S k}
  set U := ⋃ i ∈ (Finset.range N).filter fun i => i + R ≤ N, B i with hU
  have hB (i) (hi : i + R ≤ N) : (samples f n).real (B i) ≤ 1 / (n : ℝ) ^ 3 := by
    have h1 := htr n hn0 {w | ∀ k ∈ Finset.Ico i (i + R), w ∉ S k}
    have h2 := hrun i (i + R) (by omega) hi
    rw [Nat.add_sub_cancel_left] at h2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    have h3 : (n : ℝ) ^ (δ / 2) ≤ √(R : ℝ) := by
      rw [show δ / 2 = δ * (1 / 2) by ring, Real.rpow_mul hn'.le, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hR1
    rw [le_div_iff₀ (by positivity)]
    have e : (n : ℝ) ^ (1 / 2 + 1 + 2 : ℝ) = √n * n ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hn']; norm_num
    rw [e] at e1
    calc _ = C₁ * C * (√n * n ^ 3) * Real.exp (-(c * √(R : ℝ))) := by ring
      _ ≤ C₁ * C * (√n * n ^ 3) * Real.exp (-(c * (n : ℝ) ^ (δ / 2))) := by
          gcongr
      _ ≤ 1 := e1
  have hUp : (samples f n).real U ≤ 1 / (n : ℝ) ^ 2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i hi =>
      hB i (Finset.mem_filter.1 hi).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (((Finset.range N).filter fun i => i + R ≤ N).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_range N).trans_le hNn)
    calc _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 3) := by gcongr
      _ = _ := by field_simp
  have hR0 : 0 < R := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hn' _)
  refine ⟨{X | (Function.Injective X ∧ ∀ i, X i ≠ 0) ∧ X ∉ U}, ?_, fun X hX =>
    ⟨hX.1.1, hX.1.2, fun i hi => ?_⟩⟩
  · refine le_trans (real_mono_ae ?_) hUp
    filter_upwards [ae_injective f n, Envelope.ae_ne hf n 0] with X h1 h2 h3
    by_contra h4
    exact h3 ⟨⟨h1, h2⟩, h4⟩
  · have h1 : X ∉ B i := fun h => hX.2 (mem_iUnion₂.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩, h⟩)
    simp only [B, mem_preimage, mem_ofPred_eq, not_forall, not_not, Finset.mem_Ico] at h1
    obtain ⟨j, ⟨j1, j2⟩, j3⟩ := h1
    obtain ⟨k1, k2, k3⟩ := hS j (by omega) _ j3
    refine ⟨j, j1, j2, mem (by omega), ?_, k1, k3, k2⟩
    rw [← hy]; exact (mem (by omega)).1

end TameBins.Sure
