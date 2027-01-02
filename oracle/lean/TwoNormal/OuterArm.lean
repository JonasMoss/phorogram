module

public import TwoNormal.OuterZone
import Mathlib.Tactic

/-!
# The bins in a thin arm, for all twins at once

`arm_same`: `h` has a thin arm `A` outside of the flat intervals. The division of `A` into cells is
made for `h` only. The statistic is the sum of the greatest counts of the problems on those cells
that are zones of `h` with many units. In all other cells each best core of each twin has few bins.
The error is at most `B Λ √n`, with an absolute constant `B`.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Out
open TameBins
open OracleCount (Batch draw)
open OracleCount.CLT (countField)
open TameBins.Zone (IsZone units Thin arm)
open TameBins.Zone.Parts (Err obs)
open TameBins.Zone.Cell
open TameBins.Rest (inside End)

variable {g h : ℝ → ℝ} {K n κ : ℕ} {J : Fin K → Set ℝ} {φ T a b C K₀ : ℝ} {e : End} {j : ℤ} {Λ : ℝ}

/-- **One cell of `h`.** The constant depends on the constants of the tools only. -/
theorem cell_twin (hC : 0 ≤ C) (hK₀ : 1 ≤ K₀) : ∃ B : ℝ, 0 < B ∧
    ∀ (n : ℕ) (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ) (φ T : ℝ) (κ : ℕ) (a b : ℝ), Tools n C K₀ →
      Density h → IsCell h n φ T κ a b → Curved h a b → Icc a b ⊆ off J → Icc a b ⊆ Icc 0 1 →
        (law h).real (Icc a b) ≤ 1 / 2 → SameCell h J n a b (B * root n φ T κ) := by
  obtain ⟨B, hB, H⟩ := cell_cases hC hK₀
  refine ⟨B + (√(24 * C) + 4), by positivity, fun n h K J φ T κ a b hT hh hc hcv hJ hD hP => ?_⟩
  have hr := root_nonneg (n := n) (κ := κ) (mul_pos hc.pos hc.T_pos).le
  by_cases hZ : IsZone h φ (slo n φ T κ) a b ∧ K₀ ≤ units n φ (slo n φ T κ) a b
  · have k := one_le_root hT.pos hc hZ.1 (hK₀.trans hZ.2)
    refine (zone_twin hT hh hZ.1 hcv hJ hP hZ.2 (by positivity) (fuzz_sq hT.pos hc hC)).mono ?_
    nlinarith
  · refine ⟨fun _ => 0, @measurable_const _ _ _ (countField _) _, fun g hg => ?_⟩
    have e := eqOn hg hJ
    rcases H g (Icc 0 1) n hg.density hT.pos (hT.cover g hg.density) φ T κ a b (cell_congr hc e)
      (by rwa [real_eq measurableSet_Icc e]) hD with h1 | h1
    · obtain ⟨E, h2, h3⟩ := h1.mono (r' := (B + (√(24 * C) + 4)) * root n φ T κ) (by
        gcongr; exact le_add_of_nonneg_right (by positivity))
      refine ⟨E, h2, h3.mono fun X hX s hs => ?_⟩
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hX s hs
    · exact absurd ⟨zone_congr h1.1 e.symm, h1.2⟩ hZ

/-- **A thin arm.** -/
theorem arm_same (hC : 0 ≤ C) (hK₀ : 1 ≤ K₀) : ∃ B : ℝ, 0 < B ∧
    ∀ (n : ℕ) (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ) (e : End) (j : ℤ) (Λ : ℝ), Tools n C K₀ →
      Density h → IsDomain h (Icc 0 1) → Thin h e j Λ → arm e j ⊆ off J →
        Same h J n (arm e j) (B * Λ * √n) := by
  obtain ⟨B, hB, H⟩ := cell_twin hC hK₀
  obtain ⟨C', hC', hdiv⟩ := division
  refine ⟨1 + B * C', by positivity, fun n h K J e j Λ hT hh hD hA hJ => ?_⟩
  have hΛ := (peak_pos hA).le
  obtain ⟨S, a, b, φ, T, κ, V, d⟩ := hdiv h _ e j Λ n hh hD hA hT.pos
  have hr {c} (hc : c ∈ S) : 0 ≤ B * root n (φ c) (T c) (κ c) :=
    mul_nonneg hB.le (root_nonneg (mul_pos (d.cell c hc).pos (d.cell c hc).T_pos).le)
  have hAm : MeasurableSet (arm e j) := (ordConnected_arm e j).measurableSet
  have hsum : ∑ c ∈ S, B * root n (φ c) (T c) (κ c) ≤ B * (C' * Λ * √n) := by
    rw [← Finset.mul_sum]; gcongr; exact d.sum_root
  have hV (g) (hg : Twin h J g) :
      Err (samples g n) (fun X => (obs X (V ∩ arm e j) : ℝ)) (Λ * √n) := by
    refine err_obs hh hg.density (d.meas.inter hAm) (eqOn hg (inter_subset_right.trans hJ))
      ⟨Zone.Parts.obs_memLp hh (d.meas.inter hAm), le_trans ?_ d.rest.2⟩
    refine eLpNorm_mono_real
      (Zone.Parts.measurable_obs (d.meas.inter hAm)).aestronglyMeasurable fun X => ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
    classical
    unfold obs
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  have hcov (g) (hg : Twin h J g) : ∀ᵐ X ∂samples g n, ∀ k, X k ∈ arm e j →
      X k ∈ V ∩ arm e j ∨ ∃ c ∈ S, X k ∈ Ioo (a c) (b c) := by
    have hN : MeasurableSet (arm e j \ (V ∪ ⋃ c ∈ S, Ioo (a c) (b c))) :=
      hAm.diff (d.meas.union (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo))
    have k := ae_obs hh hg.density hT.pos hN (eqOn hg (sdiff_subset.trans hJ))
      (d.cover.mono fun X hX i hi => hi.2 ((hX i hi.1).imp id fun ⟨c, h1, h2⟩ =>
        mem_iUnion₂.2 ⟨c, h1, h2⟩))
    refine k.mono fun X hX i hi => ?_
    have h1 : X i ∈ V ∪ ⋃ c ∈ S, Ioo (a c) (b c) := by
      by_contra h1
      exact hX i ⟨hi, h1⟩
    exact h1.imp (fun h2 => ⟨h2, hi⟩) fun h2 => by
      obtain ⟨c, h3, h4⟩ := mem_iUnion₂.1 h2
      exact ⟨c, h3, h4⟩
  obtain ⟨Y, y1, y2⟩ := sum_same (ordConnected_arm e j) d.arm d.disj (fun c hc => hr hc)
    (show 0 ≤ Λ * √n by positivity) (fun c hc => H n h K J _ _ _ _ _ hT hh (d.cell c hc)
      (Agree.thin_curved hA (d.cell c hc).lt (d.arm c hc)) ((d.arm c hc).trans hJ) (d.dom c hc)
      (d.half c hc)) hV hcov
  refine ⟨Y, y1, fun g hg => (y2 g hg).imp fun E hE => ⟨hE.1.mono ?_, hE.2⟩⟩
  calc _ ≤ Λ * √n + B * (C' * Λ * √n) := by gcongr
    _ = _ := by ring

end TwoNormal.Out
