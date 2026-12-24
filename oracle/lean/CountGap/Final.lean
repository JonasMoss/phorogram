module

public import CountGap.Family
public import CountGap.Split
import Mathlib.Tactic

/-! # The counting bound and the price of q split fractions -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open GeneralPilot SharpRisk HaarRisk Information

theorem exists_meshGap : ∃ κ K : ℝ, 0 < κ ∧ MeshGap κ K := mesh_family

/-- **The counting bound.** X is a Brownian motion on [0,h]. T is a family of partitions of [0,h],
fixed in advance, given by their inner knots, with at most A^N members with N knots. The least cost
over the family has mean at least (C + κ/A²) h - K, with absolute constants κ > 0 and K. Here C h is
the leading term for the least cost over all partitions. -/
theorem counting_bound : ∃ κ K : ℝ, 0 < κ ∧
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : ℝ → Ω → ℝ} {V : ℝ → ℝ} {A h : ℝ} {T : ι → List ℝ} [Nonempty ι],
      GaussianClock μ X V → (∀ t ∈ Icc 0 h, V t = t) → 1 ≤ h → 1 ≤ A →
      (∀ i, (T i).Pairwise (· < ·)) → (∀ i, ∀ t ∈ T i, t ∈ Ioo 0 h) →
      (∀ (s : Finset ι) (N : ℕ), ((s.filter fun i => (T i).length = N).card : ℝ) ≤ A^N) →
      (sharpC + κ/A^2) * h - K ≤ ∫ ω, ⨅ i, listCost (X · ω) h 0 (T i) ∂μ := by
  obtain ⟨κ, K, hκ, hm⟩ := exists_meshGap
  refine ⟨κ, K, hκ, fun {Ω ι} _ {μ} _ {X V A h T} _ hX hV hh hA hs hT hc => ?_⟩
  -- the count makes the family countable
  have hf (N : ℕ) : {i | (T i).length = N}.Finite := by
    by_contra hi
    obtain ⟨n, hn⟩ := exists_nat_gt (A^N)
    obtain ⟨s, hs1, hs2⟩ := Set.Infinite.exists_subset_card_eq hi n
    have h1 := hc s N
    rw [Finset.filter_true_of_mem (p := fun i => (T i).length = N) fun i h => hs1 h, hs2] at h1
    linarith
  have : Countable ι := by
    rw [← Set.countable_univ_iff,
      show (univ : Set ι) = ⋃ N, {i | (T i).length = N} by ext; simp]
    exact countable_iUnion fun N => (hf N).countable
  exact family_gap hm hX hV hh hA hs hT hc

/-- **The price of q fractions.** The recursive oracle may split each interval at one of q fixed
fractions S. If the scales are dense, its risk has a limit constant for every density in H¹, and it
exceeds the constant of the free oracle by at least κ/q². -/
theorem fraction_price : ∃ κ : ℝ, 0 < κ ∧ ∀ S : Finset ℝ, S.Nonempty → (∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) →
    Dense (AddSubgroup.closure (logSteps S) : Set ℝ) →
    ∃ L : ℝ, sharpC + κ/(S.card:ℝ)^2 ≤ L ∧ ∀ f, H1Density f →
      Tendsto (gaussianRisk S f) atTop (𝓝 (L * J f)) ∧
      Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
  obtain ⟨κ, K, hκ, hm⟩ := exists_meshGap
  exact ⟨κ/16, by positivity, fun S hS hs hd => dense_gap hm hS hs hd⟩

/-- The same for every menu. The limit constant is replaced by a continuous profile P, which gives
the risk at every sample size, and P is at least C + κ/q² everywhere. -/
theorem fraction_profile : ∃ κ : ℝ, 0 < κ ∧ ∀ S : Finset ℝ, S.Nonempty →
    (∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) →
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ s ∈ AddSubgroup.closure (logSteps S), Function.Periodic P s) ∧
      (∀ x, sharpC + κ/(S.card:ℝ)^2 ≤ P x) ∧ ∀ f, H1Density f →
      Tendsto (fun n => empiricalRisk S f n - phaseIntegral P f (widthScale n)) atTop (𝓝 0) := by
  obtain ⟨κ, K, hκ, hm⟩ := exists_meshGap
  exact ⟨κ/16, by positivity, fun S hS hs => CountGap.profile_gap hm hS hs⟩

/-- For every menu of q fractions and every density in H¹ the lower limit of the scaled risk is at
least (C + κ/q²) ∫ (f|f'|)^{2/3}. -/
theorem fraction_liminf : ∃ κ : ℝ, 0 < κ ∧ ∀ S : Finset ℝ, S.Nonempty →
    (∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) → ∀ f, H1Density f → ∀ η : ℝ, 0 < η →
    ∀ᶠ n in atTop, (sharpC + κ/(S.card:ℝ)^2) * J f - η ≤ empiricalRisk S f n := by
  obtain ⟨κ, K, hκ, hm⟩ := exists_meshGap
  exact ⟨κ/16, by positivity, fun S hS hs f hf η hη => empirical_gap hm hS hs hf hη⟩

end OracleCount.CountGap
