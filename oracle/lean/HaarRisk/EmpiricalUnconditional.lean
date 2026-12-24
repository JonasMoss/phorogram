module
public import HaarRisk.EmpiricalGap
public import HaarRisk.PaperKmt

/-! The empirical mean risk of the recursive split oracle, without hypotheses on couplings.
The factor n^(2/3) is already part of empiricalRisk. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk

variable {S : Finset ℝ}

/-- One continuous profile per dictionary gives the mean oracle risk of every fixed density. -/
theorem empirical_profile (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ s ∈ AddSubgroup.closure (logSteps S),
      Function.Periodic P s) ∧ ∀ f, H1Density f →
      Tendsto (fun n => empiricalRisk S f n - phaseIntegral P f (widthScale n))
        atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_uniformKMT
  exact h.empirical_profile hC hc hne hs

/-- If the split scales are dense, the risk has a limit with one constant for all densities. -/
theorem empirical_dense_limit (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hd : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f, H1Density f → Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_uniformKMT
  exact h.empirical_dense_limit hC hc hne hs hd

/-- One asymmetric rational fraction suffices. -/
theorem empirical_rational_limit (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {i j : ℕ} (hi : 0 < i)
    (hj : 0 < j) (hcop : Nat.Coprime i j) (hne : i ≠ j) (hp : (i:ℝ)/(i+j:ℝ) ∈ S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f, H1Density f → Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_uniformKMT
  exact h.empirical_rational_limit hC hc hs hi hj hcop hne hp

/-- The limit exceeds the constant of the free oracle by an amount depending only on the
number of split fractions. -/
theorem empirical_shared_gap :
    ∃ κ : ℝ, 0 < κ ∧ ∀ S : Finset ℝ, S.Nonempty → (∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) →
      Dense (AddSubgroup.closure (logSteps S) : Set ℝ) →
      ∃ L : ℝ, sharpC + κ/((S.card:ℝ)+1)^10 ≤ L ∧ ∀ f, H1Density f →
        Tendsto (gaussianRisk S f) atTop (𝓝 (L * J f)) ∧
        Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_uniformKMT
  exact h.shared_gap hC hc

/-- Splitting at 40% only: every density has the limit, with a constant above the optimum. -/
theorem empirical_two_fifths :
    ∃ L : ℝ, sharpC < L ∧ ∀ f, H1Density f →
      Tendsto (empiricalRisk {2/5} f) atTop (𝓝 (L * J f)) := by
  obtain ⟨κ,hκ,h⟩ := empirical_shared_gap
  have hs : ∀ p ∈ ({2/5} : Finset ℝ), p ∈ Ioo (0:ℝ) 1 := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    constructor <;> norm_num
  have hd := rational_dense (S := {2/5}) (i := 2) (j := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L,hL,hl⟩ := h _ (Finset.singleton_nonempty _) hs hd
  exact ⟨L,(lt_add_of_pos_right _ (by positivity)).trans_le hL,fun f hf => (hl f hf).2⟩

/-- Splits at 40% and 60%. -/
theorem empirical_forty_sixty :
    ∃ L : ℝ, sharpC < L ∧ ∀ f, H1Density f →
      Tendsto (empiricalRisk {2/5,3/5} f) atTop (𝓝 (L * J f)) := by
  obtain ⟨κ,hκ,h⟩ := empirical_shared_gap
  have hs : ∀ p ∈ ({2/5,3/5} : Finset ℝ), p ∈ Ioo (0:ℝ) 1 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · constructor <;> norm_num
    rw [Finset.mem_singleton.mp hp]
    constructor <;> norm_num
  have hd := rational_dense (S := {2/5,3/5}) (i := 2) (j := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L,hL,hl⟩ := h _ (Finset.insert_nonempty _ _) hs hd
  exact ⟨L,(lt_add_of_pos_right _ (by positivity)).trans_le hL,fun f hf => (hl f hf).2⟩

/-- Midpoint splits keep the profile. Whether it is constant is a separate question. -/
theorem empirical_midpoint :
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ s ∈ AddSubgroup.closure (logSteps {1/2}),
      Function.Periodic P s) ∧ ∀ f, H1Density f →
      Tendsto (fun n => empiricalRisk {1/2} f n - phaseIntegral P f (widthScale n))
        atTop (𝓝 0) :=
  empirical_profile (Finset.singleton_nonempty _) fun p hp => by
    rw [Finset.mem_singleton.mp hp]
    constructor <;> norm_num

end OracleCount.HaarRisk
