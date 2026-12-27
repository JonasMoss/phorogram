module
public import Penalised.FastRefreshSupport
public import Penalised.FastRefreshRetention
import Mathlib.Tactic

/-! A finite sufficient bound for the coarse, retained, missed and discarded groups of the count experiment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshRate
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian RefreshFrame RefreshPilot RefreshSum RefreshPlan RefreshTies PressureGrid RefreshGrid RefreshSupport RefreshRetention
open scoped Classical

variable {m : ℕ} {κ : Type} [Fintype κ] {P : Plan m κ} {L : κ → Limits m}
  {k H r : ℝ} {I : Finset κ}

/-- H is the horizon and k the block length. At most three large
groups per block are needed. Discarded singletons lie outside I. -/
structure Rates (P : Plan m κ) (L : κ → Limits m) (I : Finset κ) (k H r : ℝ) : Prop where
  block : 0 < k
  horizon : 0 < H
  small : 0 < r
  size : I.card * k ≤ 3*H
  tail : rare L ≤ r^2
  cap : ∀ j ∈ I, |(L j).cap| ≤ 1/(H*r)
  budget : ∀ j ∈ I, (joint (Axis m)).real (L j).miss * expected P j ≤ k^2*r^4
  other : ∀ j ∉ I, (L j).cap = 0 ∧ (L j).miss = ∅

theorem prediction_bound (h : Rates P L I k H r) :
    prediction P L ≤ 9*r^2 := by
  have hr := h.small
  have hk := h.block
  have hh := h.horizon
  have h₁ : ∑ j, (L j).cap^2 ≤ I.card * (1/(H*r))^2 := by
    rw [← Finset.sum_subset (Finset.subset_univ I) (fun j _ hj => by
      rw [(h.other j hj).1]; norm_num : ∀ j ∈ Finset.univ, j ∉ I → (L j).cap^2 = 0)]
    refine (Finset.sum_le_sum (s := I) (f := fun j => (L j).cap ^ 2)
      (g := fun _ => (1/(H*r))^2) ?_).trans_eq (by simp)
    intro j hj
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.cap j hj) 2
  have h₂ : ∑ j, (joint (Axis m)).real (L j).miss * expected P j ≤ I.card * (k^2*r^4) := by
    have ho : ∀ j ∈ Finset.univ, j ∉ I →
        (joint (Axis m)).real (L j).miss * expected P j = 0 := by
      intro j _ hj
      rw [(h.other j hj).2]
      simp
    rw [← Finset.sum_subset (Finset.subset_univ I) ho]
    simpa using Finset.sum_le_card_nsmul I _ _ h.budget
  have h₃ : 0 ≤ ∑ j, (joint (Axis m)).real (L j).miss * expected P j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (expected_nonneg ..)
  refine (mul_le_mul h₁ h₂ h₃ (by positivity)).trans ?_
  have ha := pow_le_pow_left₀ (by positivity) h.size 2
  field_simp
  nlinarith

theorem small_corr (h : Rates P L I k H r) {A : Grid m} {R : Rotation m} {t : ℝ}
    (ha : HalfWidth A) (hc : ∀ j, Check A R P L t j) :
    |PressureScore.corr (PressureGrid.rate A) t| ≤ 15*r := by
  have hr := h.small
  have hi := RefreshGrid.bound A R P L t ha (fun j => ⟨_,tests A R P L t (hc j)⟩)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith [h.tail,prediction_bound h]

end OracleCount.Penalised.Extreme.Fast.RefreshRate
