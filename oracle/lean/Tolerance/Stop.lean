module

public import Count.Region
import Mathlib.Tactic

/-! # Stopping windows

The indices 0,1,2,... are read in order. At the first index j with the event A j a window of M
indices is opened, and the search goes on at j+M. If A j is known before j, and if ξ j belongs to
the window and has mean at most one given the past, then the product of ξ over the opened windows
has mean at most one (`stopProd_mean`). For the Poisson process the condition on the mean follows
from independence (`region_mul`). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {Ω : Type*} {A : ℕ → Ω → Prop} {ξ : ℕ → Ω → ℝ≥0∞} {M : ℕ} {ω : Ω}

/-- The windows that are opened in k steps from the index j. -/
def stops (A : ℕ → Ω → Prop) (M : ℕ) : ℕ → ℕ → Ω → Finset ℕ
  | 0, _, _ => ∅
  | k+1, j, ω => if A j ω then insert j (stops A M k (j+M) ω) else stops A M k (j+1) ω

/-- The product over the opened windows. -/
def stopProd (A : ℕ → Ω → Prop) (ξ : ℕ → Ω → ℝ≥0∞) (M : ℕ) : ℕ → ℕ → Ω → ℝ≥0∞
  | 0, _, _ => 1
  | k+1, j, ω => if A j ω then ξ j ω * stopProd A ξ M k (j+M) ω else stopProd A ξ M k (j+1) ω

theorem stops_mem {k j i : ℕ} (h : i ∈ stops A M k j ω) : A i ω ∧ j ≤ i := by
  induction k generalizing j with
  | zero => simp [stops] at h
  | succ k ih =>
    unfold stops at h
    split at h
    · next h1 =>
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨h1, le_rfl⟩
      · have := ih h; exact ⟨this.1, by omega⟩
    · have := ih h; exact ⟨this.1, by omega⟩

theorem stopProd_eq (hM : 0 < M) (k j : ℕ) :
    stopProd A ξ M k j ω = ∏ i ∈ stops A M k j ω, ξ i ω := by
  induction k generalizing j with
  | zero => simp [stopProd, stops]
  | succ k ih =>
    unfold stopProd stops
    split
    · rw [Finset.prod_insert, ih]
      intro h; have := (stops_mem h).2; omega
    · exact ih _

/-- Two windows are disjoint. -/
theorem stops_sep {k j i i' : ℕ} (hi : i ∈ stops A M k j ω) (hi' : i' ∈ stops A M k j ω)
    (h : i < i') : i + M ≤ i' := by
  induction k generalizing j with
  | zero => simp [stops] at hi
  | succ k ih =>
    unfold stops at hi hi'
    split at hi
    · next h1 =>
      rw [ite_eq_left h1] at hi'
      rcases Finset.mem_insert.mp hi with rfl | hi <;>
        rcases Finset.mem_insert.mp hi' with rfl | hi'
      · omega
      · exact (stops_mem hi').2
      · have := (stops_mem hi).2; omega
      · exact ih hi hi'
    · next h1 =>
      rw [ite_eq_right h1] at hi'
      exact ih hi hi'

/-- The windows cover all indices with the event. -/
theorem stops_cover (hM : 0 < M) {k j i : ℕ} (h : A i ω) (h1 : j ≤ i) (h2 : i < j + k) :
    ∃ s ∈ stops A M k j ω, s ≤ i ∧ i < s + M := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    unfold stops
    split
    · next h3 =>
      rcases lt_or_ge i (j+M) with h4 | h4
      · exact ⟨j, Finset.mem_insert_self _ _, h1, h4⟩
      · obtain ⟨s, hs, h5⟩ := ih (j := j+M) h4 (by omega)
        exact ⟨s, Finset.mem_insert_of_mem hs, h5⟩
    · next h3 =>
      have : i ≠ j := fun h5 => h3 (h5 ▸ h)
      exact ih (by omega) (by omega)

theorem stopProd_succ (k j : ℕ) (ω : Ω) : stopProd A ξ M (k+1) j ω =
    if A j ω then ξ j ω * stopProd A ξ M k (j+M) ω else stopProd A ξ M k (j+1) ω := rfl

variable [m0 : MeasurableSpace Ω] {P : Measure Ω} {F : ℕ → MeasurableSpace Ω}

theorem stopProd_meas (hA : ∀ j, MeasurableSet {ω | A j ω}) (hξ : ∀ j, Measurable (ξ j)) :
    ∀ k j, Measurable (stopProd A ξ M k j)
  | 0, _ => measurable_const
  | k+1, j => Measurable.ite (hA j) ((hξ j).mul (stopProd_meas hA hξ k _))
      (stopProd_meas hA hξ k _)

omit m0 in
theorem stopProd_step (k j : ℕ) (Y : Ω → ℝ≥0∞) (ω : Ω) : Y ω * stopProd A ξ M (k+1) j ω =
    {ω | A j ω}.indicator Y ω * ξ j ω * stopProd A ξ M k (j+M) ω +
      {ω | A j ω}ᶜ.indicator Y ω * stopProd A ξ M k (j+1) ω := by
  rw [stopProd_succ]
  by_cases h : A j ω
  · rw [ite_eq_left h, indicator_of_mem (show ω ∈ {ω | A j ω} from h),
      indicator_of_notMem (show ω ∉ {ω | A j ω}ᶜ from fun h' => h' h), zero_mul, add_zero,
      mul_assoc]
  · rw [ite_eq_right h, indicator_of_notMem (show ω ∉ {ω | A j ω} from h),
      indicator_of_mem (show ω ∈ {ω | A j ω}ᶜ from h), zero_mul, zero_mul, zero_add]

/-- **The mean of the product.** -/
theorem stopProd_mean (hF : ∀ i j, i ≤ j → F i ≤ F j) (hF0 : ∀ j, F j ≤ m0)
    (hA : ∀ j, MeasurableSet[F j] {ω | A j ω}) (hξ : ∀ j, Measurable[F (j+M)] (ξ j))
    (hmean : ∀ j (Y : Ω → ℝ≥0∞), Measurable[F j] Y →
      ∫⁻ ω, Y ω * ξ j ω ∂P ≤ ∫⁻ ω, Y ω ∂P) (k j : ℕ) (Y : Ω → ℝ≥0∞) (hY : Measurable[F j] Y) :
    ∫⁻ ω, Y ω * stopProd A ξ M k j ω ∂P ≤ ∫⁻ ω, Y ω ∂P := by
  have hA0 (j) := hF0 j _ (hA j)
  have hξ0 (j) : Measurable (ξ j) := (hξ j).mono (hF0 _) le_rfl
  induction k generalizing j Y with
  | zero => simp [stopProd]
  | succ k ih =>
    obtain ⟨S, hSd⟩ : ∃ S, S = {ω | A j ω} := ⟨_, rfl⟩
    have hS : MeasurableSet[F j] S := hSd ▸ hA j
    have h1 : Measurable[F j] (S.indicator Y) := hY.indicator hS
    have h2 : Measurable[F j] (Sᶜ.indicator Y) := hY.indicator hS.compl
    have m1 : Measurable[F (j+M)] fun ω => S.indicator Y ω * ξ j ω :=
      (h1.mono (hF _ _ (Nat.le_add_right _ _)) le_rfl).mul (hξ j)
    have m2 : Measurable fun ω => S.indicator Y ω * ξ j ω * stopProd A ξ M k (j+M) ω :=
      (m1.mono (hF0 _) le_rfl).mul (stopProd_meas hA0 hξ0 _ _)
    calc ∫⁻ ω, Y ω * stopProd A ξ M (k+1) j ω ∂P
        = ∫⁻ ω, (S.indicator Y ω * ξ j ω * stopProd A ξ M k (j+M) ω +
            Sᶜ.indicator Y ω * stopProd A ξ M k (j+1) ω) ∂P := by
          rw [hSd]; exact lintegral_congr fun ω => stopProd_step k j Y ω
      _ = ∫⁻ ω, S.indicator Y ω * ξ j ω * stopProd A ξ M k (j+M) ω ∂P +
            ∫⁻ ω, Sᶜ.indicator Y ω * stopProd A ξ M k (j+1) ω ∂P := lintegral_add_left m2 _
      _ ≤ ∫⁻ ω, S.indicator Y ω * ξ j ω ∂P + ∫⁻ ω, Sᶜ.indicator Y ω ∂P :=
          add_le_add (ih _ _ m1) (ih _ _ (h2.mono (hF _ _ (Nat.le_succ _)) le_rfl))
      _ ≤ ∫⁻ ω, S.indicator Y ω ∂P + ∫⁻ ω, Sᶜ.indicator Y ω ∂P :=
          add_le_add (hmean j _ h1) le_rfl
      _ = ∫⁻ ω, Y ω ∂P := by
          rw [← lintegral_add_left (h1.mono (hF0 _) le_rfl)]
          exact lintegral_congr fun ω => Set.indicator_self_add_compl_apply S Y ω

theorem region_two (r : ℝ≥0) {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hd : Disjoint S S') :
    Indep (regionField S) (regionField S') (poissonSample uniformTime r) := by
  have hi := region_indep r (A := fun i : Bool => cond i S S') (fun i => by cases i <;> assumption)
    (fun i j hij => by
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hd.symm
      · exact hd
      · exact (hij rfl).elim)
  exact hi.indep (i := true) (j := false) (by decide)

/-- Functions of the observations in two disjoint sets are independent. -/
theorem region_mul (r : ℝ≥0) {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hd : Disjoint S S') {Y Z : Batch → ℝ≥0∞} (hY : Measurable[regionField S] Y)
    (hZ : Measurable[regionField S'] Z) (h1 : ∫⁻ w, Z w ∂poissonSample uniformTime r ≤ 1) :
    ∫⁻ w, Y w * Z w ∂poissonSample uniformTime r ≤ ∫⁻ w, Y w ∂poissonSample uniformTime r := by
  have h2 := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (region_le hS) (region_le hS') (region_two r hS hS' hd) hY hZ
  rw [h2]
  exact mul_le_of_le_one_right' h1

end OracleCount.Tolerance
