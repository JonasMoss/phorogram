module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith

/-! # The deterministic step of cross-validation

`selection_bound` compares the selected candidate with a fixed one when scores and losses are
both close to the fixed risk table. `selection_sum` supplies the closeness from a sum of
scaled squared errors. `exists_argmin` chooses a measurable minimizing index. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

/-- The deterministic comparison. L h is the realized loss of the selected index h. -/
theorem selection_bound {ι : Type*} {S L M : ι → ℝ} {η U : ℝ} {h k : ι}
    (hmin : S h ≤ S k) (hk : 0 ≤ M k) (hη : 0 ≤ η)
    (hs : ∀ j, |S j - M j| ≤ (M j + η) / 4 + U)
    (hl : ∀ j, |L j - M j| ≤ (M j + η) / 4 + U) :
    L h + M h ≤ 4 * M k + 2 * η + 7 * U := by
  linarith [(abs_le.mp (hs h)).1, (abs_le.mp (hs k)).2, (abs_le.mp (hl h)).2]

/-- Completing the square: |a| ≤ m/4 + a²/m. -/
theorem abs_le_quarter {a m : ℝ} (hm : 0 < m) : |a| ≤ m / 4 + a ^ 2 / m := by
  have h : m / 4 + a ^ 2 / m - |a| = (m / 2 - |a|) ^ 2 / m := by
    rw [← sq_abs a]; field_simp; ring
  have : 0 ≤ (m / 2 - |a|) ^ 2 / m := by positivity
  linarith

/-- The sum of the scaled squared errors of scores and losses. -/
def errSum {ι : Type*} [Fintype ι] (S L M : ι → ℝ) (η : ℝ) : ℝ :=
  ∑ j, ((S j - M j) ^ 2 + (L j - M j) ^ 2) / (M j + η)

/-- One sum bounds every error, also where the risk is zero. -/
theorem err_le {ι : Type*} [Fintype ι] {S L M : ι → ℝ} {η : ℝ} (hη : 0 < η)
    (hM : ∀ j, 0 ≤ M j) (j : ι) :
    |S j - M j| ≤ (M j + η) / 4 + errSum S L M η ∧
      |L j - M j| ≤ (M j + η) / 4 + errSum S L M η := by
  have hp (i : ι) : 0 < M i + η := by linarith [hM i]
  have h1 : ((S j - M j) ^ 2 + (L j - M j) ^ 2) / (M j + η) ≤ errSum S L M η :=
    Finset.single_le_sum (f := fun i => ((S i - M i) ^ 2 + (L i - M i) ^ 2) / (M i + η))
      (fun i _ => by have := hp i; positivity) (Finset.mem_univ j)
  rw [add_div] at h1
  have h2 : 0 ≤ (S j - M j) ^ 2 / (M j + η) := by have := hp j; positivity
  have h3 : 0 ≤ (L j - M j) ^ 2 / (M j + η) := by have := hp j; positivity
  exact ⟨by linarith [abs_le_quarter (a := S j - M j) (hp j)],
    by linarith [abs_le_quarter (a := L j - M j) (hp j)]⟩

/-- The comparison with the error sum in place of the closeness assumptions. -/
theorem selection_sum {ι : Type*} [Fintype ι] {S L M : ι → ℝ} {η : ℝ} {h k : ι}
    (hmin : S h ≤ S k) (hM : ∀ j, 0 ≤ M j) (hη : 0 < η) :
    L h + M h ≤ 4 * M k + 2 * η + 7 * errSum S L M η :=
  selection_bound hmin (hM k) hη.le (fun j => (err_le hη hM j).1) fun j => (err_le hη hM j).2

/-- Finitely many measurable scores have a measurable minimizing index, the first one in an
enumeration of the index type. -/
theorem exists_argmin {ι Ω : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Ω]
    {S : ι → Ω → ℝ} (hS : ∀ j, Measurable (S j)) :
    ∃ s : Ω → ι, (∀ j, MeasurableSet {ω | s ω = j}) ∧ ∀ ω j, S (s ω) ω ≤ S j ω := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let p (ω : Ω) (m : ℕ) : Prop := ∃ h : m < N, ∀ k, S (e.symm ⟨m, h⟩) ω ≤ S k ω
  have hp (ω : Ω) : ∃ m, p ω m := by
    obtain ⟨i, hi⟩ := Finite.exists_min fun j => S j ω
    exact ⟨e i, (e i).2, by simpa using hi⟩
  have hm (m : ℕ) : MeasurableSet {ω | p ω m} := by
    by_cases h : m < N
    · simp only [p, h, exists_true_left, ofPred_forall]
      exact MeasurableSet.iInter fun k => measurableSet_le (hS _) (hS k)
    · simp [p, h]
  have hf : Measurable fun ω => Nat.find (hp ω) := measurable_find hp hm
  refine ⟨fun ω => e.symm ⟨Nat.find (hp ω), (Nat.find_spec (hp ω)).1⟩, fun j => ?_,
    fun ω j => (Nat.find_spec (hp ω)).2 j⟩
  have : {ω | e.symm ⟨Nat.find (hp ω), (Nat.find_spec (hp ω)).1⟩ = j} =
      (fun ω => Nat.find (hp ω)) ⁻¹' {(e j : ℕ)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Equiv.symm_apply_eq, Fin.ext_iff]
  rw [this]
  exact hf (measurableSet_singleton _)

end OracleCount.GeneralPilot
