import Greedy.BlockLimit

/-!
# Greedy splitting against local lines

Cut [0,1] into M equal blocks and take a line in each, which may depend on the sample. In each block, grow
greedy trees against its line from the starts j in a list js. Pool all cuts and the ends of the blocks. If the
starts have many odd parts, the blocks are wide compared with n^(-1/3) and the lines are close to f, then
the pool contains a histogram that is nearly as good as the best one (`local_lines_uniform`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount GreedyStuck
open OracleCount.GeneralPilot (sampleLaw oracleLoss)
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

/-- In block i the rule for each start in js is greedy against the line of the block. -/
def LineGreedy (M : ℕ) (js : List ℕ) (a β : ℕ → ℝ) (X : List ℝ) (pick : ℕ → ℕ → Rule X) : Prop :=
  ∀ i < M, ∀ j ∈ js, Greedy (lineAt (a i) (β i)) (pick i j)

/-- All greedy cuts of all blocks, and the ends of the blocks. -/
def blockPool (M : ℕ) (js : List ℕ) {X : List ℝ} (pick : ℕ → ℕ → Rule X) : Set (Cut X) :=
  {c | ∃ i < M, (∃ j ∈ js, c ∈ treeOn (pick i j) (lo M i) (lo M (i+1)) j) ∨ c = cutAt X (lo M i)}

/-- The squared distance on [0,1] between f and the lines. -/
def lineErr (f : ℝ → ℝ) (M : ℕ) (a β : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range M, ∫ x in lo M i..lo M (i+1), (f x - lineAt (a i) (β i) x)^2

variable {f g : ℝ → ℝ} {n : ℕ}

theorem piece_err_nonneg {M : ℕ} (hM : 0 < M) (f : ℝ → ℝ) (a β : ℝ) (i : ℕ) :
    0 ≤ ∫ x in lo M i..lo M (i+1), (f x - lineAt a β x)^2 :=
  intervalIntegral.integral_nonneg (lo_lt hM i).le fun x _ => sq_nonneg _

/-- Partitions of the blocks give a partition of [0,1]. -/
theorem join_blocks (hf : Continuous f) {M : ℕ} (hM : 0 < M) {js : List ℕ} {X : List ℝ} {pick : ℕ → ℕ → Rule X}
    {S : Set (Cut X)} (hS : blockPool M js pick ⊆ S) {c : ℕ → ℝ}
    (h : ∀ i < M, ∀ p q : Cut X, p.x = lo M i → q.x = lo M (i+1) → Piece f S p q (c i)) :
    poolLoss f S ≤ ∑ i ∈ Finset.range M, c i := by
  have hend : ∀ i, i < M → cutAt X (lo M i) ∈ S := fun i hi => hS ⟨i, hi, Or.inr rfl⟩
  have key : ∀ k, k + 1 ≤ M → ∀ q : Cut X, q.x = lo M (k+1) → Piece f S (left X) q (∑ i ∈ Finset.range (k+1), c i) := by
    intro k
    induction k with
    | zero =>
      intro hk q hq
      rw [Finset.sum_range_one]
      exact h 0 hk _ q (lo_zero M).symm hq
    | succ k ih =>
      intro hk q hq
      rw [Finset.sum_range_succ]
      exact (ih (by omega) (cutAt X (lo M (k+1))) rfl).append hf (hend _ (by omega)) (h (k+1) hk _ q rfl hq)
  obtain ⟨k, rfl⟩ : ∃ k, M = k+1 := ⟨M-1, by omega⟩
  obtain ⟨cs, h1, h2, h3⟩ := key k le_rfl (right X) (lo_end hM).symm
  exact (poolLoss_le h1 h2).trans h3

/-- The error in one block is an integrable function of the sample if the total error is. -/
theorem piece_int (hf : Continuous f) {μ : Measure (Fin n → ℝ)} {M : ℕ} (hM : 0 < M) {a β : ℕ → (Fin n → ℝ) → ℝ}
    (ha : ∀ i, Measurable (a i)) (hβ : ∀ i, Measurable (β i))
    (hi : Integrable (fun X => lineErr f M (fun i => a i X) (fun i => β i X)) μ) {i : ℕ} (hiM : i < M) :
    Integrable (fun X => ∫ x in lo M i..lo M (i+1), (f x - lineAt (a i X) (β i X) x)^2) μ := by
  have hc : Continuous fun p : ℝ × ℝ => ∫ x in lo M i..lo M (i+1), (f x - lineAt p.1 p.2 x)^2 := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    unfold lineAt; fun_prop
  refine hi.mono' (hc.measurable.comp ((ha i).prodMk (hβ i))).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (piece_err_nonneg hM _ _ _ _)]
  exact Finset.single_le_sum (f := fun i => ∫ x in lo M i..lo M (i+1), (f x - lineAt (a i X) (β i X) x)^2)
    (fun i _ => piece_err_nonneg hM _ _ _ _) (Finset.mem_range.mpr hiM)

/-- The weights of the blocks where the line or the chord is not close to f. -/
theorem weights (hD : Dens f g) {M : ℕ} (hn : 0 < n) (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ) {a β : ℕ → (Fin n → ℝ) → ℝ}
    (ha : ∀ i, Measurable (a i)) (hβ : ∀ i, Measurable (β i))
    (hi : Integrable (fun X => lineErr f M (fun i => a i X) (fun i => β i X)) (iidLaw (densLaw f) n)) :
    ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ i < M,
      (iidLaw (densLaw f) n).real {X | ¬Close f (lo M i) (lo M (i+1)) (τ/n) (a i X) (β i X)} ≤ p i ∧
      ((lo M (i+1)-lo M i)^2*(∫ x in lo M i..lo M (i+1), (g x - chord f (lo M i) (lo M (i+1)))^2) ≤ τ/n ∨ p i = 1)) ∧
      ∑ i ∈ Finset.range M, p i ≤ n/τ*(1/(M:ℝ)^2*(∑ i ∈ Finset.range M,
        ∫ x in lo M i..lo M (i+1), (g x - chord f (lo M i) (lo M (i+1)))^2) +
        ∫ X, lineErr f M (fun i => a i X) (fun i => β i X) ∂iidLaw (densLaw f) n) := by
  classical
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set e : ℕ → ℝ := fun i => ∫ x in lo M i..lo M (i+1), (g x - chord f (lo M i) (lo M (i+1)))^2 with he
  have he0 : ∀ i, 0 ≤ e i := fun i => intervalIntegral.integral_nonneg (lo_lt hM i).le fun x _ => sq_nonneg _
  refine ⟨fun i => if (lo M (i+1)-lo M i)^2*e i ≤ τ/n then
    (iidLaw (densLaw f) n).real {X | ¬Close f (lo M i) (lo M (i+1)) (τ/n) (a i X) (β i X)} else 1, ?_, ?_, ?_⟩
  · intro i; dsimp only; split
    · exact ⟨measureReal_nonneg, measureReal_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · intro i _; dsimp only; split
    · next h => exact ⟨le_rfl, Or.inl h⟩
    · exact ⟨measureReal_le_one, Or.inr rfl⟩
  · have hint := fun i hiM => piece_int hD.cont hM ha hβ hi (i := i) hiM
    have h1 : ∀ i ∈ Finset.range M, (if (lo M (i+1)-lo M i)^2*e i ≤ τ/n then
        (iidLaw (densLaw f) n).real {X | ¬Close f (lo M i) (lo M (i+1)) (τ/n) (a i X) (β i X)} else 1) ≤
        n/τ*(1/(M:ℝ)^2*e i + ∫ X, (∫ x in lo M i..lo M (i+1), (f x - lineAt (a i X) (β i X) x)^2) ∂iidLaw (densLaw f) n) := by
      intro i hir
      have hI0 : 0 ≤ ∫ X, (∫ x in lo M i..lo M (i+1), (f x - lineAt (a i X) (β i X) x)^2) ∂iidLaw (densLaw f) n :=
        integral_nonneg fun X => piece_err_nonneg hM _ _ _ _
      have h0 := he0 i
      split
      · have h2 := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n)
          (Eventually.of_forall fun X => piece_err_nonneg hM f (a i X) (β i X) i) (hint i (Finset.mem_range.mp hir)) (τ/n)
        have h3 : (iidLaw (densLaw f) n).real {X | ¬Close f (lo M i) (lo M (i+1)) (τ/n) (a i X) (β i X)} ≤
            (iidLaw (densLaw f) n).real {X | τ/n ≤ ∫ x in lo M i..lo M (i+1), (f x - lineAt (a i X) (β i X) x)^2} :=
          measureReal_mono fun X hX => (not_le.mp hX).le
        have h4 := (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ τ/n)).trans h2
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ n/τ)
        rw [← mul_assoc, show n/τ*(τ/n) = 1 by field_simp, one_mul] at h5
        refine h5.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
      · next h =>
        rw [lo_width hM, not_le] at h
        have h2 : τ/n ≤ 1/(M:ℝ)^2*e i := by rw [div_pow, one_pow] at h; exact h.le
        calc (1:ℝ) = n/τ*(τ/n) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold lineErr
    rw [integral_finsetSum _ fun i hir => hint i (Finset.mem_range.mp hir)]

end GreedyBlock
