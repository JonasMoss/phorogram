import Survey.PrunedTree
import Survey.ClassBound

/-! `Survey.pruned_tree` applied to the pole (3/5) x^(-2/5) and to ½ + x with the tree that only cuts [0,1], the class
bound applied to the rule, and the axioms. Run with `lake env lean oracle/lean/Survey/PrunedTreeCheck.lean`. -/

open Survey MeasureTheory Set Filter

/-- The tree that cuts [0,1] only. Its bins are [0,½) and [½,1). -/
theorem one_cut {n : ℕ} (hn : 1 ≤ n) : CutTree n {(0,0)} := by
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact ⟨⟨by norm_num, by simpa using Nat.one_le_pow 2 n hn⟩, fun h => absurd rfl h⟩

example : treeBins {(0,0)} = {((0:ℝ), 1/2), (1/2, 1)} := by
  have h : insert ((0:ℕ),(0:ℕ)) (Finset.image leftHalf {(0,0)} ∪ Finset.image rightHalf {(0,0)}) \ {(0,0)} =
      {(1,0), (1,1)} := by decide
  rw [treeBins, h, Finset.image_insert, Finset.image_singleton]
  norm_num [dyad]

/-- A pole, where J is infinite. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∀ n, 1 ≤ n → ∀ T, CutTree n T →
    ∫ X, loss (pole (2/5)) (hist X (B n X)) ∂samples (pole (2/5)) n ≤
      100 * 60000 * (loss (pole (2/5)) (binMeans (pole (2/5)) (treeBins T)) + ∑ i ∈ T, truePrice (pole (2/5)) n i) +
        32 / n^4 * (1 + ∫ x in (0:ℝ)..1, pole (2/5) x^2) := by
  obtain ⟨L, -, h⟩ := pole_in_class (β := 2/5) (α := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, h1, -, -, h4⟩ := pruned_tree le_rfl
  exact ⟨B, h1, fun n hn T hT => (h4 _ h.nonneg h.mass h.square n hn).2 T hT⟩

example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∀ n, 1 ≤ n →
    ∫ X, loss line (hist X (B n X)) ∂samples line n ≤
      100 * 60000 * (loss line (binMeans line (treeBins {(0,0)})) + truePrice line n (0,0)) +
        32 / n^4 * (1 + ∫ x in (0:ℝ)..1, line x^2) := by
  have h2 : MemLp line 2 (volume.restrict (Icc 0 1)) := by
    refine MemLp.of_bound (Continuous.aestronglyMeasurable (by unfold line; fun_prop)) (3/2)
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_of_nonneg (line_density.nonneg x hx), line]; linarith [hx.2]
  obtain ⟨B, h1, -, -, h4⟩ := pruned_tree le_rfl
  refine ⟨B, h1, fun n hn => ?_⟩
  simpa using (h4 _ line_density.nonneg line_density.mass h2 n hn).2 _ (one_cut hn)

/-- The lower bound over a class holds for the pruned tree, as for every estimator. -/
example {α p L b : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 < p) (hL : 0 < L) (hb : b = 1/p - α) (h0 : 0 ≤ b)
    (h1 : b < 1/2) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ f, StepClass α p L f ∧
      ENNReal.ofReal (c * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b)))) ≤
        ENNReal.ofReal (∫ X, loss f (hist X (B n X)) ∂samples f n) := by
  obtain ⟨B, h2, h3, -, h4⟩ := pruned_tree le_rfl
  obtain ⟨c, hc, h⟩ := class_bound hα hα1 hp hL hb h0 h1
  refine ⟨B, h2, c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨f, hf, h5⟩ := hn _ (h3 n)
  refine ⟨f, hf, ?_⟩
  rwa [risk_lintegral hf.square (h4 f hf.nonneg hf.mass hf.square n hn1).1] at h5

#print axioms Survey.pruned_tree
#print axioms Survey.risk_lintegral
