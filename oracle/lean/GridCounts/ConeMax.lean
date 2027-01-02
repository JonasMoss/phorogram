module
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# First moment of a discrete running maximum

For the two exterior walks in oracle/notes/ratio-one-general.md, §3,
Lemma 1, item 1. The proof uses only independence of each increment from
the preceding maximum. No uniform bound on the jumps is needed.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} {W : ℕ → Ω → ℝ} {n : ℕ}

def walkMax (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ i : Fin (n+1), W i ω

theorem walkMax_zero (W : ℕ → Ω → ℝ) : walkMax W 0 = W 0 := by
  ext ω
  simp [walkMax]

theorem walkMax_succ (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkMax W (n+1) ω = max (walkMax W n ω) (W (n+1) ω) := by
  unfold walkMax
  refine le_antisymm (ciSup_le fun i => ?_) (max_le (ciSup_le fun i => ?_) ?_)
  · by_cases hi : i.val < n+1
    · exact le_max_of_le_left (le_ciSup_of_le (finite_range _).bddAbove ⟨i.val, hi⟩ le_rfl)
    · rw [show i.val = n+1 by omega]
      exact le_max_right _ _
  · exact le_ciSup_of_le (finite_range _).bddAbove i.castSucc le_rfl
  · exact le_ciSup_of_le (finite_range _).bddAbove (Fin.last (n+1)) le_rfl

private theorem gains_le (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    2 * (∑ i ∈ Finset.range n, walkMax W i ω * (W (i+1) ω - W i ω)) ≤
      2 * walkMax W n ω * W n ω - (walkMax W n ω)^2 := by
  induction n with
  | zero =>
      rw [walkMax_zero, Finset.sum_range_zero]
      nlinarith [sq_nonneg (W 0 ω)]
  | succ n ih =>
      rw [Finset.sum_range_succ, walkMax_succ]
      rcases le_total (walkMax W n ω) (W (n+1) ω) with h|h
      · rw [max_eq_right h]
        linarith only [ih, sq_nonneg (walkMax W n ω - W (n+1) ω)]
      · rw [max_eq_left h]
        linarith only [ih]

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem integrable_walkMax (h : ∀ i ≤ n, Integrable (W i) P) :
    Integrable (walkMax W n) P := by
  induction n with
  | zero => rw [walkMax_zero]; exact h _ le_rfl
  | succ n ih =>
      rw [show walkMax W (n+1) = walkMax W n ⊔ W (n+1) from funext (walkMax_succ W n)]
      exact (ih (fun i hi => h i (Nat.le_succ_of_le hi))).sup (h _ le_rfl)

/-- The expected maximum is bounded by twice the terminal root mean
square. The proof integrates a linear bound on the maximum so that only
first moments of the earlier positions are needed as hypotheses. -/
theorem mean_max_le [IsProbabilityMeasure P] {B : ℝ}
    (hint : ∀ i ≤ n, Integrable (W i) P)
    (indep : ∀ i < n, IndepFun (walkMax W i) (fun ω => W (i+1) ω - W i ω) P)
    (cen : ∀ i < n, (∫ ω, W (i+1) ω - W i ω ∂P) = 0)
    (hsq : Integrable (fun ω => W n ω ^ 2) P)
    (hb : (∫ ω, W n ω ^ 2 ∂P) ≤ B) :
    (∫ ω, walkMax W n ω ∂P) ≤ 2 * √B := by
  let G (i : ℕ) (ω : Ω) := walkMax W i ω * (W (i+1) ω - W i ω)
  have hm (i : ℕ) (hi : i ≤ n) : Integrable (walkMax W i) P :=
    integrable_walkMax fun j hj => hint j (hj.trans hi)
  have hd (i : ℕ) (hi : i < n) : Integrable (fun ω => W (i+1) ω - W i ω) P :=
    (hint _ hi).sub (hint _ hi.le)
  have hg (i : ℕ) (hi : i ∈ Finset.range n) : Integrable (G i) P := by
    have hi' := Finset.mem_range.mp hi
    exact (indep i hi').integrable_mul (hm i hi'.le) (hd i hi')
  have eg : (∫ ω, ∑ i ∈ Finset.range n, G i ω ∂P) = 0 := by
    rw [integral_finsetSum _ hg]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold G
    rw [(indep i hi').integral_fun_mul_eq_mul_integral (hm i hi'.le).1
      (hd i hi').1, cen i hi', mul_zero]
  let a := ∫ ω, walkMax W n ω ∂P
  have upper (ω : Ω) :
      2*a * walkMax W n ω ≤
      a^2 + 4 * W n ω^2 - 4 * ∑ i ∈ Finset.range n, G i ω := by
    unfold G
    linarith only [gains_le W n ω, sq_nonneg (a - walkMax W n ω),
      sq_nonneg (walkMax W n ω - 2 * W n ω)]
  have h := integral_mono ((hm n le_rfl).const_mul (2*a))
    (((integrable_const (μ := P) (a^2)).add (hsq.const_mul 4)).sub
      ((integrable_finsetSum _ hg).const_mul 4)) upper
  erw [integral_const_mul, integral_sub
    ((integrable_const (a^2)).add (hsq.const_mul 4)) ((integrable_finsetSum _ hg).const_mul 4),
    integral_const_mul, eg, integral_add (integrable_const (a^2)) (hsq.const_mul 4),
    integral_const, probReal_univ, one_smul, integral_const_mul] at h
  have h₂ : a^2 ≤ 4 * B := by unfold a at *; linarith only [h, hb]
  have hB : 0 ≤ B := by linarith only [h₂, sq_nonneg a]
  change a ≤ _
  nlinarith only [h₂, sq_sqrt hB, sqrt_nonneg B]

/-- A walk with independent increments satisfies exactly the independence
condition used in the maximal bound. This also works for non-identical laws. -/
theorem indep_walkMax_inc (start : ∀ ω, W 0 ω = 0)
    (hint : ∀ i, Integrable (W i) P)
    (indep : iIndepFun (fun i ω => W (i+1) ω - W i ω) P) (i : ℕ) :
    IndepFun (walkMax W i) (fun ω => W (i+1) ω - W i ω) P := by
  let D (j : ℕ) (ω : Ω) := W (j+1) ω - W j ω
  let reconstruct (j : ℕ) (y : ↥(Finset.range i) → ℝ) :=
    if h : j < i then y ⟨j, Finset.mem_range.mpr h⟩ else 0
  let M (y : ↥(Finset.range i) → ℝ) :=
    ⨆ k : Fin (i+1), ∑ j ∈ Finset.range k.val, reconstruct j y
  have hM : Measurable M := by
    apply Measurable.iSup
    intro k
    apply Finset.measurable_fun_sum
    intro j hj
    have h : j < i := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ k.isLt)
    simp only [reconstruct, dite_eq_left h]
    exact measurable_pi_apply _
  have hs : Disjoint (Finset.range i) {i} :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have h := (indep.indepFun_finset₀ _ _ hs (fun j =>
    ((hint (j+1)).sub (hint j)).aemeasurable)).comp hM
      (measurable_pi_apply (⟨i, by simp⟩ : ↥({i} : Finset ℕ)))
  have he : M ∘ (fun ω (j : ↥(Finset.range i)) => D j ω) = walkMax W i := by
    funext ω
    unfold walkMax M
    simp only [Function.comp_apply]
    apply iSup_congr
    intro k
    calc
      _ = ∑ j ∈ Finset.range k.val, D j ω := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j < i := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ k.isLt)
        simp [reconstruct, hji]
      _ = W k ω := by
        unfold D
        rw [Finset.sum_range_sub (fun j => W j ω), start, sub_zero]
  rw [← he]
  exact h

theorem mean_max_le_of_iIndepFun [IsProbabilityMeasure P] {B : ℝ}
    (start : ∀ ω, W 0 ω = 0) (hint : ∀ i, Integrable (W i) P)
    (indep : iIndepFun (fun i ω => W (i+1) ω - W i ω) P)
    (cen : ∀ i < n, (∫ ω, W (i+1) ω - W i ω ∂P) = 0)
    (hsq : Integrable (fun ω => W n ω ^ 2) P)
    (hb : (∫ ω, W n ω ^ 2 ∂P) ≤ B) :
    (∫ ω, walkMax W n ω ∂P) ≤ 2 * √B :=
  mean_max_le (fun i _ => hint i)
    (fun i _ => indep_walkMax_inc start hint indep i) cen hsq hb

end OracleCount.GridCone
