module

public import WeakTrend.Hits
public import Count.Mixture
import Mathlib.Tactic

/-! # The numbers of observations in cells of equal probability

`law_counts`: if n independent observations fall into M cells of probability 1/M, the mean of φ of
the list of the M cell counts is n!/M^n times `tot M n φ`. -/

open Finset MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {M n : ℕ}

/-- One more observation in the cell j. -/
def bump : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, c :: l => (c+1) :: l
  | j+1, c :: l => c :: bump j l

/-- The cell counts of the observations with the cells ω. -/
def cnt (ω : Fin n → Fin M) : List ℕ := List.ofFn fun j => (univ.filter fun r => ω r = j).card

theorem bump_ofFn : ∀ {M : ℕ} (g : Fin M → ℕ) (j : Fin M),
    bump j (List.ofFn g) = List.ofFn fun i => g i + if i = j then 1 else 0
  | 0, _, j => j.elim0
  | M+1, g, j => by
    rw [List.ofFn_succ, List.ofFn_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [bump, Fin.succ_ne_zero]
    · simp only [Fin.val_succ, bump]
      rw [bump_ofFn (fun i => g i.succ) j]
      simp [Fin.succ_inj, (Fin.succ_ne_zero _).symm]

theorem cnt_cons (j : Fin M) (ω : Fin n → Fin M) :
    cnt (Fin.cons j ω : Fin (n+1) → Fin M) = bump j (cnt ω) := by
  rw [cnt, cnt, bump_ofFn]
  congr 1; funext i
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, eq_comm (a := j)]
  ring

theorem tot_zero_right (M : ℕ) (φ : List ℕ → ℝ) : tot M 0 φ = φ (List.replicate M 0) := by
  induction M generalizing φ with
  | zero => simp [tot]
  | succ M ih => simp [tot, ih, List.replicate_succ]

/-- One observation more. -/
theorem tot_bump (M n : ℕ) (φ : List ℕ → ℝ) :
    ∑ j ∈ range M, tot M n (fun l => φ (bump j l)) = (n+1) * tot M (n+1) φ := by
  induction M generalizing n φ with
  | zero => simp [tot]
  | succ M ih =>
    rw [sum_range_succ']
    simp only [tot, bump]
    have h1 : ∑ c ∈ range (n+1+1), (c:ℝ) * (1/(c.factorial:ℝ) * tot M (n+1-c) fun l => φ (c :: l)) =
        ∑ c ∈ range (n+1), 1/(c.factorial:ℝ) * tot M (n-c) fun l => φ ((c+1) :: l) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_add_right]
      refine sum_congr rfl fun c _ => ?_
      have : (0:ℝ) < c.factorial := by exact_mod_cast c.factorial_pos
      rw [Nat.factorial_succ]; push_cast; field_simp
    have h2 : ∑ c ∈ range (n+1+1), ((n:ℝ) + 1 - c) *
        (1/(c.factorial:ℝ) * tot M (n+1-c) fun l => φ (c :: l)) =
        ∑ j ∈ range M, ∑ c ∈ range (n+1), 1/(c.factorial:ℝ) *
          tot M (n-c) fun l => φ (c :: bump j l) := by
      rw [sum_range_succ, sum_comm]
      have : ((n:ℝ) + 1 - ((n+1:ℕ):ℝ)) = 0 := by push_cast; ring
      rw [this, zero_mul, add_zero]
      refine sum_congr rfl fun c hc => ?_
      have hc' := mem_range.mp hc
      rw [← mul_sum, ih (n-c) (fun l => φ (c :: l)), show n+1-c = n-c+1 by omega,
        Nat.cast_sub (by omega)]
      ring
    rw [← h1, ← h2, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun c _ => by ring

theorem sum_cnt (M n : ℕ) (φ : List ℕ → ℝ) :
    ∑ ω : Fin n → Fin M, φ (cnt ω) = n.factorial * tot M n φ := by
  induction n generalizing φ with
  | zero =>
    rw [tot_zero_right]
    simp [cnt, List.ofFn_const]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => Fin M).sum_comp, Fintype.sum_prod_type]
    have h1 (j : Fin M) (ω : Fin n → Fin M) :
        φ (cnt (Fin.consEquiv (fun _ : Fin (n+1) => Fin M) (j, ω))) = φ (bump j (cnt ω)) :=
      congrArg φ (cnt_cons j ω)
    simp only [h1]
    have h2 (j : Fin M) : ∑ ω : Fin n → Fin M, φ (bump j (cnt ω)) =
        n.factorial * tot M n fun l => φ (bump j l) := ih fun l => φ (bump j l)
    simp only [h2]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => tot M n fun l => φ (bump j l)), tot_bump,
      Nat.factorial_succ]
    push_cast; ring

/-- **The law of the cell counts.** -/
theorem law_counts {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : ℝ → Fin M} (hκ : Measurable κ)
    (h : ∀ j, μ.real (κ ⁻¹' {j}) = 1/M) (φ : List ℕ → ℝ) :
    ∫ X : Fin n → ℝ, φ (cnt fun r => κ (X r)) ∂iidLaw μ n = n.factorial/(M:ℝ)^n * tot M n φ := by
  have hp : IsProbabilityMeasure (μ.map κ) := ⟨by
    rw [Measure.map_apply hκ .univ]; exact measure_univ⟩
  have h1 : (iidLaw μ n).map (fun X r => κ (X r)) = Measure.pi fun _ : Fin n => μ.map κ :=
    Measure.pi_map_pi (μ := fun _ : Fin n => μ) (f := fun _ => κ) fun _ => hκ.aemeasurable
  have hm : Measurable fun X : Fin n → ℝ => fun r => κ (X r) :=
    Measurable.of_eval fun r => hκ.comp (measurable_pi_apply r)
  have h2 := integral_map (μ := iidLaw μ n) hm.aemeasurable
    (f := fun ω => φ (cnt ω)) (Measurable.of_discrete.aestronglyMeasurable)
  rw [← h2, h1, integral_fintype (.of_finite)]
  have h3 (ω : Fin n → Fin M) : (Measure.pi fun _ : Fin n => μ.map κ).real {ω} = 1/(M:ℝ)^n := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    have h4 (r : Fin n) : ((μ.map κ) {ω r}).toReal = 1/M := by
      rw [Measure.map_apply hκ (measurableSet_singleton _)]; exact h _
    simp only [h4, prod_const, card_univ, Fintype.card_fin, one_div, inv_pow]
  simp only [h3, smul_eq_mul]
  rw [← mul_sum, sum_cnt]; ring

end OracleCount.WeakTrend
