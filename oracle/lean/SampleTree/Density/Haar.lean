import SampleTree.Density.Halves
import SampleTree.Words

/-! # Haar coefficients and swaps, by halves -/

open MeasureTheory Set
noncomputable section
namespace SampleTree

variable {f g a a' c c' : ℝ → ℝ} {t : ℝ}

lemma len_cons (c : Bool) (I : Node) : len (c :: I) = len I / 2 := by rw [len, len, List.length_cons, pow_succ]; ring
lemma len_pos (I : Node) : 0 < len I := by unfold len; positivity
lemma start_mem (I : Node) : 0 ≤ start I ∧ start I + len I ≤ 1 := by
  induction I with
  | nil => norm_num [start, len]
  | cons c I ih => rw [len_cons, start]; cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> constructor <;> linarith

lemma half_integral (c : Bool) (a b : ℝ) : ∫ x in a..b, half c f x =
    2 * ∫ x in ((if c then 1 else 0) + a)/2..((if c then 1 else 0) + b)/2, f x := by
  cases c
  · simp only [half, Bool.false_eq_true, ite_false, zero_add]
    rw [intervalIntegral.integral_comp_div (fun x => f x) two_ne_zero, smul_eq_mul]
  · simp only [half, ite_true]
    have := intervalIntegral.integral_comp_add_div (a := a) (b := b) (fun x => f x) two_ne_zero (1/2)
    rw [show (fun x : ℝ => f ((x+1)/2)) = fun x => f (1/2 + x/2) by funext x; congr 1; ring, this, smul_eq_mul]
    congr 2 <;> ring

/-- The step at I as a difference of two integrals. -/
lemma step_eq (f : ℝ → ℝ) (I : Node) : step I f =
    ((∫ x in start I..start I + len I / 2, f x) - ∫ x in start I + len I / 2..start I + len I, f x) / len I := by
  induction I generalizing f with
  | nil =>
    rw [step, avg_eq, avg_eq, half_integral, half_integral]
    norm_num [start, len]; ring
  | cons c I ih =>
    rw [step, ih, half_integral, half_integral, start, len_cons]
    have := (len_pos I).ne'
    field_simp
    congr 2 <;> ring_nf

lemma haar_eq (f : ℝ → ℝ) (I : Node) : haar f I = Real.sqrt (len I) * step I f := by
  have h := len_pos I
  have h1 := Real.sq_sqrt h.le
  have h2 := (Real.sqrt_pos.2 h).ne'
  rw [haar, step_eq, div_eq_iff h2, mul_right_comm, ← sq, h1]; field_simp

lemma haar_sq (f : ℝ → ℝ) (I : Node) : haar f I ^ 2 = len I * step I f ^ 2 := by
  rw [haar_eq, mul_pow, Real.sq_sqrt (len_pos I).le]

lemma haar_le_iff {I : Node} : |haar f I| ≤ |haar g I| ↔ |step I f| ≤ |step I g| := by
  rw [haar_eq, haar_eq, abs_mul, abs_mul]
  exact mul_le_mul_iff_right₀ (abs_pos.2 (Real.sqrt_pos.2 (len_pos I)).ne')

lemma haar_cons (f : ℝ → ℝ) (c : Bool) (I : Node) : haar f (c :: I) ^ 2 = haar (half c f) I ^ 2 / 2 := by
  rw [haar_sq, haar_sq, len_cons, step]; ring

lemma height_nil (f : ℝ → ℝ) : height f [] = avg f := by simp [height, avg_eq, start, len]
lemma height_cons (f : ℝ → ℝ) (c : Bool) (I : Node) : height f (c :: I) = height (half c f) I := by
  rw [height, height, half_integral, start, len_cons]
  have := (len_pos I).ne'
  field_simp; ring_nf

/-! ### Swaps -/

/-- θ comes from a by finitely many swaps. -/
inductive Swapped (a : ℝ → ℝ) : (ℝ → ℝ) → Prop
  | refl : Swapped a a
  | swap {b : ℝ → ℝ} (I : Node) : Swapped a b → Swapped a (b ∘ swapAt I)

lemma swapAt_meas (I : Node) : Measurable (swapAt I) := by
  unfold swapAt
  exact Measurable.ite (measurableSet_Ico (a := start I) (b := start I + len I / 2)) (by fun_prop)
    (Measurable.ite (measurableSet_Ico (a := start I + len I / 2) (b := start I + len I)) (by fun_prop) measurable_id)

lemma Swapped.meas (h : Swapped a c) (ha : Measurable a) : Measurable c := by
  induction h with
  | refl => exact ha
  | swap I _ ih => exact ih.comp (swapAt_meas I)

lemma Swapped.mem (h : Swapped a c) {B : Set ℝ} (ha : ∀ x, a x ∈ B) (x : ℝ) : c x ∈ B := by
  induction h generalizing x with
  | refl => exact ha x
  | swap I _ ih => exact ih _

lemma Swapped.bd (h : Swapped a c) (ha : Bd a) : Bd c := by
  obtain ⟨m, B, hB⟩ := ha
  exact ⟨h.meas m, B, h.mem (B := {y | |y| ≤ B}) hB⟩

lemma Swapped.comp (h : Swapped a c) (F : ℝ → ℝ) : Swapped (fun x => F (a x)) fun x => F (c x) := by
  induction h with
  | refl => exact .refl
  | swap I _ ih => exact ih.swap I

lemma join_swap_left (I : Node) : join t a c ∘ swapAt (false :: I) = join t (a ∘ swapAt I) c := by
  funext x
  have h := len_pos I
  obtain ⟨h0, h1⟩ := start_mem I
  simp only [Function.comp, swapAt, start, len_cons, Bool.false_eq_true, ite_false, zero_add]
  by_cases c1 : start I ≤ 2*x ∧ 2*x < start I + len I / 2
  · rw [ite_eq_left (t := x + _) ⟨by linarith [c1.1], by linarith [c1.2]⟩, join, join, ite_eq_left ⟨by linarith [c1.1], by linarith [c1.2]⟩,
      ite_eq_left ⟨by linarith [c1.1], by linarith [c1.2]⟩, Function.comp, show swapAt I (2*x) = _ from ite_eq_left c1]
    congr 2; ring
  rw [ite_eq_right (t := x + _) fun h => c1 ⟨by linarith [h.1], by linarith [h.2]⟩]
  by_cases c2 : start I + len I / 2 ≤ 2*x ∧ 2*x < start I + len I
  · rw [ite_eq_left (t := x - _) ⟨by linarith [c2.1], by linarith [c2.2]⟩, join, join, ite_eq_left ⟨by linarith [c2.1], by linarith [c2.2]⟩,
      ite_eq_left ⟨by linarith [c2.1], by linarith [c2.2]⟩, Function.comp,
      show swapAt I (2*x) = _ from (ite_eq_right c1).trans (ite_eq_left c2)]
    congr 2; ring
  rw [ite_eq_right (t := x - _) fun h => c2 ⟨by linarith [h.1], by linarith [h.2]⟩, join, join,
    Function.comp, show swapAt I (2*x) = _ from (ite_eq_right c1).trans (ite_eq_right c2)]

lemma join_swap_right (I : Node) : join t a c ∘ swapAt (true :: I) = join t a (c ∘ swapAt I) := by
  funext x
  have h := len_pos I
  obtain ⟨h0, h1⟩ := start_mem I
  simp only [Function.comp, swapAt, start, len_cons, ite_true]
  by_cases c1 : start I ≤ 2*x-1 ∧ 2*x-1 < start I + len I / 2
  · rw [ite_eq_left (t := x + _) ⟨by linarith [c1.1], by linarith [c1.2]⟩, join, join, ite_eq_right fun h => by linarith [c1.1, h.2],
      ite_eq_left ⟨by linarith [c1.1], by linarith [c1.2]⟩, ite_eq_right fun h => by linarith [c1.1, h.2],
      ite_eq_left ⟨by linarith [c1.1], by linarith [c1.2]⟩, Function.comp, show swapAt I (2*x-1) = _ from ite_eq_left c1]
    congr 2; ring
  rw [ite_eq_right (t := x + _) fun h => c1 ⟨by linarith [h.1], by linarith [h.2]⟩]
  by_cases c2 : start I + len I / 2 ≤ 2*x-1 ∧ 2*x-1 < start I + len I
  · rw [ite_eq_left (t := x - _) ⟨by linarith [c2.1], by linarith [c2.2]⟩, join, join, ite_eq_right fun h => by linarith [c2.1, h.2],
      ite_eq_left ⟨by linarith [c2.1], by linarith [c2.2]⟩, ite_eq_right fun h => by linarith [c2.1, h.2],
      ite_eq_left ⟨by linarith [c2.1], by linarith [c2.2]⟩, Function.comp,
      show swapAt I (2*x-1) = _ from (ite_eq_right c1).trans (ite_eq_left c2)]
    congr 2; ring
  rw [ite_eq_right (t := x - _) fun h => c2 ⟨by linarith [h.1], by linarith [h.2]⟩, join, join,
    Function.comp, show swapAt I (2*x-1) = _ from (ite_eq_right c1).trans (ite_eq_right c2)]

lemma join_swap_top : join 0 a c ∘ swapAt [] = join 0 c a := by
  funext x
  simp only [Function.comp, swapAt, start, len, List.length_nil, pow_zero, zero_add]
  by_cases c1 : 0 ≤ x ∧ x < 1/2
  · rw [ite_eq_left c1, join, join, ite_eq_left c1, ite_eq_right fun h => by linarith [c1.1, h.2],
      ite_eq_left ⟨by linarith [c1.1], by linarith [c1.2]⟩, neg_zero]
    congr 2; ring
  rw [ite_eq_right c1]
  by_cases c2 : 1/2 ≤ x ∧ x < 1
  · rw [ite_eq_left c2, join, join, ite_eq_right c1, ite_eq_left c2, ite_eq_left ⟨by linarith [c2.1], by linarith [c2.2]⟩, neg_zero]
    congr 2; ring
  rw [ite_eq_right c2, join, join, ite_eq_right c1, ite_eq_right c2, ite_eq_right c1, ite_eq_right c2]

lemma Swapped.trans {b : ℝ → ℝ} (h1 : Swapped a b) (h2 : Swapped b c) : Swapped a c := by
  induction h2 with
  | refl => exact h1
  | swap I _ ih => exact ih.swap I

lemma Swapped.join (h1 : Swapped a a') (h2 : Swapped c c') (t : ℝ) : Swapped (join t a c) (join t a' c') := by
  have e1 : Swapped (SampleTree.join t a c) (SampleTree.join t a' c) := by
    induction h1 with
    | refl => exact .refl
    | swap I _ ih => rw [← join_swap_left]; exact ih.swap _
  refine e1.trans ?_
  induction h2 with
  | refl => exact .refl
  | swap I _ ih => rw [← join_swap_right]; exact ih.swap _

lemma Swapped.flip {b : ℝ → ℝ} (h : Swapped b (SampleTree.join 0 a c)) : Swapped b (SampleTree.join 0 c a) := by
  rw [← join_swap_top]; exact h.swap []

end SampleTree
