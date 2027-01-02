import SampleTree.Density.Defs

/-! # Bounded functions on [0,1), and their two halves

Each half of a function is stretched to [0,1) again. This makes every proof about dyadic intervals an induction on the
depth. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SampleTree

/-- The uniform law on [0,1]. -/
def unit : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unit := ⟨by simp [unit]⟩

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f g : α → ℝ}

/-- Bounded and measurable. -/
def Bd (g : α → ℝ) : Prop := Measurable g ∧ ∃ B, ∀ x, |g x| ≤ B

lemma Bd.integrable (h : Bd g) (μ : Measure α) [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨hm, B, hB⟩ := h
  exact (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hB)
lemma Bd.const (t : ℝ) : Bd fun _ : α => t := ⟨measurable_const, |t|, fun _ => le_rfl⟩
lemma Bd.add (hf : Bd f) (hg : Bd g) : Bd fun x => f x + g x := by
  obtain ⟨m1, A, h1⟩ := hf; obtain ⟨m2, B, h2⟩ := hg
  exact ⟨m1.add m2, A+B, fun _ => (abs_add_le _ _).trans (add_le_add (h1 _) (h2 _))⟩
lemma Bd.mul (hf : Bd f) (hg : Bd g) : Bd fun x => f x * g x := by
  obtain ⟨m1, A, h1⟩ := hf; obtain ⟨m2, B, h2⟩ := hg
  exact ⟨m1.mul m2, A*B, fun x => by
    rw [abs_mul]; exact mul_le_mul (h1 x) (h2 x) (abs_nonneg _) ((abs_nonneg _).trans (h1 x))⟩
lemma Bd.smul (hf : Bd f) (t : ℝ) : Bd fun x => t * f x := (Bd.const t).mul hf
lemma Bd.sub (hf : Bd f) (hg : Bd g) : Bd fun x => f x - g x := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hf.add (hg.smul (-1))
lemma Bd.sq (hf : Bd f) : Bd fun x => f x ^ 2 := by simpa only [pow_two] using hf.mul hf
lemma Bd.comp (hf : Bd f) {g : β → α} (hg : Measurable g) : Bd fun x => f (g x) :=
  ⟨hf.1.comp hg, hf.2.imp fun _ h _ => h _⟩
lemma Bd.of_le {B : ℝ} (hm : Measurable g) (h : ∀ x, |g x| ≤ B) : Bd g := ⟨hm, B, h⟩
lemma Bd.sum {ι : Type*} (s : Finset ι) {F : ι → α → ℝ} (h : ∀ i, Bd (F i)) : Bd fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.const (α := α) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
lemma Bd.prod {ι : Type*} (s : Finset ι) {F : ι → α → ℝ} (h : ∀ i, Bd (F i)) : Bd fun x => ∏ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.const (α := α) 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih
lemma Bd.exp (h : Bd f) : Bd fun x => Real.exp (f x) := by
  obtain ⟨hm, B, hB⟩ := h
  exact ⟨hm.exp, Real.exp B, fun x => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x))⟩
end

/-- The mean over [0,1]. -/
def avg (g : ℝ → ℝ) : ℝ := ∫ x, g x ∂unit

variable {f g h p q a c : ℝ → ℝ} {t : ℝ}

lemma Bd.int (h : Bd g) : Integrable g unit := h.integrable _
lemma avg_const (t : ℝ) : avg (fun _ => t) = t := by simp [avg]
lemma avg_add (hf : Bd f) (hg : Bd g) : avg (fun x => f x + g x) = avg f + avg g := integral_add hf.int hg.int
lemma avg_sub (hf : Bd f) (hg : Bd g) : avg (fun x => f x - g x) = avg f - avg g := integral_sub hf.int hg.int
lemma avg_smul (t : ℝ) (f : ℝ → ℝ) : avg (fun x => t * f x) = t * avg f := integral_const_mul _ _
lemma avg_mono (hf : Bd f) (hg : Bd g) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := integral_mono hf.int hg.int h
lemma avg_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := integral_nonneg h
lemma avg_eq (g : ℝ → ℝ) : avg g = ∫ x in (0:ℝ)..1, g x := by
  rw [avg, unit, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
lemma avg_mem {A B : ℝ} (hf : Bd f) (h1 : ∀ x, A ≤ f x) (h2 : ∀ x, f x ≤ B) : A ≤ avg f ∧ avg f ≤ B :=
  ⟨(avg_const A).symm.trans_le (avg_mono (.const _) hf h1), (avg_mono hf (.const _) h2).trans_eq (avg_const B)⟩

lemma ae_unit {P : ℝ → Prop} (h : ∀ x ∈ Ico (0:ℝ) 1, P x) : ∀ᵐ x ∂unit, P x := by
  rw [unit, ← restrict_Ico_eq_restrict_Icc]
  exact (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ h)

lemma avg_congr (h : ∀ x ∈ Ico (0:ℝ) 1, f x = g x) : avg f = avg g := integral_congr_ae (ae_unit h)

/-- **The mean is the mean of the means of the two halves.** -/
lemma avg_split (hg : Bd g) (h1 : ∀ x ∈ Ico (0:ℝ) 1, g (x/2) = p x) (h2 : ∀ x ∈ Ico (0:ℝ) 1, g ((x+1)/2) = q x) :
    avg g = (avg p + avg q) / 2 := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => by
    obtain ⟨hm, B, hB⟩ := hg
    exact (intervalIntegrable_const (c := B)).mono_fun' hm.aestronglyMeasurable (ae_of_all _ hB)
  rw [← avg_congr h1, ← avg_congr h2, avg_eq, avg_eq, avg_eq, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi _ 1),
    intervalIntegral.integral_comp_div (fun x => g x) two_ne_zero]
  have := intervalIntegral.integral_comp_add_div (a := 0) (b := 1) (fun x => g x) two_ne_zero (1/2)
  rw [show (fun x : ℝ => g ((x+1)/2)) = fun x => g (1/2 + x/2) by funext x; congr 1; ring, this]
  norm_num; ring

/-- One half of g, stretched to [0,1). -/
def half : Bool → (ℝ → ℝ) → ℝ → ℝ
  | false, g => fun x => g (x/2)
  | true, g => fun x => g ((x+1)/2)

lemma Bd.half (h : Bd g) (c : Bool) : Bd (half c g) := by
  cases c
  · exact h.comp (g := fun x => x/2) (by fun_prop)
  · exact h.comp (g := fun x => (x+1)/2) (by fun_prop)

/-- The function that is t + a on the left half and -t + c on the right half. -/
def join (t : ℝ) (a c : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1/2 then t + a (2*x) else if 1/2 ≤ x ∧ x < 1 then -t + c (2*x-1) else 0

lemma join_left {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : join t a c (x/2) = t + a x := by
  obtain ⟨h0, h1⟩ := hx
  rw [join, ite_eq_left ⟨by linarith, by linarith⟩]; congr 2; ring
lemma join_right {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : join t a c ((x+1)/2) = -t + c x := by
  obtain ⟨h0, h1⟩ := hx
  rw [join, ite_eq_right fun h => by linarith [h.2], ite_eq_left ⟨by linarith, by linarith⟩]; congr 2; ring

lemma join_meas (ha : Measurable a) (hc : Measurable c) : Measurable (join t a c) := by
  refine Measurable.ite ?_ (by fun_prop) (Measurable.ite ?_ (by fun_prop) measurable_const)
  · exact measurableSet_Ico (a := (0:ℝ)) (b := 1/2)
  · exact measurableSet_Ico (a := (1/2:ℝ)) (b := 1)

lemma join_mem {B A C : Set ℝ} (h0 : (0:ℝ) ∈ B) (ha : ∀ x, a x ∈ A) (hc : ∀ x, c x ∈ C) (h1 : ∀ y ∈ A, t + y ∈ B)
    (h2 : ∀ y ∈ C, -t + y ∈ B) (x : ℝ) : join t a c x ∈ B := by
  unfold join; split_ifs; exacts [h1 _ (ha _), h2 _ (hc _), h0]

lemma Bd.join (ha : Bd a) (hc : Bd c) (t : ℝ) : Bd (join t a c) := by
  obtain ⟨m1, A, h1⟩ := ha; obtain ⟨m2, C, h2⟩ := hc
  refine ⟨join_meas m1 m2, |t| + max A C, fun x => ?_⟩
  have : 0 ≤ A := (abs_nonneg _).trans (h1 0)
  have hA := le_max_left A C; have hC := le_max_right A C
  unfold SampleTree.join; split_ifs
  · exact (abs_add_le _ _).trans (by linarith [h1 (2*x)])
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [h2 (2*x-1)])
  · rw [abs_zero]; positivity

lemma avg_join (ha : Bd a) (hc : Bd c) (h1 : avg a = 0) (h2 : avg c = 0) : avg (join t a c) = 0 := by
  rw [avg_split (ha.join hc t) (fun x => join_left) (fun x => join_right), avg_add (.const _) ha, avg_add (.const _) hc,
    avg_const, avg_const, h1, h2]; ring

/-- The product of two joined functions. -/
lemma avg_join_mul {s : ℝ} {a' c' : ℝ → ℝ} (ha : Bd a) (hc : Bd c) (ha' : Bd a') (hc' : Bd c') (h1 : avg a = 0)
    (h2 : avg c = 0) (h1' : avg a' = 0) (h2' : avg c' = 0) :
    avg (fun x => join t a c x * join s a' c' x) =
      t * s + (avg (fun x => a x * a' x) + avg (fun x => c x * c' x)) / 2 := by
  rw [avg_split (p := fun x => (t * s + (t * a' x + s * a x)) + a x * a' x)
    (q := fun x => (t * s - (t * c' x + s * c x)) + c x * c' x) ((ha.join hc t).mul (ha'.join hc' s))
    (fun x hx => by rw [join_left hx, join_left hx]; ring) (fun x hx => by rw [join_right hx, join_right hx]; ring)]
  rw [avg_add ((Bd.const _).add ((ha'.smul t).add (ha.smul s))) (ha.mul ha'), avg_add (.const _) ((ha'.smul t).add (ha.smul s)),
    avg_add (ha'.smul t) (ha.smul s), avg_add ((Bd.const _).sub ((hc'.smul t).add (hc.smul s))) (hc.mul hc'),
    avg_sub (.const _) ((hc'.smul t).add (hc.smul s)), avg_add (hc'.smul t) (hc.smul s)]
  simp only [avg_smul, avg_const, h1, h2, h1', h2']; ring

/-- Half the difference between the means of the two halves of I. It is the Haar coefficient divided by √|I|. -/
def step : Node → (ℝ → ℝ) → ℝ
  | [], f => (avg (half false f) - avg (half true f)) / 2
  | c :: I, f => step I (half c f)

lemma step_congr {I : Node} (h : ∀ x ∈ Ico (0:ℝ) 1, f x = t + g x) (hg : Bd g) : step I f = step I g := by
  have e : ∀ c, ∀ x ∈ Ico (0:ℝ) 1, half c f x = t + half c g x := fun c x ⟨h0, h1⟩ => by
    cases c <;> exact h _ ⟨by linarith, by linarith⟩
  induction I generalizing f g with
  | nil =>
    rw [step, step, avg_congr (e false), avg_congr (e true), avg_add (.const _) (hg.half _), avg_add (.const _) (hg.half _)]
    ring
  | cons c I ih =>
    exact ih (e c) (hg.half c) fun c' x ⟨h0, h1⟩ => by
      cases c' <;> exact e c _ ⟨by linarith, by linarith⟩

lemma step_join_nil (ha : Bd a) (hc : Bd c) (h1 : avg a = 0) (h2 : avg c = 0) : step [] (join t a c) = t := by
  rw [step, avg_congr (f := half false (join t a c)) (g := fun x => t + a x) fun x hx => join_left hx,
    avg_congr (f := half true (join t a c)) (g := fun x => -t + c x) fun x hx => join_right hx,
    avg_add (.const _) ha, avg_add (.const _) hc, avg_const, avg_const, h1, h2]; ring
lemma step_join_left (ha : Bd a) (I : Node) : step (false :: I) (join t a c) = step I a :=
  step_congr (fun _ hx => join_left hx) ha
lemma step_join_right (hc : Bd c) (I : Node) : step (true :: I) (join t a c) = step I c :=
  step_congr (fun _ hx => join_right hx) hc

lemma avg_half (hf : Bd f) : avg (half false f) = avg f + step [] f ∧ avg (half true f) = avg f - step [] f := by
  have := avg_split (p := half false f) (q := half true f) hf (fun _ _ => rfl) fun _ _ => rfl
  rw [step]; constructor <;> linarith

end SampleTree
