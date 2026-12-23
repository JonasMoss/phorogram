module

public import SharpRisk.Basic

/-! # Facts about squares

The mean is the best constant, a split of a square integral, trimming of the bias of one bin,
and the integral of a histogram between two knots. These are Lemma 6 of the note. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-- Expansion of a centered square. -/
theorem int_sub_sq {u : ℝ → ℝ} {l r : ℝ} (h1 : IntervalIntegrable u volume l r)
    (h2 : IntervalIntegrable (fun x => u x ^ 2) volume l r) (c : ℝ) :
    IntervalIntegrable (fun x => (u x - c)^2) volume l r ∧
    ∫ x in l..r, (u x - c)^2 = (∫ x in l..r, u x ^ 2) - 2*c*(∫ x in l..r, u x) + (r-l)*c^2 := by
  have he : (fun x => (u x - c)^2) = fun x => u x ^ 2 - 2*c*u x + c^2 := by ext x; ring
  have h3 := h2.sub (h1.const_mul (2*c))
  rw [he]
  refine ⟨h3.add intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_add h3 intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]

/-- The square of the mean and the rest. -/
theorem int_sq_split {u : ℝ → ℝ} {l r : ℝ} (hlr : l < r) (h1 : IntervalIntegrable u volume l r)
    (h2 : IntervalIntegrable (fun x => u x ^ 2) volume l r) :
    ∫ x in l..r, u x ^ 2 = (∫ x in l..r, u x)^2/(r-l) +
      ∫ x in l..r, (u x - (∫ x in l..r, u x)/(r-l))^2 := by
  have := (sub_pos.mpr hlr).ne'
  rw [(int_sub_sq h1 h2 _).2]
  field_simp
  ring

theorem bias_nonneg {f : ℝ → ℝ} {l r : ℝ} (h : l ≤ r) : 0 ≤ bias f l r :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem bias_self (f : ℝ → ℝ) (r : ℝ) : bias f r r = 0 := by simp [bias]

/-- The mean is the best constant. -/
theorem bias_le {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ} (h : l ≤ r) (c : ℝ) :
    bias f l r ≤ ∫ x in l..r, (c - f x)^2 := by
  rcases h.eq_or_lt with rfl | h
  · simp [bias]
  have h0 := sub_pos.mpr h
  have h1 : IntervalIntegrable f volume l r := hf.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (hf.pow 2).intervalIntegrable _ _
  simp_rw [fun x => sub_sq_comm c (f x)]
  rw [bias, (int_sub_sq h1 h2 _).2, (int_sub_sq h1 h2 _).2, ← prim_sub hf]
  have h3 : 0 ≤ (r-l)*((prim f r - prim f l)/(r-l) - c)^2 := by positivity
  have h4 : (r-l)*((prim f r - prim f l)/(r-l) - c)^2 =
      (r-l)*c^2 - 2*c*(prim f r - prim f l) + 2*((prim f r - prim f l)/(r-l))*(prim f r - prim f l)
        - (r-l)*((prim f r - prim f l)/(r-l))^2 := by
    field_simp; ring
  linarith

/-- Lemma 6(a). The square of the mean error and the bias of a piece on which h is constant. -/
theorem split_square {f h : ℝ → ℝ} (hf : Continuous f) {l p q r c : ℝ} (hlr : l < r)
    (hlp : l ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hh : IntervalIntegrable h volume l r) (hh2 : IntervalIntegrable (fun x => h x ^ 2) volume l r)
    (hc : ∀ x ∈ Ico p q, h x = c) :
    (∫ x in l..r, (h x - f x))^2 / (r - l) + bias f p q ≤ ∫ x in l..r, (h x - f x)^2 := by
  have h1 : IntervalIntegrable (fun x => h x - f x) volume l r :=
    hh.sub (hf.intervalIntegrable _ _)
  have h2 : IntervalIntegrable (fun x => (h x - f x)^2) volume l r := by
    have he : (fun x => (h x - f x)^2) = fun x => h x ^ 2 - 2*(f x * h x) + f x ^ 2 := by
      ext x; ring
    rw [he]
    exact (hh2.sub ((hh.continuousOn_mul hf.continuousOn).const_mul 2)).add
      ((hf.pow 2).intervalIntegrable _ _)
  rw [int_sq_split hlr h1 h2]
  set m := (∫ x in l..r, (h x - f x))/(r-l)
  have h3 : (∫ x in p..q, (h x - f x - m)^2) ≤ ∫ x in l..r, (h x - f x - m)^2 :=
    intervalIntegral.integral_mono_interval hlp hpq hqr
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (int_sub_sq h1 h2 m).1
  have h4 : (∫ x in p..q, (h x - f x - m)^2) = ∫ x in p..q, ((c - m) - f x)^2 := by
    rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [hc x hx]; ring
  linarith [bias_le hf hpq (c - m)]

/-- A knot of the partition. -/
def IsKnot (B : Bins) (x : ℝ) : Prop := ∃ e ∈ B, x = e.1 ∨ x = e.2

theorem IsKnot.mem {B : Bins} (hB : FreePartition B) {x : ℝ} (h : IsKnot B x) :
    x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨e, he, rfl | rfl⟩ := h
  · have := hB.proper e he; exact ⟨this.1, this.2.1.le.trans this.2.2⟩
  · have := hB.proper e he; exact ⟨this.1.trans this.2.1.le, this.2.2⟩

/-- No bin contains a knot in its interior. -/
theorem IsKnot.sep {B : Bins} (hB : FreePartition B) {x : ℝ} (h : IsKnot B x) :
    ∀ e ∈ B, e.1 < x → e.2 ≤ x := by
  intro e he hx
  obtain ⟨d, hd, h⟩ := h
  have h1 := (hB.proper d hd).2.1
  rcases hB.sep e he d hd with rfl | h2 | h2 <;> rcases h with rfl | rfl <;> linarith

/-- The knots form a finite set. -/
theorem finite_knots (B : Bins) : {x | IsKnot B x}.Finite := by
  refine ((B.image Prod.fst ∪ B.image Prod.snd).finite_toSet).subset ?_
  rintro x ⟨e, he, rfl | rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

section hist
variable {n : ℕ} {B : Bins} {l r : ℝ}

theorem uIcc_sub_unit (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : uIcc l r ⊆ uIcc 0 1 := by
  rw [uIcc_of_le hlr, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr

theorem hist_int (X : Fin n → ℝ) (hB : FreePartition B) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable (histogram X B) volume l r :=
  (hB.histogram_integrable X).mono_set (uIcc_sub_unit hl hlr hr)

theorem hist_sq_int (X : Fin n → ℝ) (hB : FreePartition B) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : IntervalIntegrable (fun x => histogram X B x ^ 2) volume l r :=
  (hB.integrate X (fun c _ => c^2) fun _ => continuous_const).1.mono_set (uIcc_sub_unit hl hlr hr)

theorem hist_err_int {f : ℝ → ℝ} (hf : Continuous f) (X : Fin n → ℝ) (hB : FreePartition B)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable (fun x => (histogram X B x - f x)^2) volume l r :=
  (hB.integrate X (fun c z => (c - f z)^2) fun _ => by fun_prop).1.mono_set
    (uIcc_sub_unit hl hlr hr)

end hist

/-- Lemma 6(b). Between two knots the histogram has the empirical mass. -/
theorem knot_integral {f g : ℝ → ℝ} (hD : Dens f g) {n : ℕ} (_hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, 0 ≤ X i) {B : Bins} (hB : FreePartition B) {l r : ℝ} (hlr : l ≤ r)
    (hl : IsKnot B l) (hr : IsKnot B r) :
    ∫ x in l..r, (histogram X B x - f x) = massErr f X l r := by
  have ml := hl.mem hB
  have mr := hr.mem hB
  have h1 := hB.at_knot hX ml (hl.sep hB)
  have h2 := hB.at_knot hX mr (hr.sep hB)
  rw [intervalIntegral.integral_sub (hist_int X hB ml.1 hlr mr.2) (hD.cont.intervalIntegrable _ _),
    ← intervalIntegral.integral_interval_sub_left (hist_int X hB le_rfl mr.1 mr.2)
      (hist_int X hB le_rfl ml.1 ml.2), h1, h2, massErr, sampleMass_eq X hlr, prim_sub hD.cont]

/-- No knot strictly inside: the histogram is constant. -/
theorem const_of_no_knot {n : ℕ} (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B) {p q : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (h : ∀ x ∈ Ioo p q, ¬ IsKnot B x) :
    ∃ c, ∀ x ∈ Ico p q, histogram X B x = c := by
  rcases le_or_gt q p with hqp | hpq
  · exact ⟨0, fun x hx => absurd (hx.1.trans_lt hx.2) hqp.not_gt⟩
  obtain ⟨e, he, hpe⟩ := hB.covers p ⟨hp, hpq.trans_le hq⟩
  have h1 : q ≤ e.2 := not_lt.mp fun hlt => h e.2 ⟨hpe.2, hlt⟩ ⟨e, he, Or.inr rfl⟩
  exact ⟨_, fun x hx => hB.histogram_eq X he ⟨hpe.1.trans hx.1, hx.2.trans_le h1⟩⟩

/-- Increments of the density. -/
theorem incr_sq {f g : ℝ → ℝ} (hD : Dens f g) {l r x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    (f x - f y)^2 ≤ (r-l) * ∫ x in l..r, g x ^ 2 := by
  wlog hxy : y ≤ x generalizing x y
  · rw [sub_sq_comm]; exact this hy hx (le_of_not_ge hxy)
  have hlr := hx.1.trans hx.2
  have h0 : ∀ a b, a ≤ b → 0 ≤ ∫ x in a..b, g x ^ 2 := fun a b h =>
    intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _
  rcases hxy.eq_or_lt with rfl | hlt
  · rw [sub_self, zero_pow two_ne_zero]; exact mul_nonneg (sub_nonneg.mpr hlr) (h0 _ _ hlr)
  rw [hD.ftc]
  refine (integral_cauchy hlt (hD.int _ _) (hD.sq _ _)).trans ?_
  exact mul_le_mul (by linarith [hx.2, hy.1])
    (intervalIntegral.integral_mono_interval hy.1 hxy hx.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)) (h0 _ _ hxy)
    (sub_nonneg.mpr hlr)

/-- The mean is a value of f. -/
theorem mean_value {f : ℝ → ℝ} (hf : Continuous f) {p r : ℝ} (h : p ≤ r) :
    ∃ y ∈ Icc p r, bias f p r = ∫ x in p..r, (f x - f y)^2 := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨p, ⟨le_rfl, le_rfl⟩, by simp [bias]⟩
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (prim f) f h (prim_cont hf).continuousOn
    fun x _ => prim_deriv hf x
  exact ⟨y, Ioo_subset_Icc_self hy, by rw [he, bias]⟩

/-- Lemma 6(c). Cutting a piece of length at most ρ from the left. -/
theorem bias_trim {f g : ℝ → ℝ} (hD : Dens f g) {l p r ρ : ℝ} (hlp : l ≤ p) (hpr : p ≤ r)
    (hρ : p - l ≤ ρ) : bias f l r ≤ bias f p r + ρ * (r - l) * ∫ x in l..r, g x ^ 2 := by
  have hf := hD.cont
  obtain ⟨y, hy, he⟩ := mean_value hf hpr
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (f y - f x)^2) volume a b :=
    ((continuous_const.sub hf).pow 2).intervalIntegrable _ _
  have h1 := bias_le hf (hlp.trans hpr) (f y)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi l p) (hi p r)] at h1
  have h2 : (∫ x in l..p, (f y - f x)^2) ≤ ∫ _ in l..p, (r-l) * ∫ x in l..r, g x ^ 2 :=
    intervalIntegral.integral_mono_on hlp (hi l p) intervalIntegrable_const fun x hx =>
      incr_sq hD ⟨hlp.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans hpr⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  simp_rw [fun x => sub_sq_comm (f x) (f y)] at he
  have h3 : 0 ≤ (r-l) * ∫ x in l..r, g x ^ 2 := mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg_of_forall (hlp.trans hpr) fun _ => sq_nonneg _)
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hρ h3]

theorem bias_le_energy {f g : ℝ → ℝ} (hD : Dens f g) {l r : ℝ} (h : l ≤ r) :
    bias f l r ≤ (r - l)^2 * ∫ x in l..r, g x ^ 2 := by
  have := bias_trim hD h le_rfl le_rfl
  rwa [bias_self, zero_add, ← pow_two] at this

end OracleCount.SharpRisk
