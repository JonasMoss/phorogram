import SampleTree.Density.Parseval

/-! # The loss of a Haar estimate, for densities without a bound

`SampleTree.Density.Parseval` has Parseval's identity for bounded functions. Here the functions are square integrable on
[0,1]. `loss_eq`: the squared distance of f from a finite Haar sum is the sum of the squared errors of the coefficients and
the rest `res N f`, which tends to 0. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NoLog
open SampleTree

/-- Square integrable on [0,1]. -/
def Sq (f : ℝ → ℝ) : Prop := Measurable f ∧ MemLp f 2 unit

variable {f g : ℝ → ℝ}

lemma Sq.int (h : Sq f) : Integrable f unit := h.2.integrable one_le_two
lemma Sq.int_sq (h : Sq f) : Integrable (fun x => f x ^ 2) unit := h.2.integrable_sq
lemma Sq.of_bd (h : Bd f) : Sq f :=
  ⟨h.1, (memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).2 h.sq.int⟩
lemma Sq.const (t : ℝ) : Sq fun _ => t := .of_bd (.const t)
lemma Sq.add (hf : Sq f) (hg : Sq g) : Sq fun x => f x + g x := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
lemma Sq.sub (hf : Sq f) (hg : Sq g) : Sq fun x => f x - g x := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

lemma int_unit : Integrable g unit ↔ IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, ← integrableOn_Icc_iff_integrableOn_Ioc]
  exact Iff.rfl

lemma avg_add' (hf : Integrable f unit) (hg : Integrable g unit) : avg (fun x => f x + g x) = avg f + avg g :=
  integral_add hf hg
lemma avg_sub' (hf : Integrable f unit) (hg : Integrable g unit) : avg (fun x => f x - g x) = avg f - avg g :=
  integral_sub hf hg

lemma int_half (c : Bool) (h : Integrable g unit) : Integrable (half c g) unit := by
  rw [int_unit] at h ⊢
  cases c
  · have h1 : IntervalIntegrable g volume 0 (1/2) := h.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))
    have := h1.comp_mul_right (c := 1/2)
    norm_num at this
    simpa [half, div_eq_mul_inv] using this
  · have h1 : IntervalIntegrable g volume (1/2) 1 := h.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl)
    have := (h1.comp_mul_right (c := 1/2)).comp_add_right 1
    norm_num at this
    simpa [half, div_eq_mul_inv] using this

lemma Sq.half (h : Sq f) (c : Bool) : Sq (half c f) := by
  have m : Measurable (SampleTree.half c f) := by
    cases c
    · exact h.1.comp (g := f) (f := fun x => x/2) (by fun_prop)
    · exact h.1.comp (g := f) (f := fun x => (x+1)/2) (by fun_prop)
  refine ⟨m, (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 ?_⟩
  have := int_half c h.int_sq
  cases c <;> exact this

/-- The mean is the mean of the means of the two halves. -/
lemma split (h : Integrable g unit) : avg g = (avg (half false g) + avg (half true g)) / 2 := by
  have h' := int_unit.1 h
  have h1 : IntervalIntegrable g volume 0 (1/2) := h'.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))
  have h2 : IntervalIntegrable g volume (1/2) 1 := h'.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [avg_eq, avg_eq, avg_eq, half_integral, half_integral, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  norm_num; ring

lemma split_congr {p q : ℝ → ℝ} (h : Integrable g unit) (h1 : ∀ x ∈ Ico (0:ℝ) 1, g (x/2) = p x)
    (h2 : ∀ x ∈ Ico (0:ℝ) 1, g ((x+1)/2) = q x) : avg g = (avg p + avg q) / 2 := by
  rw [split h, avg_congr (f := half false g) h1, avg_congr (f := half true g) h2]

lemma means (h : Sq f) : avg (half false f) = avg f + step [] f ∧ avg (half true f) = avg f - step [] f := by
  have := split h.int
  rw [step]; constructor <;> linarith

lemma dev (hf : Sq f) (r : ℝ) : avg (fun x => (f x - r)^2) = (avg f - r)^2 + res 0 f := by
  have e : ∀ r, avg (fun x => (f x - r)^2) = avg (fun x => f x ^ 2) - 2 * r * avg f + r^2 := fun r => by
    have : ∀ x, (f x - r)^2 = (f x ^ 2 - 2 * r * f x) + r^2 := fun x => by ring
    simp only [this]
    have i : Integrable (fun x => f x ^ 2 - 2 * r * f x) unit := hf.int_sq.sub (hf.int.const_mul _)
    rw [avg_add' i (integrable_const _), avg_sub' hf.int_sq (hf.int.const_mul _),
      avg_smul, avg_const]
  rw [res, e, e]; ring

/-- The sign at I: 1 on the left half, -1 on the right half, 0 outside. -/
def wave (I : Node) (x : ℝ) : ℝ :=
  if start I ≤ x ∧ x < start I + len I / 2 then 1
  else if start I + len I / 2 ≤ x ∧ x < start I + len I then -1 else 0

lemma bd_wave (I : Node) : Bd (wave I) := by
  refine ⟨Measurable.ite (measurableSet_Ico (a := start I) (b := start I + len I / 2)) measurable_const
    (Measurable.ite (measurableSet_Ico (a := start I + len I / 2) (b := start I + len I)) measurable_const measurable_const),
    1, fun x => ?_⟩
  unfold wave; split_ifs <;> simp

lemma wave_nil {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : wave [] (x/2) = 1 ∧ wave [] ((x+1)/2) = -1 := by
  obtain ⟨h0, h1⟩ := hx
  simp only [wave, start, len, List.length_nil, pow_zero]
  constructor
  · rw [ite_eq_left ⟨by linarith, by linarith⟩]
  · rw [ite_eq_right fun h => by linarith [h.2], ite_eq_left ⟨by linarith, by linarith⟩]

lemma wave_cons (c : Bool) (I : Node) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    wave (c :: I) (x/2) = (if c then 0 else wave I x) ∧ wave (c :: I) ((x+1)/2) = if c then wave I x else 0 := by
  obtain ⟨h0, h1⟩ := hx
  obtain ⟨s0, s1⟩ := start_mem I
  have hl := len_pos I
  have same : ∀ a b x y : ℝ, (a ≤ x ↔ b ≤ y) → ∀ p q : ℝ, (x < p ↔ y < q) → ((a ≤ x ∧ x < p) ↔ (b ≤ y ∧ y < q)) :=
    fun _ _ _ _ h _ _ h' => and_congr h h'
  cases c <;> simp only [wave, start, len_cons, ite_true, Bool.false_eq_true, ite_false, zero_add]
  · constructor
    · congr 1
      · exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      · congr 1
        exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · rw [ite_eq_right fun h => by linarith [h.2], ite_eq_right fun h => by linarith [h.2]]
  · constructor
    · rw [ite_eq_right fun h => by linarith [h.1], ite_eq_right fun h => by linarith [h.1]]
    · congr 1
      · exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      · congr 1
        exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

lemma bd_series (N : ℕ) (m : ℝ) (c : Node → ℝ) : Bd fun x => m + ∑ I ∈ words N, c I * wave I x :=
  (Bd.const m).add (Bd.sum _ fun I => (bd_wave I).smul (c I))

/-- **The loss of a Haar sum.** -/
theorem loss_eq (N : ℕ) (hf : Sq f) (m : ℝ) (c : Node → ℝ) :
    avg (fun x => (m + ∑ I ∈ words N, c I * wave I x - f x)^2) =
      (m - avg f)^2 + ∑ I ∈ words N, len I * (c I - step I f)^2 + res N f := by
  induction N generalizing f m c with
  | zero =>
    have := dev hf m
    simp only [words, Finset.sum_empty, add_zero]
    rw [show (fun x => (m - f x)^2) = fun x => (f x - m)^2 by funext x; ring, this]; ring
  | succ N ih =>
    have hi : Integrable (fun x => (m + ∑ I ∈ words (N+1), c I * wave I x - f x)^2) unit :=
      ((Sq.of_bd (bd_series (N+1) m c)).sub hf).int_sq
    rw [split_congr (p := fun x => (m + c [] + ∑ I ∈ words N, c (false :: I) * wave I x - half false f x)^2)
      (q := fun x => (m - c [] + ∑ I ∈ words N, c (true :: I) * wave I x - half true f x)^2) hi
      (fun x hx => by
        rw [sum_words]; simp only [(wave_nil hx).1, (wave_cons _ _ hx).1, ite_true, Bool.false_eq_true, ite_false, half]
        simp; ring)
      (fun x hx => by
        rw [sum_words]; simp only [(wave_nil hx).2, (wave_cons _ _ hx).2, ite_true, Bool.false_eq_true, ite_false, half]
        simp; ring), ih (hf.half _), ih (hf.half _), sum_words, (means hf).1, (means hf).2, res]
    have e : ∀ b, ∑ I ∈ words N, len (b :: I) * (c (b :: I) - step (b :: I) f)^2 =
        1/2 * ∑ I ∈ words N, len I * (c (b :: I) - step I (half b f))^2 := fun b => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
      rw [len_cons, step]; ring
    rw [e, e]; simp only [len, List.length_nil, pow_zero]; ring

/-! ### The rest tends to 0 -/

lemma near (N : ℕ) (hf : Sq f) (hg : Sq g) : res N f ≤ 2 * avg (fun x => (f x - g x)^2) + 2 * res N g := by
  induction N generalizing f g with
  | zero =>
    have h1 := dev hf (avg g)
    have h2 : res 0 f ≤ avg fun x => (f x - avg g)^2 := by rw [h1]; linarith [sq_nonneg (avg f - avg g)]
    refine h2.trans ?_
    have i1 := ((hf.sub hg).int_sq.const_mul 2).add ((hg.sub (.const (avg g))).int_sq.const_mul 2)
    rw [res, ← avg_smul, ← avg_smul, ← avg_add' ((hf.sub hg).int_sq.const_mul 2) ((hg.sub (.const _)).int_sq.const_mul 2)]
    exact integral_mono (hf.sub (.const _)).int_sq i1 fun x => by
      change (f x - avg g)^2 ≤ 2 * (f x - g x)^2 + 2 * (g x - avg g)^2
      nlinarith [sq_nonneg ((f x - g x) - (g x - avg g))]
  | succ N ih =>
    have h := split_congr (p := fun x => (half false f x - half false g x)^2) (q := fun x => (half true f x - half true g x)^2)
      (hf.sub hg).int_sq (fun _ _ => rfl) fun _ _ => rfl
    rw [res, res, h]
    linarith [ih (hf.half false) (hg.half false), ih (hf.half true) (hg.half true)]

theorem rest_tendsto (hf : Sq f) : Tendsto (fun N => res N f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < Real.sqrt (ε/5) := by positivity
  obtain ⟨g, h1, -⟩ := hf.2.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.2 hδ).ne'
  have hg : Bd g := ⟨g.continuous.measurable, ‖g‖, fun x => g.norm_coe_le_norm x⟩
  have h2 : avg (fun x => (f x - g x)^2) ≤ ε/5 := by
    have h3 := ENNReal.rpow_le_rpow h1 (by norm_num : (0:ℝ) ≤ 2)
    have h4 := eLpNorm_nnreal_pow_eq_lintegral (μ := unit) (f := f - ⇑g) (p := 2) (by norm_num)
    rw [show (((2:NNReal):ℝ)) = 2 by norm_num, show ((2:NNReal):ℝ≥0∞) = 2 by norm_num] at h4
    rw [h4 (hf.1.sub hg.1).aestronglyMeasurable, ENNReal.ofReal_rpow_of_pos hδ, Real.rpow_ofNat, Real.sq_sqrt (by positivity)] at h3
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), avg,
      ofReal_integral_eq_lintegral_ofReal (hf.sub (.of_bd hg)).int_sq (ae_of_all _ fun x => sq_nonneg _)]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h3
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_ofNat, sq_abs]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (res_tendsto hg)) (ε/5) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (res_nonneg _ _)] at h3 ⊢
  linarith [near n hf (.of_bd hg)]

end NoLog
