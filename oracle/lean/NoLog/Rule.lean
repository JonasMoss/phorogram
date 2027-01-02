import NoLog.Defs
import NoLog.Small
import NoLog.Link

/-! # The mean loss of the rule, as a sum over the intervals -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace NoLog
open OracleCount SampleTree Survey
open TailCounts (hits)

variable {n : ℕ} {f : ℝ → ℝ}

lemma start_left (I : Node) : start (I ++ [false]) = start I := by
  induction I with
  | nil => simp [start]
  | cons c I ih => rw [List.cons_append, start, start, ih]
lemma start_right (I : Node) : start (I ++ [true]) = start I + len I / 2 := by
  induction I with
  | nil => simp [start, len]
  | cons c I ih => rw [List.cons_append, start, start, ih, len_cons]; ring
lemma len_child (c : Bool) (I : Node) : len (I ++ [c]) = len I / 2 := by simp [len, pow_succ]; ring

/-- The left half and the right half of I. -/
def lo (I : Node) : Set ℝ := Ico (start I) (start I + len I / 2)
def hi (I : Node) : Set ℝ := Ico (start I + len I / 2) (start I + len I)

lemma lo_hi (I : Node) : Disjoint (lo I) (hi I) := by
  rw [lo, hi, Ico_disjoint_Ico]; exact (min_le_left _ _).trans (le_max_right _ _)

lemma count_hits (X : Sample n) (a b : ℝ) : (count X (a, b) : ℝ) = hits X (Ico a b) := by
  rw [Survey.count, Finset.card_filter, TailCounts.hits]; push_cast
  exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]

lemma number_eq (X : Sample n) (I : Node) : (number X I : ℝ) = hits X (lo I) + hits X (hi I) := by
  have := len_pos I
  rw [number, count_hits, TailCounts.hits, TailCounts.hits, TailCounts.hits, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Ico_union_Ico_eq_Ico (b := start I + len I / 2) (by linarith) (by linarith)]
  exact congrFun (indicator_union_of_disjoint (lo_hi I) fun _ => (1:ℝ)) (X i)

lemma diff_eq (X : Sample n) (I : Node) : diff X I = hits X (lo I) - hits X (hi I) := by
  rw [diff, number, number, count_hits, count_hits, start_left, start_right, len_child, len_child, lo, hi]
  congr 3; ring

/-- The estimate of the step at I. -/
def coef (X : Sample n) (I : Node) : ℝ :=
  used ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (hits X (lo I) + hits X (hi I)) (hits X (lo I) - hits X (hi I)) / (n * len I)

lemma bd_coef (I : Node) : Bd fun X : Sample n => coef X I := by
  have := (bd_used (n := n) (θ := (n:ℝ)^(4/3:ℝ) * len I ^ 2) (A := lo I) (B := hi I) measurableSet_Ico measurableSet_Ico).smul
    (n * len I)⁻¹
  simpa only [coef, div_eq_inv_mul] using this

lemma noLog_eq (X : Sample n) (x : ℝ) : noLog X x = 1 + ∑ I ∈ words (Nat.clog 2 (n^2)), coef X I * wave I x := by
  rw [noLog]; congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [coef, used, ← number_eq, ← diff_eq, Keep]
  split_ifs <;> simp

/-- The estimate is measurable in the sample and the place. -/
theorem measurable_noLog (n : ℕ) : Measurable (Function.uncurry fun (X : Sample n) x => noLog X x) := by
  have e : (Function.uncurry fun (X : Sample n) x => noLog X x) =
      fun q => 1 + ∑ I ∈ words (Nat.clog 2 (n^2)), coef q.1 I * wave I q.2 := by
    funext q; exact noLog_eq _ _
  rw [e]
  exact measurable_const.add (Finset.measurable_fun_sum _ fun I _ =>
    ((bd_coef I).1.comp measurable_fst).mul ((bd_wave I).1.comp measurable_snd))

/-- A density with f² integrable on [0,1]. -/
structure SqDens (f : ℝ → ℝ) : Prop where
  two : Sq f
  nonneg : ∀ x, 0 ≤ f x
  mass : avg f = 1

/-- A density with f⁴ integrable on [0,1]. -/
structure Dens (f : ℝ → ℝ) : Prop extends Four f where
  mass : avg f = 1

lemma Dens.sqDens (h : Dens f) : SqDens f := ⟨h.two, h.nonneg, h.mass⟩

lemma law_eq_unit (f : ℝ → ℝ) : law (Icc 0 1) f = unit.withDensity fun x => ENNReal.ofReal (f x) := rfl

lemma SqDens.prob (h : SqDens f) : IsProbabilityMeasure (law (Icc 0 1) f) := ⟨by
  rw [law_eq_unit, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.two.int (ae_of_all _ h.nonneg)]
  change ENNReal.ofReal (avg f) = 1
  rw [h.mass, ENNReal.ofReal_one]⟩

lemma SqDens.law_Ico (h : SqDens f) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (law (Icc 0 1) f).real (Ico l r) = ∫ x in l..r, f x := by
  have hi : IntegrableOn f (Ico l r) unit := h.two.int.integrableOn
  rw [Measure.real, law_eq_unit, withDensity_apply _ measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg h.nonneg), SampleTree.unit, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.2 (show Ico l r ⊆ Icc 0 1 from fun x hx => ⟨hl.trans hx.1, hx.2.le.trans hr⟩), integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le hlr]

/-- The mean counts in the two halves. -/
lemma SqDens.masses (h : SqDens f) (I : Node) :
    (law (Icc 0 1) f).real (lo I) + (law (Icc 0 1) f).real (hi I) = len I * height f I ∧
    (law (Icc 0 1) f).real (lo I) - (law (Icc 0 1) f).real (hi I) = len I * step I f := by
  have hl := len_pos I
  obtain ⟨s0, s1⟩ := start_mem I
  have hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable f volume a b := fun a b h0 h1 h2 =>
    (int_unit.1 h.two.int).mono_set (by
      rw [uIcc_of_le h1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h2)
  rw [lo, NoLog.hi, h.law_Ico s0 (by linarith) (by linarith), h.law_Ico (by linarith) (by linarith) s1, SampleTree.step_eq, height,
    mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne']
  exact ⟨intervalIntegral.integral_add_adjacent_intervals (hi _ _ s0 (by linarith) (by linarith))
    (hi _ _ (by linarith) (by linarith) s1), rfl⟩

/-- The risk of the step at I. -/
def err (f : ℝ → ℝ) (n : ℕ) (I : Node) : ℝ := ∫ X : Sample n, (coef X I - step I f)^2 ∂samples f n

/-- **The mean loss** is the sum of the risks of the steps and the energy below. -/
theorem risk_eq (h : SqDens f) (n : ℕ) : ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n =
    ENNReal.ofReal (∑ I ∈ words (Nat.clog 2 (n^2)), len I * err f n I + res (Nat.clog 2 (n^2)) f) := by
  have := h.prob
  have hP : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  set J := Nat.clog 2 (n^2)
  have h1 : ∀ X : Sample n, ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2) =
      ENNReal.ofReal (∑ I ∈ words J, len I * (coef X I - step I f)^2 + res J f) := fun X => by
    have e := loss_eq J h.two 1 (coef X)
    rw [h.mass, sub_self, zero_pow two_ne_zero, zero_add] at e
    simp only [noLog_eq]
    rw [← e, avg, ofReal_integral_eq_lintegral_ofReal ((Sq.of_bd (bd_series J 1 (coef X))).sub h.two).int_sq
      (ae_of_all _ fun x => sq_nonneg _)]
    rfl
  have b : ∀ I, Bd fun X : Sample n => len I * (coef X I - step I f)^2 := fun I => ((bd_coef I).sub (.const _)).sq.smul _
  have bs : Bd fun X : Sample n => ∑ I ∈ words J, len I * (coef X I - step I f)^2 := Bd.sum _ b
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((bs.add (.const _)).integrable _) (ae_of_all _ fun X =>
    add_nonneg (Finset.sum_nonneg fun I _ => mul_nonneg (len_pos I).le (sq_nonneg _)) (res_nonneg _ _)),
    integral_add (bs.integrable _) (integrable_const _), integral_finsetSum _ fun I _ => (b I).integrable _]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, err]

/-- **Theorem 6** for the step at I. Here n |I| h is the mean count. -/
theorem err_le (h : SqDens f) (hn : 1 ≤ n) (I : Node) {x θ : ℝ} (hx : x = n * len I * height f I)
    (hθ : θ = (n:ℝ)^(4/3:ℝ) * len I ^ 2) :
    (n * len I)^2 * err f n I ≤ 8 * (price θ x * x) ∧
    (n * len I)^2 * err f n I ≤ 4096 * ((n * len I * step I f)^2 + x * min 1 x * Real.exp (-price θ x/64)) := by
  have := h.prob
  have hl := len_pos I
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨m1, m2⟩ := h.masses I
  have e : (n * len I)^2 * err f n I = ∫ X : Sample n, (used θ (hits X (lo I) + hits X (hi I)) (hits X (lo I) - hits X (hi I)) -
      n * len I * step I f)^2 ∂samples f n := by
    rw [err, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [coef, ← hθ]; field_simp
  rw [e]
  exact node_risk_all (n := n) (ν := law (Icc 0 1) f) measurableSet_Ico measurableSet_Ico (lo_hi I) (by rw [hθ]; positivity)
    (by rw [hx, ← mul_add, m1]; ring)
    (by rw [← mul_sub]; change _ = (n:ℝ) * ((law (Icc 0 1) f).real (lo I) - (law (Icc 0 1) f).real (hi I)); rw [m2]; ring)

/-- The energy below a level as a sum of squared Haar coefficients. -/
theorem rest_eq (N : ℕ) (h : Sq f) :
    ∑' I, (if I ∈ words N then 0 else ENNReal.ofReal (haar f I ^ 2)) = ENNReal.ofReal (res N f) := by
  have hs : ∀ M, ∑ I ∈ words M, haar f I ^ 2 = res 0 f - res M f := fun M => by
    have h1 := loss_eq M h (avg f) 0
    have h2 := dev h (avg f)
    have e : (fun x => (avg f + ∑ I ∈ words M, (0 : Node → ℝ) I * wave I x - f x)^2) = fun x => (f x - avg f)^2 := by
      funext x; simp; ring
    rw [e, h2] at h1
    simp only [Pi.zero_apply, zero_sub, neg_sq, ← haar_sq, sub_self, zero_pow two_ne_zero, zero_add] at h1
    linarith
  have ht : Filter.Tendsto (fun M => ∑ I ∈ words M, if I ∈ words N then 0 else ENNReal.ofReal (haar f I ^ 2)) Filter.atTop
      (nhds (∑' I, if I ∈ words N then 0 else ENNReal.ofReal (haar f I ^ 2))) :=
    CompleteLattice.summable.hasSum.comp words_tendsto
  refine tendsto_nhds_unique ht ?_
  have hlim : Filter.Tendsto (fun M => ENNReal.ofReal (res N f - res M f)) Filter.atTop (nhds (ENNReal.ofReal (res N f))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (rest_tendsto h).const_sub (res N f)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  have hsub : words N ⊆ words M := fun I hI => mem_words.2 ((mem_words.1 hI).trans_le hM)
  have e1 : ∀ I, (if I ∈ words N then 0 else ENNReal.ofReal (haar f I ^ 2)) =
      ENNReal.ofReal (haar f I ^ 2 - if I ∈ words N then haar f I ^ 2 else 0) := fun I => by split_ifs <;> simp
  simp only [e1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun I _ => by split_ifs <;> simp [sq_nonneg], Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, hs, hs]
  congr 1; ring

/-- **Theorem 6.** -/
theorem risk_le (h : SqDens f) (hn : 1 ≤ n) {τ : Node → ℝ}
    (hτ : ∀ I, τ I = price ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (n * len I * height f I)) :
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (4096 * ∑ I ∈ words (Nat.clog 2 (n^2)), (min (haar f I ^ 2) (τ I * (height f I / n)) +
        min 1 (n * len I * height f I) * Real.exp (-τ I/64) * (height f I / n))) +
      ∑' I, if I ∈ words (Nat.clog 2 (n^2)) then 0 else ENNReal.ofReal (haar f I ^ 2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [risk_eq h, rest_eq _ h.two]
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have hl := len_pos I
  have hh : 0 ≤ height f I := div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun x _ => h.nonneg x) hl.le
  obtain ⟨h1, h2⟩ := err_le h hn I rfl rfl
  rw [← hτ] at h1 h2
  have t0 : 0 ≤ τ I := by rw [hτ]; linarith [price_ge ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (n * len I * height f I)]
  have hm : 0 ≤ min 1 (n * len I * height f I) := le_min zero_le_one (by positivity)
  set m := min 1 (n * len I * height f I)
  have key : ∀ t, (n * len I)^2 * err f n I ≤ t → len I * err f n I ≤ t / (n^2 * len I) := fun t ht => by
    rw [le_div_iff₀ (by positivity)]; refine le_trans (le_of_eq ?_) ht; ring
  have k1 : len I * err f n I ≤ 8 * (τ I * (height f I / n)) := (key _ h1).trans_eq (by field_simp)
  have k2 : len I * err f n I ≤ 4096 * (haar f I ^ 2 + m * Real.exp (-τ I/64) * (height f I / n)) :=
    (key _ h2).trans_eq (by rw [haar_sq]; field_simp)
  have k3 : 0 ≤ m * Real.exp (-τ I/64) * (height f I / n) := by positivity
  have k4 : 0 ≤ τ I * (height f I / n) := by positivity
  rcases le_total (haar f I ^ 2) (τ I * (height f I / n)) with h | h
  · rw [min_eq_left h]; exact k2
  · rw [min_eq_right h]; linarith

end NoLog
