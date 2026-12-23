module

public import SharpCount.UnitSmall
public import SharpCount.UnitBump

/-! Lemma 5(1). The number of up-crossings of u + h, averaged over h with the triangular kernel,
is the tube mass of u up to a small error. By `level_event` the number hardly depends on h. So the
number of up-crossings of u itself is close to the tube mass. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {ε a y δ c : ℝ} {m : ℕ} {s : Finset ℝ} {u v : ℝ → ℝ}

/-- A jump is an up-crossing of u + h exactly if h lies in an interval of length ε. -/
theorem ups_translate (ε : ℝ) (s : Finset ℝ) (u : ℝ → ℝ) (h : ℝ) :
    (unitUps ε 0 s (fun t => u t + h) univ : ℝ) = ∑ t ∈ s,
      (Ico (preState ε s t - u t) (preState ε s t - u t + ε)).indicator (fun _ => (1:ℝ)) h := by
  rw [unitUps_eq, ← sum_ind]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [indicator, mem_univ, true_and, true_or, and_true]
  congr 1
  simp only [mem_Ioc, mem_Ico, eq_iff_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Averaging the number of up-crossings over translates, first form. -/
theorem average_ups (ha : 0 < a) (he : 0 < ε) (s : Finset ℝ) (u : ℝ → ℝ) :
    Integrable (fun h => tri a h * (ε * unitUps ε 0 s (fun t => u t + h) univ)) ∧
    |(∫ h, tri a h * (ε * unitUps ε 0 s (fun t => u t + h) univ)) -
      ε^2 * ∑ t ∈ s, tri a (preState ε s t - u t)| ≤ ε^2 * s.card * (ε/a^2) := by
  let I (t : ℝ) := Ico (preState ε s t - u t) (preState ε s t - u t + ε)
  have h1 : (fun h => tri a h * (ε * unitUps ε 0 s (fun t => u t + h) univ)) =
      fun h => ∑ t ∈ s, ε * (I t).indicator (tri a) h := by
    funext h
    rw [ups_translate, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hh : h ∈ I t
    · rw [indicator_of_mem hh, indicator_of_mem hh]; ring
    · rw [indicator_of_notMem hh, indicator_of_notMem hh]; ring
  have h2 (t : ℝ) (_ : t ∈ s) : Integrable (fun h => ε * (I t).indicator (tri a) h) :=
    ((bump_integrable ha).indicator measurableSet_Ico).const_mul ε
  rw [h1]
  refine ⟨integrable_finsetSum _ h2, ?_⟩
  rw [integral_finsetSum _ h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul s _ (ε * (ε^2/a^2)) fun t _ => ?_).trans (le_of_eq ?_)
  · rw [integral_const_mul, integral_indicator measurableSet_Ico,
      show ε^2 * tri a (preState ε s t - u t) = ε * (ε * tri a (preState ε s t - u t)) by ring,
      ← mul_sub, abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (bump_short ha he.le _) he.le
  · rw [nsmul_eq_mul]; ring

/-- If the number is within δ of c for all small translates, then so is the average. -/
theorem average_near (ha : 0 < a) (he : 0 < ε)
    (h : ∀ b, |b| ≤ a → |ε * unitUps ε 0 s (fun t => u t + b) univ - c| ≤ δ) :
    |(∫ h, tri a h * (ε * unitUps ε 0 s (fun t => u t + h) univ)) - c| ≤ δ := by
  have h0 := (average_ups ha he s u).1
  have h1 : (∫ h, tri a h * (ε * unitUps ε 0 s (fun t => u t + h) univ)) - c =
      ∫ h, tri a h * (ε * unitUps ε 0 s (fun t => u t + h) univ) - tri a h * c := by
    rw [integral_sub h0 ((bump_integrable ha).mul_const c), integral_mul_const,
      bump_integral ha, one_mul]
  rw [h1]
  have h2 : ∫ h, tri a h * δ = δ := by rw [integral_mul_const, bump_integral ha, one_mul]
  have h3 (b : ℝ) : ‖tri a b * (ε * unitUps ε 0 s (fun t => u t + b) univ) - tri a b * c‖ ≤
      tri a b * δ := by
    rw [← mul_sub, norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg ha b)]
    rcases le_or_gt |b| a with hb | hb
    · exact mul_le_mul_of_nonneg_left (h b hb) (bump_nonneg ha b)
    · rw [bump_eq_zero ha hb.le, zero_mul, zero_mul]
  exact (norm_integral_le_of_norm_le ((bump_integrable ha).mul_const δ)
    (Eventually.of_forall h3)).trans_eq h2

theorem card_le (he : 0 < ε) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hb : |preState ε s 1| ≤ 8*y)
    (he1 : ε ≤ 1) : ε^2 * s.card ≤ 8*|y| + 1 := by
  have h1 : preState ε s 1 = ε * s.card - 1/ε := by
    unfold preState
    rw [Finset.sum_congr rfl fun t ht => ite_eq_left (hs t ht).2]
    simp
  have h2 : ε^2 * s.card = ε * preState ε s 1 + 1 := by rw [h1]; field_simp; ring
  have h3 := (abs_le.mp (hb.trans (mul_le_mul_of_nonneg_left (le_abs_self y) (by norm_num)))).2
  have h4 : 0 ≤ 8*|y| := by positivity
  rw [h2]
  nlinarith

theorem tube_integrable (ha : 0 < a) (hu : ContinuousOn u (Icc 0 1)) (ε : ℝ) (s : Finset ℝ) :
    IntervalIntegrable (fun t => tri a (preState ε s t - u t)) volume 0 1 := by
  refine (intervalIntegrable_const (c := 1/a)).mono_fun ?_ (Eventually.of_forall fun t => ?_)
  · rw [uIoc_of_le zero_le_one]
    have h1 : AEStronglyMeasurable u (volume.restrict (Ioc 0 1)) :=
      (hu.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact (bump_continuous a).comp_aestronglyMeasurable
      ((measurable_preState ε s).aestronglyMeasurable.sub h1)
  · change |tri a _| ≤ |1/a|
    rw [abs_of_pos (one_div_pos.mpr ha)]
    exact bump_abs ha _

/-- Replacing the curve by a rounding changes the compensated tube test little. -/
theorem tube_test_rounding (ha : 0 < a) (he : 0 < ε) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (hu : HasEnergyOn u 0 1 1) {j : ℕ} (hv : Rounded u j v) :
    |ε * realization ε s (fun t => tri a (preState ε s t - u t)) -
      ε * realization ε s (fun t => tri a (preState ε s t - v t))| ≤
        (ε^2 * s.card + 1) * (width j/a^2) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |tri a (preState ε s t - u t) - tri a (preState ε s t - v t)| ≤ width j/a^2 := by
    refine (bump_lipschitz ha _ _).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg a))
    rw [show preState ε s t - u t - (preState ε s t - v t) = -(u t - v t) by ring, abs_neg]
    exact hv.approx t ht
  have i1 := tube_integrable ha hu.continuousOn ε s
  have i2 : IntervalIntegrable (fun t => tri a (preState ε s t - v t)) volume 0 1 := by
    have h1 := (hv.rule_integrable (g := fun x => a * tri a x) hu
      ((bump_continuous a).measurable.const_mul a) (fun x => ⟨mul_nonneg ha.le (bump_nonneg ha x),
        (mul_le_mul_of_nonneg_left (bump_le ha x) ha.le).trans_eq (by field_simp)⟩)
      (measurable_preState ε s)).const_mul (1/a)
    refine h1.congr fun t _ => ?_
    field_simp
  rw [← mul_sub, ← realization_sub i1 i2]
  unfold realization
  rw [show ∀ A B : ℝ, ε * (ε * A - B/ε) = ε^2 * A - B by intro A B; field_simp]
  refine (abs_sub _ _).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ?_ ?_
  · rw [abs_mul, abs_of_nonneg (sq_nonneg ε), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul s _ _ fun t ht =>
      hd t (Ico_subset_Icc_self (hs t ht))).trans_eq (nsmul_eq_mul _ _)
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t => tri a (preState ε s t - u t) - tri a (preState ε s t - v t))
      (C := width j/a^2) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact hd t (Ioc_subset_Icc_self ht))
    simpa using this

/-- The smooth test against a rounding, on the event of `cell_event`. -/
theorem tube_test_cell (ha : 0 < a) (he : 0 < ε) {B : ℝ}
    (h : |realization ε s (fun t => ind univ t * (a * tri a (preState ε s t - v t)))| ≤ B) :
    |ε * realization ε s (fun t => tri a (preState ε s t - v t))| ≤ ε/a * B := by
  have h1 : realization ε s (fun t => ind univ t * (a * tri a (preState ε s t - v t))) =
      a * realization ε s (fun t => tri a (preState ε s t - v t)) := by
    unfold realization
    simp only [ind_univ, one_mul]
    rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]; ring
  rw [h1, abs_mul, abs_of_pos ha] at h
  rw [abs_mul, abs_of_pos he, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mpr (by linarith)) he.le

universe w

/-- Lemma 5(1): up-crossings are tube mass, for all curves of energy one at once. -/
theorem unit_tube {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      |ε * unitUps ε 0 (τ ω) u univ -
        ∫ s in (0:ℝ)..1, tri a (preState ε (τ ω) s - u s)| ≤ δ := by
  obtain ⟨θ, y, m, hθ, hy, h⟩ := level_event.{w} (show 0 < δ/8 by positivity) (half_pos hν)
  obtain ⟨ε₁, hε₁, h⟩ := h m le_rfl
  have hwm := width_pos m
  have hy0 : 0 < y := by linarith
  refine ⟨min (width m/4) 1, by positivity, fun a ha haa => ?_⟩
  obtain ⟨ha1, ha2⟩ := le_min_iff.mp haa
  -- a scale for the finite net
  obtain ⟨j, hj⟩ : ∃ j : ℕ, width j < δ/8 * a^2 / (8*y+2) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_lt_const (by positivity)).exists
  let N : ℝ := 2^(2*j+5)
  have hN : 0 < N := by positivity
  let K := ⌈8*(8*y+2+1)/width j⌉₊
  obtain ⟨x, hx1, hx⟩ := exp_small (N*((2*K+1)*2)) (half_pos hν)
  have hx0 := zero_lt_one.trans_le hx1
  let B := N * boundary 1 1 x
  have hB : 0 < B := by unfold B boundary; positivity
  refine ⟨min ε₁ (min (δ/8 * a / B) (δ/8 * a^2 / (8*y+1))), by positivity, ?_⟩
  intro Ω _ P _ ε τ hM hsmall
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨he₂, he₃⟩ := lt_min_iff.mp he₂
  have he := hM.positive
  have hg1 (t : ℝ) : |a * tri a t| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (bump_abs ha t) ha.le).trans_eq (by field_simp)
  have hgc : Continuous (fun t => a * tri a t) := continuous_const.mul (bump_continuous a)
  obtain ⟨G, g1, p1, q1⟩ := h hM he₁ univ weight_univ
  obtain ⟨S, g2, p2, q2⟩ := cell_event (δ := 1) hM weight_univ MeasurableSet.univ one_pos
    (by simp) hx0 (fewBreaks_of_continuous hgc) hgc.measurable hg1 j K
  refine ⟨G ∩ S, g1.inter g2, ?_, ?_⟩
  · rw [compl_inter]
    have := measureReal_union_le (μ := P) Gᶜ Sᶜ
    change _ ≤ N * _ at p2
    linarith
  rintro ω ⟨a1, a2⟩ u hu
  obtain ⟨hτ, hb, h1⟩ := q1 ω a1
  by_cases hit : ∃ p ∈ Icc (0:ℝ) 1, |preState ε (τ ω) p - u p| ≤ 1
  swap
  · push Not at hit
    have h2 : unitUps ε 0 (τ ω) u univ = 0 := by
      by_contra hn
      obtain ⟨t, ht, h2⟩ := exists_ups hn
      refine (hit t (Ico_subset_Icc_self (hτ t ht))).not_ge ?_
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2, hM.small]
    have h3 : (∫ s in (0:ℝ)..1, tri a (preState ε (τ ω) s - u s)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le zero_le_one] at ht
        exact bump_eq_zero ha (ha2.trans (hit t ht).le)
    rw [h2, h3]; simpa using hδ.le
  obtain ⟨p, hp, hp'⟩ := hit
  have hub := curve_bound hu hb hp hp'
  -- the coarse quantity c
  obtain ⟨v, hv, hv1⟩ := exists_rounded_strong hu m
  obtain ⟨v', hv', hv1'⟩ := exists_rounded_strong (energy_reflect hu (preState ε (τ ω) 1)) m
  let c := edge ε (τ ω) univ 0 v v'
  have near (b : ℝ) (hb : |b| ≤ width m/4) :
      |ε * unitUps ε 0 (τ ω) (fun t => u t + b) univ - c| ≤ δ/8 := by
    have h2 := h1 u hu v v' hv hv1 hv' hv1' b hb
    have h3 : (unitUps ε θ (τ ω) (fun t => u t + b) univ : ℝ) ≤
        unitUps ε 0 (τ ω) (fun t => u t + b) univ := by
      exact_mod_cast unitUps_anti hθ.le hθ he.le
    have h4 := mul_le_mul_of_nonneg_left h3 he.le
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have e0 := abs_le.mp (near 0 (by rw [abs_zero]; positivity))
  simp only [add_zero] at e0
  have e1 := abs_le.mp (average_near ha he fun b hb => near b (hb.trans ha1))
  have hcard : ε^2 * (τ ω).card ≤ 8*y+1 := by
    have := card_le he hτ (hb 1 (right_mem_Icc.mpr zero_le_one)) hM.small
    rwa [abs_of_pos hy0] at this
  have e2 := abs_le.mp (average_ups ha he (τ ω) u).2
  have e2' : ε^2 * (τ ω).card * (ε/a^2) ≤ δ/8 := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    rw [lt_div_iff₀ (by positivity)] at he₃
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  -- the compensated tube test
  obtain ⟨f, hf, hf1⟩ := exists_rounded_strong hu j
  have e3 := abs_le.mp (tube_test_rounding ha he hτ hu hf)
  have e3' : (ε^2 * (τ ω).card + 1) * (width j/a^2) ≤ δ/8 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : _ ≤ 8*y+2)
      (div_nonneg (width_pos j).le (sq_nonneg a))).trans ?_
    rw [lt_div_iff₀ (by positivity)] at hj
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have e4 := tube_test_cell ha he ((q2 ω a2).2 u f hu hf (grid_bound j _ hf1 hub))
  have e4' : ε/a * (2^(2*j+5) * boundary ε 1 x) ≤ δ/8 := by
    have h2 : boundary ε 1 x ≤ boundary 1 1 x := by
      unfold boundary; gcongr; exact hM.small
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hN.le)
      (div_nonneg he.le ha.le)).trans ?_
    rw [lt_div_iff₀ hB] at he₂
    change ε/a*B ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    exact he₂.le
  have e4 := abs_le.mp (e4.trans e4')
  have e5 : ε * realization ε (τ ω) (fun t => tri a (preState ε (τ ω) t - u t)) =
      ε^2 * (∑ t ∈ τ ω, tri a (preState ε (τ ω) t - u t)) -
        ∫ t in (0:ℝ)..1, tri a (preState ε (τ ω) t - u t) := by
    unfold realization; field_simp
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

end OracleCount.SharpCount
