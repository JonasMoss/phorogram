module

public import FreeCuts.ToUniform

/-!
# A density with infinitely many notches

The density is 1, except on disjoint notches. In a notch it is 0 on the first and on the last
quarter, and it rises from 1 to 3 in between. So every notch keeps its mass, and the distribution
function is the identity outside the notches.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace FreeCuts

/-- The shape of a notch, scaled to [0,1], minus 1. -/
def shape (y : ℝ) : ℝ :=
  if y ∈ Ioo (0 : ℝ) 1 then (if y ∈ Icc (1/4 : ℝ) (3/4) then 4 * y - 1 else -1) - 0 else 0

/-- The shape on the interval `[J.1, J.2]`. -/
def notch (J : ℝ × ℝ) (x : ℝ) : ℝ := shape ((x - J.1) / (J.2 - J.1))

/-- The density 1 with notches. -/
def notched (J : ℕ → ℝ × ℝ) (x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then 1 + ∑' j, notch (J j) x else 0

/-- Short disjoint intervals inside (0,1). -/
structure Notches (J : ℕ → ℝ × ℝ) : Prop where
  lt : ∀ j, (J j).1 < (J j).2
  range : ∀ j, 0 < (J j).1 ∧ (J j).2 < 1
  disjoint : ∀ i j, i ≠ j → (J i).2 < (J j).1 ∨ (J j).2 < (J i).1
  summable : Summable fun j => (J j).2 - (J j).1

variable {J : ℕ → ℝ × ℝ} {K : ℝ × ℝ} {x y : ℝ} {j : ℕ}

theorem shape_bound (y : ℝ) : -1 ≤ shape y ∧ shape y ≤ 2 := by
  unfold shape
  split_ifs with h1 h2
  · constructor <;> linarith [h2.1, h2.2]
  · norm_num
  · norm_num

theorem shape_meas : Measurable shape := by
  unfold shape
  exact Measurable.ite measurableSet_Ioo (((Measurable.ite measurableSet_Icc (by fun_prop)
    measurable_const)).sub measurable_const) measurable_const

theorem notch_meas (K : ℝ × ℝ) : Measurable (notch K) := shape_meas.comp (by fun_prop)

theorem notch_zero (hK : K.1 < K.2) (hx : x ∉ Ioo K.1 K.2) : notch K x = 0 := by
  have h : 0 < K.2 - K.1 := sub_pos.2 hK
  unfold notch shape
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rw [lt_div_iff₀ h] at h1
  rw [div_lt_iff₀ h] at h2
  exact hx ⟨by linarith, by linarith⟩

theorem shape_integral : ∫ y in (0:ℝ)..1, shape y = 0 := by
  have hi : ∀ a b, IntervalIntegrable shape volume a b := fun a b => by
    refine (intervalIntegrable_const (c := (2:ℝ))).mono_fun shape_meas.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have := shape_bound y
    simp only [Real.norm_eq_abs, abs_two]
    exact abs_le.2 ⟨by linarith, this.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/4)) (hi (1/4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1/4) (3/4)) (hi (3/4) 1)]
  have e1 : ∫ y in (0:ℝ)..(1/4), shape y = ∫ y in (0:ℝ)..(1/4), (-1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun y hy => ?_
    unfold shape
    rw [ite_eq_left ⟨hy.1, by linarith [hy.2]⟩,
      ite_eq_right fun h => absurd h.1 (not_le.2 hy.2)]; norm_num
  have e2 : ∫ y in (1/4:ℝ)..(3/4), shape y = ∫ y in (1/4:ℝ)..(3/4), (4 * y - 1) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun y hy => ?_
    unfold shape
    rw [ite_eq_left ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      ite_eq_left ⟨hy.1.le, hy.2.le⟩, sub_zero]
  have e3 : ∫ y in (3/4:ℝ)..1, shape y = ∫ y in (3/4:ℝ)..1, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun y hy => ?_
    unfold shape
    rw [ite_eq_left ⟨by linarith [hy.1], hy.2⟩,
      ite_eq_right fun h => absurd h.2 (not_le.2 hy.1)]; norm_num
  have e4 : ∫ y in (1/4:ℝ)..(3/4), 4 * y = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have e5 : IntervalIntegrable (fun y : ℝ => 4 * y) volume (1/4) (3/4) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e1, e2, e3, intervalIntegral.integral_sub e5 intervalIntegrable_const, e4]
  simp only [intervalIntegral.integral_const]
  norm_num

theorem notch_integrable (K : ℝ × ℝ) (a b : ℝ) : IntervalIntegrable (notch K) volume a b := by
  refine (intervalIntegrable_const (c := (2:ℝ))).mono_fun (notch_meas K).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have := shape_bound ((y - K.1) / (K.2 - K.1))
  simp only [Real.norm_eq_abs, abs_two, notch]
  exact abs_le.2 ⟨by linarith, this.2⟩

/-- A notch keeps its mass. -/
theorem notch_integral (hK : K.1 < K.2) : ∫ x in K.1..K.2, notch K x = 0 := by
  have h : K.2 - K.1 ≠ 0 := (sub_pos.2 hK).ne'
  unfold notch
  have := intervalIntegral.integral_comp_div_sub (a := K.1) (b := K.2) shape h (K.1 / (K.2 - K.1))
  simp only [← sub_div] at this
  rw [this, sub_self, zero_div, div_self h, shape_integral, smul_zero]

/-- The primitive of a notch vanishes at every place outside of it. -/
theorem notch_primitive (hK : K.1 < K.2) (h0 : 0 ≤ K.1) (hx : 0 ≤ x) (h : x ∉ Ioo K.1 K.2) :
    ∫ y in (0:ℝ)..x, notch K y = 0 := by
  have z : ∀ a b : ℝ, a ≤ b → (b ≤ K.1 ∨ K.2 ≤ a) → ∫ y in a..b, notch K y = 0 := by
    intro a b hab hh
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0:ℝ)) hab,
      intervalIntegral.integral_zero]
    intro y hy
    refine notch_zero hK fun hy' => ?_
    rcases hh with h1 | h1 <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
  by_cases h1 : x ≤ K.1
  · exact z 0 x hx (.inl h1)
  · have h2 : K.2 ≤ x := by by_contra hc; exact h ⟨not_le.1 h1, not_le.1 hc⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (notch_integrable K 0 K.1)
      (notch_integrable K K.1 x), ← intervalIntegral.integral_add_adjacent_intervals
      (notch_integrable K K.1 K.2) (notch_integrable K K.2 x), z 0 K.1 h0 (.inl le_rfl),
      z K.2 x h2 (.inr le_rfl), notch_integral hK]
    norm_num

namespace Notches

/-- At most one notch contains a given place. -/
theorem unique (h : Notches J) {i : ℕ} (hi : x ∈ Icc (J i).1 (J i).2) (hj : j ≠ i) :
    x ∉ Icc (J j).1 (J j).2 := fun hx => by
  rcases h.disjoint i j hj.symm with h1 | h1 <;> linarith [hi.1, hi.2, hx.1, hx.2]

theorem sum_eq (h : Notches J) {i : ℕ} (hi : x ∈ Icc (J i).1 (J i).2) :
    ∑' j, notch (J j) x = notch (J i) x :=
  tsum_eq_single i fun _ hj => notch_zero (h.lt _) fun hx =>
    h.unique hi hj (Ioo_subset_Icc_self hx)

theorem sum_zero (h : Notches J) (hx : ∀ j, x ∉ Ioo (J j).1 (J j).2) :
    ∑' j, notch (J j) x = 0 := by
  simp [fun j => notch_zero (h.lt j) (hx j)]

/-- Outside the notches the density is 1. -/
theorem eq_one (h : Notches J) (h01 : x ∈ Icc (0:ℝ) 1) (hx : ∀ j, x ∉ Ioo (J j).1 (J j).2) :
    notched J x = 1 := by
  rw [notched, ite_eq_left h01, h.sum_zero hx, add_zero]

theorem mem_Icc (h : Notches J) (hx : x ∈ Icc (J j).1 (J j).2) : x ∈ Icc (0:ℝ) 1 :=
  ⟨(h.range j).1.le.trans hx.1, hx.2.trans (h.range j).2.le⟩

theorem eq_notch (h : Notches J) (hx : x ∈ Icc (J j).1 (J j).2) :
    notched J x = 1 + notch (J j) x := by
  rw [notched, ite_eq_left (h.mem_Icc hx), h.sum_eq hx]

/-- The dips. -/
theorem eq_zero (h : Notches J) (hx : x ∈ Ioo (J j).1 (J j).2)
    (hd : x < (J j).1 + ((J j).2 - (J j).1) / 4 ∨ (J j).2 - ((J j).2 - (J j).1) / 4 < x) :
    notched J x = 0 := by
  have hl : 0 < (J j).2 - (J j).1 := sub_pos.2 (h.lt j)
  rw [h.eq_notch (Ioo_subset_Icc_self hx), notch, shape, ite_eq_left, ite_eq_right]
  · norm_num
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ hl] at h1
    rw [div_le_iff₀ hl] at h2
    rcases hd with h3 | h3 <;> linarith
  · constructor
    · exact div_pos (sub_pos.2 hx.1) hl
    · rw [div_lt_one hl]; linarith [hx.2]

/-- The ramps. -/
theorem eq_ramp (h : Notches J) (h1 : (J j).1 + ((J j).2 - (J j).1) / 4 ≤ x)
    (h2 : x ≤ (J j).2 - ((J j).2 - (J j).1) / 4) :
    notched J x = 4 * ((x - (J j).1) / ((J j).2 - (J j).1)) := by
  have hl : 0 < (J j).2 - (J j).1 := sub_pos.2 (h.lt j)
  rw [h.eq_notch ⟨by linarith, by linarith⟩, notch, shape, ite_eq_left, ite_eq_left]
  · ring
  · constructor
    · rw [le_div_iff₀ hl]; linarith
    · rw [div_le_iff₀ hl]; linarith
  · constructor
    · exact div_pos (by linarith) hl
    · rw [div_lt_one hl]; linarith

theorem bound (h : Notches J) (x : ℝ) : 0 ≤ notched J x ∧ notched J x ≤ 3 := by
  by_cases h01 : x ∈ Icc (0:ℝ) 1
  · by_cases hx : ∃ j, x ∈ Ioo (J j).1 (J j).2
    · obtain ⟨j, hj⟩ := hx
      rw [h.eq_notch (Ioo_subset_Icc_self hj)]
      have := shape_bound ((x - (J j).1) / ((J j).2 - (J j).1))
      unfold notch; constructor <;> linarith
    · push Not at hx; rw [h.eq_one h01 hx]; norm_num
  · rw [notched, ite_eq_right h01]; norm_num

theorem hasSum (h : Notches J) (x : ℝ) : HasSum (fun j => notch (J j) x) (∑' j, notch (J j) x) := by
  refine Summable.hasSum ?_
  by_cases hx : ∃ j, x ∈ Ioo (J j).1 (J j).2
  · obtain ⟨i, hi⟩ := hx
    exact (hasSum_single i fun j hj => notch_zero (h.lt j) fun hx =>
      h.unique (Ioo_subset_Icc_self hi) hj (Ioo_subset_Icc_self hx)).summable
  · push Not at hx
    simp [fun j => notch_zero (h.lt j) (hx j)]

theorem meas (h : Notches J) : Measurable (notched J) := by
  have : Measurable fun x => ∑' j, notch (J j) x :=
    measurable_of_tendsto_metrizable (f := fun N x => ∑ j ∈ Finset.range N, notch (J j) x)
      (fun N => Finset.measurable_sum _ fun j _ => notch_meas _)
      (tendsto_pi_nhds.2 fun x => (h.hasSum x).tendsto_sum_nat)
  exact Measurable.ite measurableSet_Icc (measurable_const.add this) measurable_const

/-- **Outside the notches the distribution function is the identity.** -/
theorem cdf_eq (h : Notches J) (h01 : x ∈ Icc (0:ℝ) 1) (hx : ∀ j, x ∉ Ioo (J j).1 (J j).2) :
    cdf (notched J) x = x := by
  have h1 : cdf (notched J) x = ∫ y in (0:ℝ)..x, (1 + ∑' j, notch (J j) y) := by
    refine intervalIntegral.integral_congr_Ioo_of_le h01.1 fun y hy => ?_
    rw [notched, ite_eq_left ⟨hy.1.le, hy.2.le.trans h01.2⟩]
  have hb : ∀ y, ‖∑' j, notch (J j) y‖ ≤ 2 := fun y => by
    by_cases hy : ∃ j, y ∈ Ioo (J j).1 (J j).2
    · obtain ⟨j, hj⟩ := hy
      rw [h.sum_eq (Ioo_subset_Icc_self hj), Real.norm_eq_abs, abs_le]
      have := shape_bound ((y - (J j).1) / ((J j).2 - (J j).1))
      unfold notch; constructor <;> linarith
    · push Not at hy; rw [h.sum_zero hy]; norm_num
  have h2 : HasSum (fun j => ∫ y in (0:ℝ)..x, notch (J j) y)
      (∫ y in (0:ℝ)..x, ∑' j, notch (J j) y) := by
    have ht : Tendsto (fun N => ∫ y in (0:ℝ)..x, ∑ j ∈ Finset.range N, notch (J j) y) atTop
        (𝓝 (∫ y in (0:ℝ)..x, ∑' j, notch (J j) y)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
        (Eventually.of_forall fun N =>
          (Finset.measurable_sum _ fun j _ => notch_meas _).aestronglyMeasurable) ?_
        intervalIntegrable_const
        (Eventually.of_forall fun y _ => (h.hasSum y).tendsto_sum_nat)
      refine Eventually.of_forall fun N => Eventually.of_forall fun y _ => ?_
      by_cases hy : ∃ i, i < N ∧ y ∈ Ioo (J i).1 (J i).2
      · obtain ⟨i, hiN, hi⟩ := hy
        rw [Finset.sum_eq_single i, Real.norm_eq_abs, abs_le]
        · have := shape_bound ((y - (J i).1) / ((J i).2 - (J i).1))
          unfold notch; constructor <;> linarith
        · exact fun j _ hj => notch_zero (h.lt j) fun hy' =>
            h.unique (Ioo_subset_Icc_self hi) hj (Ioo_subset_Icc_self hy')
        · exact fun hc => absurd (Finset.mem_range.2 hiN) hc
      · push Not at hy
        rw [Finset.sum_eq_zero fun j hj => notch_zero (h.lt j) (hy j (Finset.mem_range.1 hj))]
        norm_num
    have hz : ∀ j, ∫ y in (0:ℝ)..x, notch (J j) y = 0 := fun j =>
      notch_primitive (h.lt j) (h.range j).1.le h01.1 (hx j)
    have hz2 : ∀ N, ∫ y in (0:ℝ)..x, ∑ j ∈ Finset.range N, notch (J j) y = 0 := fun N => by
      rw [intervalIntegral.integral_finsetSum fun j _ => notch_integrable _ _ _]
      exact Finset.sum_eq_zero fun j _ => hz j
    simp only [hz2] at ht
    have h0 := tendsto_nhds_unique ht tendsto_const_nhds
    rw [h0]
    simp [hz]
  have h3 : ∫ y in (0:ℝ)..x, ∑' j, notch (J j) y = 0 := by
    refine h2.unique ?_
    simp [fun j => notch_primitive (h.lt j) (h.range j).1.le h01.1 (hx j)]
  have hm : Measurable fun x => ∑' j, notch (J j) x :=
    measurable_of_tendsto_metrizable (f := fun N x => ∑ j ∈ Finset.range N, notch (J j) x)
      (fun N => Finset.measurable_sum _ fun j _ => notch_meas _)
      (tendsto_pi_nhds.2 fun x => (h.hasSum x).tendsto_sum_nat)
  rw [h1, intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegrable_const (c := (2:ℝ))).mono_fun hm.aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using hb y)), h3]
  simp

theorem isDensity (h : Notches J) : IsDensity (notched J) where
  meas := h.meas
  nonneg x := (h.bound x).1
  outside x hx := by rw [notched, ite_eq_right hx]
  integrable := by
    have h1 : IntegrableOn (notched J) (Icc 0 1) :=
      Measure.integrableOn_of_bounded (M := 3) (by simp) h.meas.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.bound x).1]; exact (h.bound x).2)
    exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
      by_contra hc; exact hx (by rw [notched, ite_eq_right hc])).1 h1
  total := by
    have := h.cdf_eq (x := 1) ⟨zero_le_one, le_rfl⟩ fun j hj =>
      absurd hj.2 (not_lt.2 (h.range j).2.le)
    exact this

/-- If every interval meets a notch, the density equals a positive constant on no interval. -/
theorem not_flat (h : Notches J)
    (hd : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ j, (Ioo x y ∩ Icc (J j).1 (J j).2).Nonempty)
    {a b v : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hv : 0 < v) :
    ¬ ∀ x ∈ Ioo a b, notched J x = v := by
  intro hc
  obtain ⟨j, z, hz, hz'⟩ := hd a b ha hab hb
  have hl : 0 < (J j).2 - (J j).1 := sub_pos.2 (h.lt j)
  -- an interval inside both
  have h1 : max a (J j).1 < min b (J j).2 := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, hz.1.trans_le hz'.2⟩, ⟨hz'.1.trans_lt hz.2, h.lt j⟩⟩
  obtain ⟨p, hp1, hp2⟩ := exists_between h1
  obtain ⟨q, hq1, hq2⟩ := exists_between hp2
  rw [max_lt_iff] at hp1
  rw [lt_min_iff] at hp2 hq2
  have ramp : ∀ x, x ∈ Ioo a b → x ∈ Ioo (J j).1 (J j).2 →
      (J j).1 + ((J j).2 - (J j).1) / 4 ≤ x ∧ x ≤ (J j).2 - ((J j).2 - (J j).1) / 4 := by
    intro x hx hx'
    by_contra hcc
    have : notched J x = 0 := h.eq_zero hx' (by
      by_contra h5; push Not at h5; exact hcc h5)
    rw [hc x hx] at this; exact hv.ne' this
  have hp := ramp p ⟨hp1.1, hp2.1⟩ ⟨hp1.2, hp2.2⟩
  have hq := ramp q ⟨hp1.1.trans hq1, hq2.1⟩ ⟨hp1.2.trans hq1, hq2.2⟩
  have e1 := hc p ⟨hp1.1, hp2.1⟩
  have e2 := hc q ⟨hp1.1.trans hq1, hq2.1⟩
  rw [h.eq_ramp hp.1 hp.2] at e1
  rw [h.eq_ramp hq.1 hq.2, ← e1] at e2
  have : (p - (J j).1) / ((J j).2 - (J j).1) < (q - (J j).1) / ((J j).2 - (J j).1) :=
    div_lt_div_of_pos_right (by linarith) hl
  linarith

end Notches

end FreeCuts
