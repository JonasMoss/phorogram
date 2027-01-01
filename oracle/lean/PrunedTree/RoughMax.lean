import PrunedTree.RoughPower

/-! # The dyadic maximal function

For a dyadic interval I let `steep` be (b(f²) / |I|^(3/2))^(2/3), and let `peak` at x be the largest value over the
intervals of the levels up to J that contain x. If V_p(f²) ≤ W with p > 2/3, the integral of `peak` is at most a
constant times 1 + W^(2/(3p)). The constant does not depend on J. For this the largest intervals with `steep` above y
are disjoint (`weak_type`). -/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace OracleCount.PrunedTree.Good
open RoughRisk (Family RoughLE)

variable {f : ℝ → ℝ} {p W : ℝ} {J : ℕ}

def steep (f : ℝ → ℝ) (i : ℕ × ℕ) : ℝ := 2^i.1 * wild f i ^ (1/3:ℝ)

/-- The number of the interval of level j that contains x. -/
def num (j : ℕ) (x : ℝ) : ℕ := ⌈x*2^j⌉₊ - 1

/-- The largest slope over the intervals that contain x. -/
def peak (f : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ := (range (J+1)).sup' nonempty_range_add_one fun j => steep f (j, num j x)

theorem steep_nonneg (i : ℕ × ℕ) : 0 ≤ steep f i := by
  have : 0 ≤ wild f i := SharpRisk.bias_nonneg (by gcongr; linarith)
  rw [steep]; positivity

theorem peak_nonneg (x : ℝ) : 0 ≤ peak f J x :=
  (steep_nonneg _).trans (le_sup' (fun j => steep f (j, num j x)) (mem_range.mpr (Nat.succ_pos J)))

theorem steep_le_peak {j k : ℕ} (hj : j ≤ J) {x : ℝ} (hx : x ∈ cell (j,k)) : steep f (j,k) ≤ peak f J x := by
  have h := le_sup' (fun j => steep f (j, num j x)) (mem_range.mpr (Nat.lt_succ_of_le hj))
  rwa [show num j x = k from number_eq hx] at h

theorem peak_meas : Measurable (peak f J) := by
  have h : Measurable ((range (J+1)).sup' nonempty_range_add_one fun j x => steep f (j, num j x)) :=
    Finset.measurable_sup' _ fun j _ => (measurable_of_countable fun k : ℕ => steep f (j, k-1)).comp
      (Nat.measurable_ceil.comp (measurable_id.mul_const _))
  convert h using 1
  funext x; rw [Finset.sup'_apply]; rfl

theorem peak_bounded : ∃ M, ∀ x ∈ Set.Ioc (0:ℝ) 1, peak f J x ≤ M := by
  refine ⟨∑ j ∈ range (J+1), ∑ k ∈ range (2^j), steep f (j,k), fun x hx => sup'_le _ _ fun j hj => ?_⟩
  obtain ⟨k, hk, hxk⟩ := exists_cell j hx
  rw [show num j x = k from number_eq hxk]
  exact (single_le_sum (f := fun k => steep f (j,k)) (fun _ _ => steep_nonneg _) (mem_range.mpr hk)).trans
    (single_le_sum (f := fun j => ∑ k ∈ range (2^j), steep f (j,k))
      (fun _ _ => sum_nonneg fun _ _ => steep_nonneg _) hj)

theorem peak_int : IntegrableOn (peak f J) (Set.Ioc 0 1) := by
  obtain ⟨M, hM⟩ := peak_bounded (f := f) (J := J)
  refine Measure.integrableOn_of_bounded (M := M) (by simp) peak_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (peak_nonneg x)]; exact hM x hx

theorem cell_up (j l k : ℕ) : cell (j+l, k) ⊆ cell (j, k/2^l) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    have h1 : cell (j+l+1, k) ⊆ cell (j+l, k/2) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have : k = 2*(k/2) := by omega
        conv_lhs => rw [this]
        exact left_sub _ _
      · have : k = 2*(k/2)+1 := by omega
        conv_lhs => rw [this]
        exact right_sub _ _
    have h2 := h1.trans (ih (k/2))
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at h2

open Classical in
/-- The largest intervals with a slope above y. -/
def tops (f : ℝ → ℝ) (J : ℕ) (y : ℝ) : Finset (ℕ × ℕ) :=
  {i ∈ (range (J+1)).biUnion fun j => (range (2^j)).image (Prod.mk j) |
    y < steep f i ∧ ∀ j l, j + l = i.1 → l ≠ 0 → steep f (j, i.2/2^l) ≤ y}

theorem mem_tops {y : ℝ} {j k : ℕ} : (j,k) ∈ tops f J y ↔ (j < J+1 ∧ k < 2^j) ∧
    y < steep f (j,k) ∧ ∀ a l, a + l = j → l ≠ 0 → steep f (a, k/2^l) ≤ y := by
  simp [tops, and_assoc]

theorem tops_eq {y x : ℝ} {i i' : ℕ × ℕ} (h : i ∈ tops f J y) (h' : i' ∈ tops f J y) (hx : x ∈ cell i)
    (hx' : x ∈ cell i') : i = i' := by
  wlog hle : i.1 ≤ i'.1 generalizing i i'
  · exact (this h' h hx' hx (by omega)).symm
  obtain ⟨j, k⟩ := i
  obtain ⟨j', k'⟩ := i'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h1 : k = k'/2^l := (number_eq hx).symm.trans (number_eq (cell_up j l k' hx'))
  rcases eq_or_ne l 0 with rfl | hl
  · simp at h1; simp [h1]
  · exact absurd ((mem_tops.mp h').2.2 j l rfl hl) (by rw [← h1]; exact not_le.mpr (mem_tops.mp h).2.1)

/-- Above y the point lies in one of the largest intervals. -/
theorem tops_cover {y x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) (h : y < peak f J x) : ∃ i ∈ tops f J y, x ∈ cell i := by
  classical
  have hex : ∃ j, j < J+1 ∧ y < steep f (j, num j x) := by
    obtain ⟨j, hj, h1⟩ := (lt_sup'_iff _).mp h
    exact ⟨j, mem_range.mp hj, h1⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  set j := Nat.find hex
  obtain ⟨k, hk, hxk⟩ := exists_cell j hx
  rw [show num j x = k from number_eq hxk] at h2
  refine ⟨(j,k), mem_tops.mpr ⟨⟨h1, hk⟩, h2, fun a l hal hl => ?_⟩, hxk⟩
  have h3 := Nat.find_min hex (m := a) (by change a < j; omega)
  have h4 : num a x = k/2^l := number_eq (cell_up a l k (by rwa [hal]))
  rw [h4] at h3
  exact not_lt.mp fun h5 => h3 ⟨by omega, h5⟩

/-- **The weak-type bound.** -/
theorem weak_type (hp : 0 < p) (h : RoughLE (SquareRisk.sq f) p W) {y : ℝ} (hy : 0 < y) :
    volume.restrict (Set.Ioc (0:ℝ) 1) {x | y < peak f J x} ≤ ENNReal.ofReal (W * y^(-(3*p/2))) := by
  set e : ℕ × ℕ → ℝ × ℝ := fun i => ((i.2:ℝ) / 2^i.1, ((i.2:ℝ)+1) / 2^i.1) with he
  have hlt (i) : (e i).1 < (e i).2 := by simp only [he]; gcongr; linarith
  have hlen (i) : (e i).2 - (e i).1 = (2^i.1)⁻¹ := by simp only [he]; ring
  have hinj : Set.InjOn e (tops f J y) := fun i hi i' hi' hh => by
    refine tops_eq hi hi' (x := (e i).2) ⟨hlt i, le_rfl⟩ ?_
    rw [hh]; exact ⟨hlt i', le_rfl⟩
  have hS : Family ((tops f J y).image e) := by
    refine ⟨fun I hI => ?_, ?_⟩
    · obtain ⟨⟨j, k⟩, hk, rfl⟩ := mem_image.mp hI
      have : ((k:ℝ)+1) ≤ 2^j := by exact_mod_cast (mem_tops.mp hk).1.2
      exact ⟨by positivity, hlt _, (div_le_one (by positivity)).mpr this⟩
    · rw [coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact Set.disjoint_left.mpr fun x h1 h3 => hab (congrArg e (tops_eq ha hb h1 h3))
  have h1 := h _ hS
  rw [sum_image hinj] at h1
  have h2 : y^(3*p/2) * ∑ i ∈ tops f J y, ((2:ℝ)^i.1)⁻¹ ≤ W := by
    rw [mul_sum]
    refine (sum_le_sum fun i hi => ?_).trans h1
    have hb : 0 ≤ wild f i := SharpRisk.bias_nonneg (hlt i).le
    have h3 := summand_power hb (r := (2^i.1)⁻¹) (by positivity) p
    rw [hlen]
    refine le_trans ?_ h3.le
    rw [mul_comm]
    have h4 : y < wild f i ^ (1/3:ℝ) / (2^i.1)⁻¹ := by
      rw [div_inv_eq_mul, mul_comm]; exact (mem_tops.mp (show (i.1,i.2) ∈ _ from hi)).2.1
    gcongr
  have h3 : ∑ i ∈ tops f J y, ((2:ℝ)^i.1)⁻¹ ≤ W * y^(-(3*p/2)) := by
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ volume (⋃ i ∈ tops f J y, cell i) := by
        rw [Measure.restrict_apply (measurableSet_lt measurable_const peak_meas)]
        refine measure_mono fun x hx => ?_
        obtain ⟨i, hi, hxi⟩ := tops_cover hx.2 hx.1
        exact Set.mem_biUnion hi hxi
    _ ≤ ∑ i ∈ tops f J y, volume (cell i) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (∑ i ∈ tops f J y, ((2:ℝ)^i.1)⁻¹) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        exact sum_congr rfl fun i _ => by rw [cell_vol, one_div]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h3

/-- **The integral of the maximal function.** -/
theorem peak_integral (hp : 2/3 < p) (h : RoughLE (SquareRisk.sq f) p W) :
    ∫ x in Set.Ioc 0 1, peak f J x ≤ 3*p/(3*p-2) * (1 + W^(2/(3*p))) := by
  have hW := order_nonneg h
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < 3*p-2 := by linarith
  set θ := 3*p/2 with hθ
  have hθ1 : 1 < θ := by rw [hθ]; linarith
  set a := 1 + W^(2/(3*p)) with ha
  have ha0 : 0 < a := by positivity
  have hWa : W ≤ a^θ := by
    calc W = (W^(2/(3*p)))^θ := by
          rw [← Real.rpow_mul hW, hθ, show 2/(3*p)*(3*p/2) = 1 by field_simp, Real.rpow_one]
      _ ≤ _ := by gcongr; rw [ha]; linarith
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal peak_int (ae_of_all _ peak_nonneg),
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ peak_nonneg) peak_meas.aemeasurable,
    ← Set.Ioc_union_Ioi_eq_Ioi ha0.le, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ t in Set.Ioc 0 a, volume.restrict (Set.Ioc (0:ℝ) 1) {x | t < peak f J x} ≤ ENNReal.ofReal a := by
    calc _ ≤ ∫⁻ t in Set.Ioc 0 a, 1 := lintegral_mono fun t => (measure_mono (Set.subset_univ _)).trans (by simp)
      _ = _ := by simp
  have h2 : ∫⁻ t in Set.Ioi a, volume.restrict (Set.Ioc (0:ℝ) 1) {x | t < peak f J x} ≤
      ENNReal.ofReal (a/(θ-1)) := by
    have hi : IntegrableOn (fun t : ℝ => W * t^(-θ)) (Set.Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) ha0).const_mul W
    calc _ ≤ ∫⁻ t in Set.Ioi a, ENNReal.ofReal (W * t^(-θ)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => weak_type hp0 h (ha0.trans ht)
      _ = ENNReal.ofReal (∫ t in Set.Ioi a, W * t^(-θ)) := by
          refine (ofReal_integral_eq_lintegral_ofReal hi ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg hW (Real.rpow_nonneg (ha0.trans ht).le _)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha0]
          have e : a^(-θ+1) = a / a^θ := by rw [Real.rpow_add ha0, Real.rpow_neg ha0.le, Real.rpow_one]; ring
          have h3 : 0 < a^θ := by positivity
          have h4 : 0 < θ-1 := by linarith
          calc W * (-a^(-θ+1)/(-θ+1)) = (W/a^θ) * (a/(θ-1)) := by
                rw [e, show -θ+1 = -(θ-1) by ring, neg_div_neg_eq]; ring
            _ ≤ 1 * (a/(θ-1)) := by gcongr; exact (div_le_one h3).mpr hWa
            _ = _ := one_mul _
  refine (add_le_add h1 h2).trans ?_
  have h4 : 0 < θ-1 := by linarith
  rw [← ENNReal.ofReal_add ha0.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : θ - 1 = (3*p-2)/2 := by rw [hθ]; ring
  rw [this]; field_simp; ring

end OracleCount.PrunedTree.Good
