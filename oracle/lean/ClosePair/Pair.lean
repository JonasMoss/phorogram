import ClosePair.Mean
import FrequencyRule.Risk
import Mathlib.Tactic

/-! A lower bound for the probability that two observations are closer than w, for the density
1/2 + x. The bound is the mean number of close pairs minus the mean number of pairs of them. -/
open MeasureTheory Set Filter Finset
noncomputable section
namespace OracleCount.ClosePair
open GeneralPilot FactorFour
variable {n : ℕ} {w : ℝ}

/-- The density 1/2 + x on [0,1]. -/
def line (x : ℝ) : ℝ := 1/2 + x

theorem line_eq : line = FactorFour.tilt (1/2) := by funext x; unfold line FactorFour.tilt; ring
theorem line_density : Density line := line_eq ▸ tilt_density (by norm_num) (by norm_num)
theorem line_le : ∀ x ∈ Set.Icc (0:ℝ) 1, line x ≤ 3/2 := fun x hx => by
  unfold line; linarith [hx.2]

/-- The middle of the interval. -/
def mid (w x : ℝ) : ℝ := (Set.Icc (3*w) (1-3*w)).indicator 1 x

theorem mid_nonneg (w x : ℝ) : 0 ≤ mid w x := indicator_nonneg (fun _ _ => zero_le_one) _
theorem mid_le (w x : ℝ) : mid w x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
@[fun_prop] theorem mid_meas (w : ℝ) : Measurable (mid w) := measurable_one.indicator measurableSet_Icc

theorem near_mean (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Icc (3*w) (1-3*w)) :
    ∫ y, near w (x-y) ∂densLaw line = 2*w*line x := by
  rw [FrequencyRule.law_int line_density.h1, intervalIntegral.integral_of_le zero_le_one]
  have e : (fun y => line y * near w (x-y)) = (Set.Ioo (x-w) (x+w)).indicator line := by
    funext y
    by_cases h : |x-y| < w
    · have := abs_lt.mp h
      rw [indicator_of_mem (show y ∈ Set.Ioo (x-w) (x+w) from ⟨by linarith, by linarith⟩)]
      simp [near, h]
    · rw [indicator_of_notMem (fun h' => h (abs_lt.mpr ⟨by linarith [h'.2], by linarith [h'.1]⟩))]
      simp [near, h]
  rw [e, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (show Set.Ioo (x-w) (x+w) ⊆ Set.Ioc 0 1 from
      fun y hy => ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), line_eq, tilt_int]
  unfold FactorFour.tilt; ring

theorem line_sq (l r : ℝ) : ∫ x in l..r, line x^2 = ((1/2+r)^3-(1/2+l)^3)/3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (1/2+x)^3/3)
    (f' := fun x => line x^2) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by unfold line; fun_prop) _ _)]
  · ring
  · convert (((hasDerivAt_id' x).const_add (1/2)).fun_pow 3).div_const 3 using 1
    unfold line; norm_num

/-- The indicator that observations i and j are close and i is in the middle. -/
def close (w : ℝ) (e : Fin n × Fin n) (X : Fin n → ℝ) : ℝ := mid w (X e.1) * near w (X e.1 - X e.2)

theorem close_meas (e : Fin n × Fin n) : Measurable (close w e) := by
  have := near_meas w
  unfold close; fun_prop

theorem close_cases (e : Fin n × Fin n) (X : Fin n → ℝ) : close w e X = 0 ∨ close w e X = 1 := by
  unfold close mid near
  by_cases h : X e.1 ∈ Set.Icc (3*w) (1-3*w) <;> split_ifs <;> simp [h]

theorem close_int (e : Fin n × Fin n) : Integrable (close w e) (sampleLaw line n) := by
  have := line_density.prob
  refine (integrable_const (1:ℝ)).mono' (close_meas e).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rcases close_cases (w := w) e X with h | h <;> rw [h] <;> norm_num

theorem close_mean (hw : 0 < w) (hw' : w ≤ 1/1000000) {e : Fin n × Fin n} (he : e.1 ≠ e.2) :
    2*w*(27/25) ≤ ∫ X, close w e X ∂sampleLaw line n := by
  have := line_density.prob
  have hl : Measurable line := by unfold line; fun_prop
  let g : ℝ → ℝ := fun x => mid w x * (2*w*line x)
  have hg : Measurable g := by unfold g; fun_prop
  have h0 (x) : 0 ≤ g x := by
    by_cases hx : x ∈ Set.Icc (3*w) (1-3*w)
    · have : 0 ≤ line x := by unfold line; linarith [hx.1]
      have := mid_nonneg w x
      unfold g; positivity
    · simp [g, mid, hx]
  have h1 : ∫ X, close w e X ∂sampleLaw line n = ∫ X, g (X e.1) ∂sampleLaw line n := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := close w e) (ae_of_all _ fun X =>
      mul_nonneg (mid_nonneg _ _) (near_nonneg _ _)) (close_meas e).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun X => h0 _)
        (hg.comp (measurable_pi_apply e.1)).aestronglyMeasurable]
    congr 1
    refine peel_eq (densLaw line) e.2 (hg.comp (measurable_pi_apply e.1)).ennreal_ofReal
      (close_meas e).ennreal_ofReal (fun X y => by simp [Function.update_of_ne he]) fun X => ?_
    simp only [close, Function.update_of_ne he, Function.update_self]
    by_cases hx : X e.1 ∈ Set.Icc (3*w) (1-3*w)
    · have hi : Integrable (fun y => near w (X e.1 - y)) (densLaw line) := by
        refine (integrable_const (1:ℝ)).mono' ((near_meas w).comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        unfold near; split_ifs <;> norm_num
      have := near_mean hw hx
      simp only [g, mid, hx, indicator_of_mem, Pi.one_apply, one_mul]
      rw [← this, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => near_nonneg _ _)]
    · simp [g, mid, hx]
  have h2 : ∫ X, g (X e.1) ∂sampleLaw line n = ∫ x, g x ∂densLaw line :=
    mp_int (measurePreserving_eval (fun _ : Fin n => densLaw line) e.1) hg.aestronglyMeasurable
  rw [h1, h2,
    FrequencyRule.law_int line_density.h1, intervalIntegral.integral_of_le zero_le_one]
  have e2 : (fun x => line x * g x) = (Set.Icc (3*w) (1-3*w)).indicator fun x => 2*w*line x^2 := by
    funext x
    by_cases hx : x ∈ Set.Icc (3*w) (1-3*w)
    · simp only [g, mid, hx, indicator_of_mem, Pi.one_apply, one_mul]; ring
    · simp [g, mid, hx]
  rw [e2, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (show Set.Icc (3*w) (1-3*w) ⊆ Set.Ioc 0 1 from
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, line_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_pos hw hw, mul_pos (mul_pos hw hw) hw]

theorem near_comm (r a b : ℝ) : near r (a-b) = near r (b-a) := by unfold near; rw [abs_sub_comm]

/-- Two different pairs are close at the same time with probability at most (3w)². -/
theorem close_two (hw : 0 < w) {e d : Fin n × Fin n} (he : e.1 < e.2) (hd : d.1 < d.2)
    (hne : d ≠ e) : ∫ X, close w e X * close w d X ∂sampleLaw line n ≤ (3*w)^2 := by
  have := line_density.prob
  have hN := near_law (f := line) (r := w) (by norm_num) line_le
  have h3 : (0:ℝ) ≤ 3/2*(2*w) := by positivity
  have h1 := one_term (n := n) (near_meas w) (near_nonneg w) h3 hN (φ := fun X => X e.1)
    (measurable_pi_apply _) (m := e.2) fun X y => Function.update_of_ne he.ne _ _
  have hG : Measurable fun X : Fin n → ℝ => near w (X e.1 - X e.2) :=
    (near_meas w).comp (by fun_prop)
  have key : Integrable (fun X => near w (X e.1 - X e.2) * near w (X d.1 - X d.2)) (sampleLaw line n) ∧
      ∫ X, near w (X e.1 - X e.2) * near w (X d.1 - X d.2) ∂sampleLaw line n ≤
        3/2*(2*w)*(3/2*(2*w)) := by
    by_cases h : d.2 ≠ e.1 ∧ d.2 ≠ e.2
    · exact more (near_meas w) (near_nonneg w) h3 h3 hN hG (fun _ => near_nonneg _ _)
        (φ := fun X => X d.1) (measurable_pi_apply _) (m := d.2)
        (fun X y => Function.update_of_ne hd.ne _ _)
        (fun X y => by rw [Function.update_of_ne h.1.symm, Function.update_of_ne h.2.symm]) h1.1 h1.2
    · have h' : d.1 ≠ e.1 ∧ d.1 ≠ e.2 := by
        by_contra hc
        refine hne ?_
        ext <;> simp only [Fin.ext_iff, Fin.lt_def, ne_eq] at * <;> omega
      have := more (near_meas w) (near_nonneg w) h3 h3 hN hG (fun _ => near_nonneg _ _)
        (φ := fun X => X d.2) (measurable_pi_apply _) (m := d.1)
        (fun X y => Function.update_of_ne hd.ne' _ _)
        (fun X y => by rw [Function.update_of_ne h'.1.symm, Function.update_of_ne h'.2.symm]) h1.1 h1.2
      have e3 (X : Fin n → ℝ) : near w (X d.1 - X d.2) = near w (X d.2 - X d.1) := near_comm _ _ _
      simpa only [e3] using this
  refine (integral_mono_of_nonneg (ae_of_all _ fun X => ?_) key.1 (ae_of_all _ fun X => ?_)).trans
    (key.2.trans_eq (by ring))
  · exact mul_nonneg (mul_nonneg (mid_nonneg _ _) (near_nonneg _ _))
      (mul_nonneg (mid_nonneg _ _) (near_nonneg _ _))
  · exact mul_le_mul (mul_le_of_le_one_left (near_nonneg _ _) (mid_le _ _))
      (mul_le_of_le_one_left (near_nonneg _ _) (mid_le _ _))
      (mul_nonneg (mid_nonneg _ _) (near_nonneg _ _)) (near_nonneg _ _)

/-- The event that two observations are close. -/
def closePair (n : ℕ) (w : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ i j, i ≠ j ∧ X i ∈ Set.Icc (3*w) (1-3*w) ∧ |X i - X j| < w}

theorem closePair_meas : MeasurableSet (closePair n w) := by
  unfold closePair
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  have h : Measurable fun X : Fin n → ℝ => |X i - X j| := by fun_prop
  exact (MeasurableSet.const _).inter ((measurableSet_Icc.preimage (measurable_pi_apply i)).inter
    (measurableSet_lt h measurable_const))

/-- One minus the indicator is at least one minus the sum plus half the off-diagonal sum. -/
theorem bonferroni {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i = 0 ∨ a i = 1) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j)/2 ≤ if ∃ i ∈ s, a i = 1 then 1 else 0 := by
  classical
  let k := #(s.filter fun i => a i = 1)
  have h1 : ∑ i ∈ s, a i = k := by
    unfold k
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rcases ha i hi with h | h <;> simp [h]
  have h2 : ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j = (k:ℝ)^2 - k := by
    rw [← h1, sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase s _ hi]
    rcases ha i hi with h | h <;> simp [h]
  rw [h1, h2]
  split_ifs with h
  · obtain hk | hk : k ≤ 1 ∨ 2 ≤ k := by omega
    · have : (k:ℝ) ≤ 1 := by exact_mod_cast hk
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have : (2:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  · have : k = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi h' => h ⟨i, hi, h'⟩)
    rw [this]; simp

theorem pair_prob (hn : 200 ≤ n) (hw : 0 < w) (hw' : w ≤ 1/(1000*n^2)) :
    107/100*(n^2*w) ≤ (sampleLaw line n).real (closePair n w) := by
  classical
  have := line_density.prob
  have hn' : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  let s : Finset (Fin n × Fin n) := univ.filter fun e => e.1 < e.2
  have hs {e} (he : e ∈ s) : e.1 < e.2 := (mem_filter.mp he).2
  have hc : (#s:ℝ) = n*(n-1)/2 := by
    have h1 : #s = ∑ j ∈ range n, j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => j) n]
      unfold s
      rw [card_filter, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter, ← Fin.card_Iio j]
      congr 1; ext; simp
    have h2 := sum_range_id_mul_two n
    rw [← h1] at h2
    have h3 : (#s:ℝ)*2 = n*((n-1 : ℕ):ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h3
    linarith
  have hw6 : w ≤ 1/1000000 := hw'.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hi2 (e d : Fin n × Fin n) : Integrable (fun X => close w e X * close w d X)
      (sampleLaw line n) := by
    refine (close_int (w := w) e).mono' ((close_meas e).mul (close_meas d)).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rcases close_cases (w := w) e X with h | h <;> rcases close_cases (w := w) d X with h' | h' <;>
      rw [h, h'] <;> norm_num
  have i1 : Integrable (fun X => ∑ e ∈ s, close w e X) (sampleLaw line n) :=
    integrable_finsetSum _ fun e _ => close_int e
  have i2 := sum_int (μ := sampleLaw line n) s (g := fun e X => ∑ d ∈ s.erase e, close w e X * close w d X)
    (b := #s * (3*w)^2) fun e he => by
      have := sum_int (μ := sampleLaw line n) (s.erase e) (g := fun d X => close w e X * close w d X)
        (b := (3*w)^2) fun d hd => ⟨hi2 e d, close_two hw (hs he) (hs (mem_of_mem_erase hd))
          (ne_of_mem_erase hd)⟩
      refine ⟨this.1, this.2.trans ?_⟩
      gcongr
      exact erase_subset _ _
  have h1 : (#s:ℝ)*(2*w*(27/25)) ≤ ∫ X, ∑ e ∈ s, close w e X ∂sampleLaw line n := by
    rw [integral_finsetSum _ fun e _ => close_int e, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun e he => close_mean hw hw6 (hs he).ne
  have hm := integral_mono (μ := sampleLaw line n)
    (f := fun X => (∑ e ∈ s, close w e X) - (∑ e ∈ s, ∑ d ∈ s.erase e, close w e X * close w d X)/2)
    (g := (closePair n w).indicator 1) (i1.sub (i2.1.div_const 2))
    ((integrable_const 1).indicator closePair_meas) fun X => by
    refine (bonferroni s (fun e => close w e X) fun e _ => close_cases e X).trans ?_
    split_ifs with h
    · obtain ⟨e, he, h⟩ := h
      rw [indicator_of_mem]
      · rfl
      · refine ⟨e.1, e.2, (hs he).ne, ?_, ?_⟩
        · by_contra h'; simp [close, mid, h'] at h
        · by_contra h'; simp [close, near, h'] at h
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
  rw [integral_indicator_one closePair_meas, integral_sub i1 (i2.1.div_const 2),
    integral_div] at hm
  refine le_trans ?_ hm
  have h2 := i2.2
  rw [hc] at h1 h2
  have hv : (n:ℝ)^2*w ≤ 1/1000 := by
    rw [le_div_iff₀ (by positivity)] at hw'; linarith
  have h3 : (n:ℝ)*(n-1)/2 ≤ n^2/2 := by nlinarith
  have h4 : (n:ℝ)^2*(199/200)/2 ≤ n*(n-1)/2 := by nlinarith
  have h5 : (n:ℝ)*(n-1)/2*(n*(n-1)/2*(3*w)^2) ≤ n^2/2*(n^2/2*(3*w)^2) := by
    have : 0 ≤ (n:ℝ)*(n-1)/2 := le_trans (by positivity) h4
    gcongr
  have h6 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2*w*(27/25) by positivity)
  have h7 := mul_le_mul_of_nonneg_left hv (show 0 ≤ (n:ℝ)^2*w by positivity)
  nlinarith

end OracleCount.ClosePair
