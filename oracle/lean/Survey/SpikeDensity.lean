import Survey.SpikeStages
import Survey.RoughClassRule
import Survey.ClassBound

/-! # A bounded density with V_(2/3) finite and a poor smoothness class

The class `StepClass α p L` has the exponent r = min{2α/(2α+1), (1-2b)/(1-b)} with b = 1/p - α, see `Survey.class_bound`. The
density with the spikes of `Survey/SpikeStages.lean` is between 0 and 2 and has V_(2/3)(f) ≤ 2. But it changes by 1 on the
spikes of each stage if x moves by their width. So it is in the class only if αp ≤ 2/3, and then r ≤ 1 - 1/√5 < 0.553. -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Survey
open OracleCount OracleCount.RuleFails OracleCount.RoughRisk Spikes
open OracleCount.JumpRisk (BDens)

/-- The density with the spikes. -/
def spiked (x : ℝ) : ℝ := comb x + (1 - ∫ y in (0:ℝ)..1, comb y)

theorem spiked_class : RoughClass (2/3) 2 2 spiked := by
  have h0 : 0 ≤ ∫ y in (0:ℝ)..1, comb y := intervalIntegral.integral_nonneg_of_forall zero_le_one fun x => (comb_mem x).1
  have h1 : ∫ y in (0:ℝ)..1, comb y ≤ 1 := by
    have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (comb_bdd.ii 0 1)
      (intervalIntegrable_const (c := 1)) fun x _ => (comb_mem x).2
    simpa using this
  have hB : BDens spiked 2 := ⟨comb_meas.add_const _, fun x => by unfold spiked; linarith [(comb_mem x).1],
    fun x => by unfold spiked; linarith [(comb_mem x).2], by
      unfold spiked
      rw [intervalIntegral.integral_add (comb_bdd.ii 0 1) intervalIntegrable_const]; simp⟩
  obtain ⟨a, b⟩ := roughness_le (bdens_int hB) (v := 2) fun S hS => (rough_shift comb_bdd hS _).trans (comb_rough hS)
  exact ⟨hB.meas, hB.nonneg, hB.le, hB.mass, a, b⟩

/-- **The change at the width of a stage.** -/
theorem spiked_steps (k : ℕ) (p : ℝ) : ENNReal.ofReal ((1/2)^(k+1) * gap k^2) ≤
    ∫⁻ x in Icc 0 (1 - gap k^3), ENNReal.ofReal (|spiked (x + gap k^3) - spiked x|^p) := by
  have hg := gap_pos k
  have hw : 0 < gap k^3 := by positivity
  set U : Set ℝ := ⋃ j ∈ Finset.range (num k), spike k j
  have hU : U ⊆ Icc 0 (1 - gap k^3) := by
    refine iUnion₂_subset fun j hj x hx => ?_
    have h1 := spot_end (Finset.mem_range.mp hj)
    have h2 := spot_low k j
    have h3 : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : (0:ℝ) < (1/2)^(k+1) := by positivity
    exact ⟨by linarith [hx.1], by linarith [hx.2, cube_le k]⟩
  have hm : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc
  have hv : volume U = ENNReal.ofReal ((1/2)^(k+1) * gap k^2) := by
    rw [measure_biUnion_finset (fun i hi j hj hij => disjoint_left.mpr fun x hx hy => hij
      (cell_unique (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (spike_cell hx) (spike_cell hy)).2)
      fun _ _ => measurableSet_Ioc]
    simp only [spike, Real.volume_Ioc, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← num_gap]
    congr 1; ring
  refine le_trans ?_ (lintegral_mono_set hU)
  rw [← hv, ← setLIntegral_one]
  refine setLIntegral_mono' hm fun x hx => ?_
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  have hj := Finset.mem_range.mp hj
  have h1 : comb (x + gap k^3) = 0 := comb_cell hj ⟨by linarith [hx.1], by linarith [hx.2, cube_le k]⟩
    fun h => by linarith [h.2, hx.1]
  rw [spiked, spiked, h1, comb_spike hj hx]
  norm_num

/-- **The classes that contain this density** have αp ≤ 2/3. -/
theorem spiked_step_class {α p L : ℝ} (hL : 0 < L) (h : StepClass α p L spiked) : α * p ≤ 2/3 := by
  by_contra! hcon
  obtain ⟨m, hm⟩ := exists_nat_ge (2/(3*(α*p)-2))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(L^p) by positivity) (by norm_num : (1/2:ℝ) < 1)
  have hd : 0 < 3*(α*p)-2 := by linarith
  set K := max m k
  have hg := gap_pos K
  set q : ℝ := (1/2)^(K+1) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have g1 : gap K^3 < 1 := by have := gap_le K; have := cube_le K; linarith
  have h1 := (spiked_steps K p).trans (h.steps (gap K^3) ⟨by positivity, g1⟩)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : (L * (gap K^3)^α)^p = L^p * (gap K^(3*(α*p)-2) * gap K^2) := by
    rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast_mul hg.le]
    rw [← Real.rpow_natCast (gap K) 2, ← Real.rpow_add hg]; congr 2; push_cast; ring
  have h3 : gap K^(3*(α*p)-2) ≤ q^2 := by
    have e : gap K = q^(K+2) := by rw [hq, ← pow_mul, gap]
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge q0 q1 ?_
    rw [div_le_iff₀ hd] at hm
    have : (m:ℝ) ≤ ((K+2:ℕ):ℝ) := by exact_mod_cast (le_max_left m k).trans (Nat.le_add_right _ _)
    push_cast at this ⊢
    nlinarith
  rw [h2, ← mul_assoc] at h1
  have h4 := le_of_mul_le_mul_right h1 (by positivity)
  have h5 : q ≤ L^p * q^2 := h4.trans (by gcongr)
  have h6 : 1 ≤ L^p * q := by
    refine le_of_mul_le_mul_right ?_ q0
    calc 1*q ≤ L^p*q^2 := by rw [one_mul]; exact h5
      _ = _ := by ring
  have h7 : q ≤ (1/2)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right m k).trans (Nat.le_succ _))
  have h8 : L^p * q < 1 := by
    calc _ ≤ L^p * (1/2)^k := by gcongr
      _ < L^p * (1/(L^p)) := by gcongr
      _ = 1 := by field_simp
  linarith

/-- The exponent of a class with αp ≤ 2/3. -/
theorem exponent_le {α p b : ℝ} (hα : 0 < α) (hp : 0 < p) (h : α * p ≤ 2/3) (hb : b = 1/p - α) (hb1 : b < 1/2) :
    min (2*α/(2*α+1)) ((1-2*b)/(1-b)) ≤ 1 - 1/√5 := by
  have hs : √5^2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < √5 := Real.lt_sqrt (by norm_num) |>.mpr (by norm_num)
  have h3 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hi : 1/√5 = √5/5 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; linarith
  have h4 : α/2 ≤ b := by
    have : 3/2*α ≤ 1/p := by rw [le_div_iff₀ hp]; linarith
    linarith
  rw [hi]
  rcases le_total (2*α+1) (√5) with h5 | h5
  · refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- **Finite V_(2/3) and the smoothness classes.** The density `spiked` has 0 ≤ f ≤ 2, V_(2/3)(f) ≤ 2 and V_(2/3)(f²) finite.
But in every class `StepClass α p L` that contains it, the exponent of `Survey.class_bound` is at most 1 - 1/√5 < 0.553. -/
theorem spiked_exponent : RoughClass (2/3) 2 2 spiked ∧ RoughOf (2/3) spiked ∧
    (∀ α p L b : ℝ, 0 < α → 0 < p → 0 < L → b = 1/p - α → b < 1/2 → StepClass α p L spiked →
      min (2*α/(2*α+1)) ((1-2*b)/(1-b)) ≤ 1 - 1/√5) ∧ 1 - 1/√5 < 0.553 := by
  refine ⟨spiked_class, (spiked_class.square (by norm_num)).1, fun α p L b hα hp hL hb hb1 h =>
    exponent_le hα hp (spiked_step_class hL h) hb hb1, ?_⟩
  have h1 : √5 < 2.2361 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : 1/2.2361 < 1/√5 := one_div_lt_one_div_of_lt (by positivity) h1
  norm_num at h2 ⊢
  linarith

end Survey
