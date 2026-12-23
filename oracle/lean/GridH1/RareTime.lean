module

public import H1Counts.Few
public import GridH1.RareChain

/-! # From sign tests to the time in a tube

Let A(t) = 1 if the path before time t is above u - ε/4, and A'(t) = 1 if the path after time t is
below u + ε/4. Then A(t) + A'(t) is at most 1 at a jump, at least 1 at all other times, and 2 at
such times when the path is close to u. So the time close to u in a set D, divided by ε, is at most
the compensated sum of 1 - A - A' over D. The test A looks at the past. The test A' looks at the
future, so it is a sign test for the reversed path. No smooth test function that depends on time is
needed. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {ε r c : ℝ} {s : Finset ℝ} {D : Set ℝ} {u v v' : ℝ → ℝ}

theorem measurableSet_timeTubeSet (hu : HasEnergyOn u 0 1 1) (ε r : ℝ) (s : Finset ℝ) :
    MeasurableSet (timeTubeSet (preState ε s) u r) := by
  have hc : Continuous fun t => u (max 0 (min t 1)) := hu.continuousOn.comp_continuous
    (by fun_prop) fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have he : timeTubeSet (preState ε s) u r =
      Ioc 0 1 ∩ {t | |preState ε s t - u (max 0 (min t 1))| ≤ r} := by
    ext t
    refine and_congr_right fun ht => ?_
    simp only [mem_ofPred_eq, min_eq_left ht.2, max_eq_right ht.1.le]
  rw [he]
  exact measurableSet_Ioc.inter (measurableSet_le
    (continuous_abs.measurable.comp ((measurable_preState ε s).sub hc.measurable))
    measurable_const)

theorem energy_add_const (hu : HasEnergyOn u 0 1 1) (c : ℝ) :
    HasEnergyOn (fun t => u t + c) 0 1 1 := by
  refine ⟨hu.nonneg, fun {ι} _ p q h => ?_⟩
  simpa only [add_sub_add_right_eq_sub] using hu.bound h

/-- The comparison between the time near u and three compensated sums. -/
theorem near_time_le (he : 0 < ε) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hW : Weight (ind D))
    (hD : MeasurableSet D) (hu : HasEnergyOn u 0 1 1)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ ε/8)
    (hv' : ∀ t ∈ Icc (0:ℝ) 1, |(preState ε s 1 - u (1-t)) - v' t| ≤ ε/8)
    (hi : IntervalIntegrable (fun t => if -(ε/4) < preState ε s t - v t then (1:ℝ) else 0)
      volume 0 1)
    (hi' : IntervalIntegrable (fun t => if -(ε/4) < preState ε (reflect s) t - v' t
      then (1:ℝ) else 0) volume 0 1) :
    volume.real (D ∩ timeTubeSet (preState ε s) u (ε/16)) / ε ≤
      realization ε s (ind D) -
      realization ε s (fun t => ind D t * if -(ε/4) < preState ε s t - v t then 1 else 0) -
      realization ε (reflect s) (fun t => ind D (1-t) *
        if -(ε/4) < preState ε (reflect s) t - v' t then 1 else 0) := by
  let A (t : ℝ) : ℝ := if -(ε/4) < preState ε s t - v t then 1 else 0
  let A' (t : ℝ) : ℝ := if -(ε/4) < preState ε (reflect s) (1-t) - v' (1-t) then 1 else 0
  let E := D ∩ timeTubeSet (preState ε s) u (ε/16)
  have hA' : realization ε (reflect s) (fun t => ind D (1-t) *
        if -(ε/4) < preState ε (reflect s) t - v' t then 1 else 0) =
      realization ε s (fun t => ind D t * A' t) := by
    rw [← realization_reflect s]
    simp [A']
  have hiA' : IntervalIntegrable A' volume 0 1 := by
    have := hi'.comp_sub_left 1
    simpa [A'] using this.symm
  have hi1 : IntervalIntegrable (ind D) volume 0 1 := by
    simpa using hW.integrable (H := fun _ => 1) intervalIntegrable_const
  have hall : IntervalIntegrable (fun t => ind D t * (1 - A t - A' t)) volume 0 1 :=
    hW.integrable ((intervalIntegrable_const.sub hi).sub hiA')
  have hsum : realization ε s (ind D) - realization ε s (fun t => ind D t * A t) -
      realization ε s (fun t => ind D t * A' t) =
      realization ε s (fun t => ind D t * (1 - A t - A' t)) := by
    rw [← realization_sub hi1 (hW.integrable hi),
      ← realization_sub (hi1.sub (hW.integrable hi)) (hW.integrable hiA')]
    congr 1; funext t; ring
  change _ ≤ realization ε s (ind D) - realization ε s (fun t => ind D t * A t) - _
  rw [hA', hsum]
  have hback (t : ℝ) : preState ε (reflect s) (1-t) = preState ε s 1 - postState ε s t :=
    preState_reflect hs t
  have key (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := abs_le.mp (hv t ht)
  have key' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := abs_le.mp (hv' (1-t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  -- between the jumps
  have hE : MeasurableSet E := hD.inter (measurableSet_timeTubeSet hu ε _ s)
  have hint : (∫ t in (0:ℝ)..1, ind D t * (1 - A t - A' t)) ≤ -volume.real E := by
    have hEI : (∫ t in Ioc (0:ℝ) 1, E.indicator (fun _ => (-1:ℝ)) t) = -volume.real E := by
      rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_neg_one,
        inter_eq_self_of_subset_right (show E ⊆ Ioc 0 1 from fun t ht => ht.2.1)]
    rw [intervalIntegral.integral_of_le zero_le_one, ← hEI]
    have hn : ∀ᵐ t ∂volume, t ∉ (s : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp ((Finset.finite_toSet s).measure_zero volume)
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hall)
      (Integrable.indicator (integrable_const _) hE) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with t ht hts
    have hp : postState ε s t = preState ε s t := by
      rw [postState_eq, ite_eq_right (by simpa using hts), add_zero]
    have h1 := key t (Ioc_subset_Icc_self ht)
    have h2 := key' t (Ioc_subset_Icc_self ht)
    rw [show 1 - (1-t) = t by ring] at h2
    change ind D t * (1 - A t - A' t) ≤ _
    by_cases hDt : t ∈ D
    · simp only [ind, indicator_of_mem hDt, Pi.one_apply, one_mul, A, A', hback, hp]
      by_cases hEt : t ∈ E
      · have h3 := abs_le.mp (show |preState ε s t - u t| ≤ ε/16 from hEt.2.2)
        rw [indicator_of_mem hEt, ite_eq_left (by linarith [h1.1, h1.2, h3.1]),
          ite_eq_left (by linarith [h2.1, h2.2, h3.2])]
        norm_num
      · rw [indicator_of_notMem hEt]
        split_ifs with h3 h4 h4
        · norm_num
        · norm_num
        · norm_num
        · exfalso; linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [indicator_of_notMem (show t ∉ E from fun h => hDt h.1)]
      simp [ind, hDt]
  -- at the jumps
  have hjump : 0 ≤ ε * ∑ t ∈ s, ind D t * (1 - A t - A' t) := by
    refine mul_nonneg he.le (Finset.sum_nonneg fun t ht => mul_nonneg (ind_nonneg D t) ?_)
    have h1 := key t (Ico_subset_Icc_self (hs t ht))
    have h2 := key' t (Ico_subset_Icc_self (hs t ht))
    have hpo : postState ε s t = preState ε s t + ε := by rw [postState_eq, ite_eq_left ht]
    rw [show 1 - (1-t) = t by ring] at h2
    simp only [A, A', hback, hpo]
    split_ifs with h3 h4 h4
    · exfalso; linarith [h1.1, h1.2, h2.1, h2.2]
    · norm_num
    · norm_num
    · norm_num
  unfold realization
  have h3 := div_le_div_of_nonneg_right hint he.le
  rw [neg_div] at h3
  change volume.real E / ε ≤ _
  linarith

/-- A tube of radius a is covered by at most 17 a/ε tubes of radius ε/16 around translates of u. -/
theorem wide_tube_le {Z : ℝ → ℝ} {a B : ℝ} (he : 0 < ε) (ha : ε ≤ a)
    (h : ∀ c : ℝ, volume.real (D ∩ timeTubeSet Z (fun t => u t + c) (ε/16)) ≤ ε*B) :
    volume.real (D ∩ timeTubeSet Z u a) ≤ 17*a*B := by
  let N := ⌊16*a/ε⌋₊ + 1
  let c (i : ℕ) : ℝ := -a + (2*i+1)*(ε/16)
  have ha0 : 0 < a := he.trans_le ha
  have hB : 0 ≤ B := by
    have := (measureReal_nonneg (μ := volume)).trans (h 0)
    exact nonneg_of_mul_nonneg_right this he
  have hsub : D ∩ timeTubeSet Z u a ⊆
      ⋃ i ∈ Finset.range N, D ∩ timeTubeSet Z (fun t => u t + c i) (ε/16) := by
    rintro t ⟨hD, ht, hr⟩
    obtain ⟨h1, h2⟩ := abs_le.mp (show |Z t - u t| ≤ a from hr)
    let x := (Z t - u t + a) * 8 / ε
    have hx0 : 0 ≤ x := div_nonneg (by nlinarith) he.le
    have hxN : ⌊x⌋₊ < N := Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (by linarith) he.le))
    refine mem_iUnion₂.mpr ⟨⌊x⌋₊, Finset.mem_range.mpr hxN, hD, ht, ?_⟩
    have h3 := Nat.floor_le hx0
    have h4 := (Nat.lt_floor_add_one x).le
    rw [le_div_iff₀ he] at h3
    rw [div_le_iff₀ he] at h4
    change |Z t - (u t + c ⌊x⌋₊)| ≤ ε/16
    simp only [c]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfin (i : ℕ) : volume (D ∩ timeTubeSet Z (fun t => u t + c i) (ε/16)) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (timeTubeSet_finite _ _ _)).ne
  have hN : (N:ℝ) * ε ≤ 17*a := by
    have h1 := Nat.floor_le (show 0 ≤ 16*a/ε by positivity)
    rw [le_div_iff₀ he] at h1
    simp only [N]; push_cast
    linarith
  calc volume.real (D ∩ timeTubeSet Z u a)
      ≤ volume.real (⋃ i ∈ Finset.range N, D ∩ timeTubeSet Z (fun t => u t + c i) (ε/16)) := by
        refine measureReal_mono hsub ?_
        exact ((measure_biUnion_finset_le _ _).trans_lt
          (ENNReal.sum_lt_top.mpr fun i _ => (hfin i).lt_top)).ne
    _ ≤ ∑ i ∈ Finset.range N, volume.real (D ∩ timeTubeSet Z (fun t => u t + c i) (ε/16)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, ε*B := Finset.sum_le_sum fun i _ => h _
    _ = (N:ℝ)*ε*B := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hB

end OracleCount.GridH1
