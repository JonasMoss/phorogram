module

public import RoughRisk.Slope.Exists
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The conditions, and the two classical classes

* `RoughLE.graded`: a finite roughness of order p > 2/3 gives condition (D), by Hölder.
* `Graded.noGather`: condition (D) gives condition (A).
* `roughLE_of_bv`: bounded variation on [0,1] gives a finite roughness of order 1.
* `roughLE_of_ac`: a square integrable derivative gives a finite roughness of order 2. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f w : ℝ → ℝ} {M p V l r : ℝ} {S : Finset (ℝ × ℝ)}

theorem family_empty : Family ∅ := ⟨by simp, by simp⟩

/-- **Finite roughness of order p > 2/3 gives condition (D).** -/
theorem RoughLE.graded (h : RoughLE f p V) (hp : 2/3 < p) : Graded f := by
  have hp0 : 0 < p := by linarith
  have hV : 0 ≤ V := by simpa using h ∅ family_empty
  set θ := 2/(3*p)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hθp : p*θ = 2/3 := by simp only [θ]; field_simp
  have hq : 0 < 1 - θ := by linarith
  refine ⟨fun i => V^θ * (((1/2:ℝ)^(1-θ))^i), (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hq)).mul_left _, fun i S hS hi => ?_⟩
  have hL (I) (hI : I ∈ S) : 0 < I.2 - I.1 := sub_pos.mpr (hS.sub I hI).2.1
  have hb (I) (hI : I ∈ S) : 0 ≤ bias f I.1 I.2 := bias_nonneg (hS.sub I hI).2.1.le
  set t : ℝ × ℝ → ℝ := fun I => (bias f I.1 I.2 / (I.2 - I.1)) ^ (p/2) * (I.2 - I.1) ^ (1-p)
  have ht (I) (hI : I ∈ S) : 0 ≤ t I :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (hb I hI) (hL I hI).le) _)
      (Real.rpow_nonneg (hL I hI).le _)
  have e (I) (hI : I ∈ S) : bias f I.1 I.2 ^ (1/3:ℝ) = t I ^ θ * (I.2-I.1)^(1-θ) := by
    have h1 := hL I hI
    have h2 := hb I hI
    simp only [t]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul h1.le, mul_assoc, ← Real.rpow_add h1, Real.div_rpow h2 h1.le,
      show p/2*θ = 1/3 by linarith, show (1-p)*θ + (1-θ) = 1/3 by linarith]
    have := (Real.rpow_pos_of_pos h1 (1/3)).ne'
    field_simp
  have hpq : (1/θ).HolderConjugate (1/(1-θ)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hθ0).mpr hθ1, by simp⟩
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq
    (fun I hI => Real.rpow_nonneg (ht I hI) θ) (fun I hI => Real.rpow_nonneg (hL I hI).le (1-θ))
  rw [one_div_one_div, one_div_one_div] at h1
  have e1 : ∑ I ∈ S, (t I ^ θ) ^ (1/θ) = ∑ I ∈ S, t I := Finset.sum_congr rfl fun I hI => by
    rw [← Real.rpow_mul (ht I hI), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  have e2 : ∑ I ∈ S, ((I.2-I.1)^(1-θ)) ^ (1/(1-θ)) = len S := Finset.sum_congr rfl fun I hI => by
    rw [← Real.rpow_mul (hL I hI).le, mul_one_div_cancel hq.ne', Real.rpow_one]
  have hl : 0 ≤ len S := Finset.sum_nonneg fun I hI => (hL I hI).le
  rw [e1, e2] at h1
  have e3 : ((1/2:ℝ)^(1-θ))^i = ((1/2:ℝ)^i)^(1-θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (1-θ),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  simp only [e3]
  rw [rough, Finset.sum_congr rfl e]
  exact h1.trans (mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg ht) (h S hS) hθ0.le)
    (Real.rpow_le_rpow hl hi hq.le) (by positivity) (by positivity))

/-- **Condition (D) gives condition (A).** -/
theorem Graded.noGather (h : Graded f) : NoGather f := by
  obtain ⟨a, ha, hb⟩ := h
  intro ε hε
  obtain ⟨i, hi⟩ := (ha.tendsto_atTop_zero.eventually (gt_mem_nhds hε)).exists
  exact ⟨(1/2)^i, by positivity, fun S hS hl => (hb i S hS hl).trans hi.le⟩

/-- The increments of a monotone function over a family have a bounded sum. -/
theorem Family.sum_mono (hS : Family S) (hw : MonotoneOn w (Icc 0 1)) :
    ∑ I ∈ S, (w I.2 - w I.1) ≤ w 1 - w 0 := by
  suffices h : ∀ e ∈ Icc (0:ℝ) 1, (∀ I ∈ S, I.2 ≤ e) → ∑ I ∈ S, (w I.2 - w I.1) ≤ w e - w 0 from
    h 1 ⟨zero_le_one, le_rfl⟩ fun I hI => (hS.sub I hI).2.2
  induction S using Finset.induction_on_max_value (fun I : ℝ × ℝ => I.2) with
  | empty => exact fun e he _ => by simpa using hw ⟨le_rfl, zero_le_one⟩ he he.1
  | insert J S hJ hmax ih =>
    intro e he hle
    have hJm := hS.sub J (Finset.mem_insert_self _ _)
    have hS' : Family S := ⟨fun I hI => hS.sub I (Finset.mem_insert_of_mem hI),
      hS.disj.subset (by simp)⟩
    have h1 := ih hS' J.1 ⟨hJm.1, hJm.2.1.le.trans hJm.2.2⟩ fun I hI => by
      by_contra hlt
      refine Set.disjoint_left.mp (hS.disj (by simp [hI]) (by simp)
        (ne_of_mem_of_not_mem hI hJ)) ⟨(hS'.sub I hI).2.1, le_rfl⟩ ⟨not_le.mp hlt, hmax I hI⟩
    have h2 := hw ⟨hJm.1.trans hJm.2.1.le, hJm.2.2⟩ he (hle J (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hJ]
    linarith

/-- The mean square oscillation is at most the largest square. -/
theorem bias_div_le (h : BDens f M) (hlr : l < r) {B : ℝ}
    (hB : ∀ y ∈ Icc l r, (f y - f l)^2 ≤ B) : bias f l r / (r-l) ≤ B := by
  rw [div_le_iff₀ (sub_pos.mpr hlr)]
  refine (h.bias_le hlr (f l)).trans ?_
  have := intervalIntegral.integral_mono_on hlr.le (h.sq_int (f l) l r)
    (intervalIntegrable_const (c := B)) hB
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- **Bounded variation gives a finite roughness of order 1.** -/
theorem roughLE_of_bv (h : BDens f M) (hv : BoundedVariationOn f (Icc 0 1)) :
    RoughLE f 1 (eVariationOn f (Icc 0 1)).toReal := by
  intro S hS
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := hS.sum_mono (variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn h0)
  have e1 : variationOnFromTo f (Icc 0 1) 0 1 = (eVariationOn f (Icc 0 1)).toReal := by
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
  rw [variationOnFromTo.self, sub_zero, e1] at h1
  refine (Finset.sum_le_sum fun I hI => ?_).trans h1
  obtain ⟨a1, a2, a3⟩ := hS.sub I hI
  have m1 : I.1 ∈ Icc (0:ℝ) 1 := ⟨a1, a2.le.trans a3⟩
  have m2 : I.2 ∈ Icc (0:ℝ) 1 := ⟨a1.trans a2.le, a3⟩
  have h2 : variationOnFromTo f (Icc 0 1) 0 I.2 - variationOnFromTo f (Icc 0 1) 0 I.1 =
      (eVariationOn f (Icc 0 1 ∩ Icc I.1 I.2)).toReal := by
    rw [← variationOnFromTo.eq_of_le _ _ a2.le,
      ← variationOnFromTo.add hv.locallyBoundedVariationOn h0 m1 m2]
    ring
  rw [h2, sub_self, Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg, bias_div_le h a2 fun y hy => ?_⟩
  have h3 := eVariationOn.edist_le f (s := Icc 0 1 ∩ Icc I.1 I.2) (x := y) (y := I.1)
    ⟨⟨a1.trans hy.1, hy.2.trans a3⟩, hy⟩ ⟨m1, le_rfl, a2.le⟩
  have h4 : eVariationOn f (Icc 0 1 ∩ Icc I.1 I.2) ≠ ⊤ :=
    ((eVariationOn.mono f inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hv)).ne
  have h5 := ENNReal.toReal_mono h4 h3
  rw [← dist_edist, Real.dist_eq] at h5
  rw [← sq_abs]
  gcongr

/-- **A square integrable derivative gives a finite roughness of order 2.** -/
theorem roughLE_of_ac (h : BDens f M) (ha : AbsolutelyContinuousOnInterval f 0 1)
    (h2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1) :
    RoughLE f 2 (∫ x in (0:ℝ)..1, deriv f x ^ 2) := by
  intro S hS
  have hsub {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 hb
  have hi {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable (fun x => deriv f x ^ 2) volume a b := h2.mono_set (hsub h0 hab hb)
  have hw : MonotoneOn (fun x => ∫ y in (0:ℝ)..x, deriv f y ^ 2) (Icc 0 1) := by
    intro a ha b hb hab
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ha.1 ha.2)
      (hi ha.1 hab hb.2)]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _)
  have h3 := hS.sum_mono hw
  simp only [intervalIntegral.integral_same, sub_zero] at h3
  refine (Finset.sum_le_sum fun I hI => ?_).trans h3
  obtain ⟨a1, a2, a3⟩ := hS.sub I hI
  have hL := sub_pos.mpr a2
  rw [intervalIntegral.integral_interval_sub_left (hi le_rfl (a1.trans a2.le) a3)
    (hi le_rfl a1 (a2.le.trans a3))]
  have h4 := bias_div_le h a2 (B := (I.2-I.1) * ∫ y in I.1..I.2, deriv f y ^ 2) fun y hy => by
    have b1 : y ≤ 1 := hy.2.trans a3
    have b2 := ha.mono (hsub a1 hy.1 b1)
    rw [← b2.integral_deriv_eq_sub]
    rcases hy.1.eq_or_lt with h5 | h5
    · rw [← h5]; simp only [intervalIntegral.integral_same]
      have := intervalIntegral.integral_nonneg_of_forall (μ := volume) a2.le
        fun x => sq_nonneg (deriv f x)
      simpa using mul_nonneg hL.le this
    · refine (sq_int_le b2.intervalIntegrable_deriv (hi a1 hy.1 b1) h5).trans ?_
      exact mul_le_mul (by linarith [hy.2]) (intervalIntegral.integral_mono_interval le_rfl hy.1
        hy.2 (ae_of_all _ fun _ => sq_nonneg _) (hi a1 a2.le a3))
        (intervalIntegral.integral_nonneg_of_forall hy.1 fun _ => sq_nonneg _) hL.le
  rw [div_self two_ne_zero, Real.rpow_one, show (1:ℝ)-2 = -1 by norm_num, Real.rpow_neg_one,
    ← div_eq_mul_inv, div_le_iff₀ hL, mul_comm]
  exact h4

end OracleCount.RoughRisk
