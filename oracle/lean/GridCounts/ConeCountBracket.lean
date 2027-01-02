module

public import GridCounts.ConeUnitCounts
public import GridCounts.ConeUnitGrid
public import GridCounts.ConeBrownianGrid
import Mathlib.Tactic

/-! # Bracketing the sample by the unit-intensity walk

For oracle/notes/ratio-one-general.md, §3, Lemma 1. At a tested site,
bracket the raw count by counts at two ticks of the intensity clock.
Choose strictly smaller and larger levels to allow flat pieces of the
clock. The zero tick always gives the empty lower interval.
-/

open Set MeasureTheory ProbabilityTheory Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def centeredCount (P : Measure ℝ) (n : ℕ) (c l x : ℝ) (w : Batch) : ℝ :=
  c * ((countIn (Ioc l x) w:ℝ) - n * P.real (Ioc l x))

def tickWalk (q : ℕ → ℝ) (m : ℕ) (c : ℝ) (w : Batch) : C(unitInterval,ℝ) :=
  (c * √(m:ℝ)) • donskerWalk m (countStep q) w

variable {q : ℕ → ℝ} {m n i : ℕ} {l x c : ℝ}

private theorem countStep_sum (hq : Monotone q) (i : ℕ) (w : Batch) :
    ∑ j ∈ Finset.range i, countStep q j w =
      (countIn (Ioc (q 0) (q i)) w:ℝ) - i := by
  induction i with
  | zero => simp [countIn]
  | succ i ih =>
    have hsum : countIn (Ioc (q 0) (q (i+1))) w =
        countIn (Ioc (q 0) (q i)) w + countIn (Ioc (q i) (q (i+1))) w := by
      rw [← Ioc_union_Ioc_eq_Ioc (hq (Nat.zero_le i)) (hq (Nat.le_succ i))]
      unfold countIn
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : w.2 j ∈ Ioc (q 0) (q i)
      · have hne : w.2 j ∉ Ioc (q i) (q (i+1)) := fun h => h.1.not_ge hj.2
        simp [hj,hne]
      · simp [hj]
    rw [Finset.sum_range_succ,ih,hsum,Nat.cast_add,Nat.cast_succ,countStep]
    ring

theorem tickWalk_meshPoint (hq : Monotone q) (hm : 0 < m) (hi : i ≤ m) (c : ℝ) (w : Batch) :
    tickWalk q m c w (meshPoint m i) = c * ((countIn (Ioc (q 0) (q i)) w:ℝ) - i) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (m:ℝ)*(meshPoint m i).val = i := by
    rw [meshPoint_val hi,mul_div_cancel₀ _ hm'.ne']
  simp only [tickWalk,smul_apply,smul_eq_mul,donskerWalk_apply,
    brokenLine_apply,he,Nat.floor_natCast,sub_self,zero_mul,add_zero,countStep_sum hq]
  rw [← mul_assoc,mul_inv_cancel_right₀ (sqrt_pos.mpr hm').ne']

private theorem countIn_le {S T : Set ℝ} (h : S ⊆ T) (w : Batch) :
    (countIn S w:ℝ) ≤ countIn T w := by
  apply Nat.cast_le.mpr
  unfold countIn
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : w.2 i ∈ S
  · simp [hi,h hi]
  · simp [hi]

/-- Both bracketing indices are within two of the expected count.
The inequalities are pointwise in the sample, including on clock plateaux. -/
theorem count_bracket {P : Measure ℝ} [IsProbabilityMeasure P]
    (hq : Monotone q) (h0 : q 0 = l)
    (hmass : ∀ i ≤ m, (n:ℝ) * P.real (Ioc l (q i)) = i)
    (hc : 0 ≤ c) (ht : (n:ℝ) * P.real (Ioc l x) < m) (w : Batch) :
    ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧
      |(i:ℝ) - n * P.real (Ioc l x)| ≤ 2 ∧ |(j:ℝ) - n * P.real (Ioc l x)| ≤ 2 ∧
      tickWalk q m c w (meshPoint m i) - 2*c ≤ centeredCount P n c l x w ∧
      centeredCount P n c l x w ≤ tickWalk q m c w (meshPoint m j) + 2*c := by
  let F := fun z => (n:ℝ) * P.real (Ioc l z)
  have hF : Monotone F := fun _ _ h =>
    mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_right h)) (Nat.cast_nonneg _)
  have hx : 0 ≤ F x := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  let k := ⌊F x⌋₊
  have hl : (k:ℝ) ≤ F x := Nat.floor_le hx
  have hr : F x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k < m := Nat.cast_lt.mp (hl.trans_lt ht)
  have hm : 0 < m := Nat.zero_lt_of_lt hk
  let i := k-1
  let j := k+1
  have hi : i ≤ m := (Nat.sub_le _ _).trans hk.le
  have hj : j ≤ m := hk
  have hi' : (i:ℝ) ≤ F x := (Nat.cast_le.mpr (Nat.sub_le k 1)).trans hl
  have hi'' : (k:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show k ≤ i+1 by unfold i; omega)
  have hj' : (j:ℝ) = (k:ℝ)+1 := Nat.cast_succ _
  have hleft : Ioc l (q i) ⊆ Ioc l x := by
    by_cases hz : i = 0
    · simp [hz,h0]
    have hik : (i:ℝ) < k := Nat.cast_lt.mpr (by unfold i at *; omega)
    have he : F (q i) < F x := (hmass i hi).trans_lt (hik.trans_le hl)
    exact Ioc_subset_Ioc_right (lt_of_not_ge fun h => he.not_ge (hF h)).le
  have hright : Ioc l x ⊆ Ioc l (q j) := by
    have he : F x < F (q j) := hr.trans_eq (hj'.symm.trans (hmass _ hj).symm)
    exact Ioc_subset_Ioc_right (lt_of_not_ge fun h => he.not_ge (hF h)).le
  have hil : |(i:ℝ)-F x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hjr : |(j:ℝ)-F x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨i,j,hi,hj,hil,hjr,?_⟩
  rw [tickWalk_meshPoint hq hm hi,tickWalk_meshPoint hq hm hj,h0,centeredCount]
  unfold F at hil hjr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (countIn_le hleft w) hc,
      mul_le_mul_of_nonneg_left (abs_le.mp hil).1 hc]
  · linarith only [mul_le_mul_of_nonneg_left (countIn_le hright w) hc,
      mul_le_mul_of_nonneg_left (abs_le.mp hjr).2 hc]

end OracleCount.GridCone
