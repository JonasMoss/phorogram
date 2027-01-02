module
public import GridCounts.ConeLoss
import Mathlib.Tactic

/-! # The exact cost of merging adjacent bins

For oracle/notes/ratio-one-general.md, §3, Lemma 2, (3.1).
The two fees differ by the between-bin contrast and one price.
Only continuity of the target on the two bins is needed here.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def chordSlope (M : ℝ → ℝ) (a b : ℝ) : ℝ := (M b-M a)/(b-a)

def binMean (q : ℝ → ℝ) (a b : ℝ) : ℝ := (∫ z in a..b, q z)/(b-a)

variable {a b c : ℝ} {q : ℝ → ℝ}

private theorem constant_fee_change (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (x y : ℝ) :
    (∫ z in a..b, (x-q z)^2) - (∫ z in a..b, (y-q z)^2) =
    (b-a)*(x-y)*(x+y-2*binMean q a b) := by
  have eq (z) : (x-q z)^2-(y-q z)^2 = (x^2-y^2) - (2*(x-y))*q z := by ring
  have hi (s : ℝ) : IntervalIntegrable (fun z => (s-q z)^2) volume a b :=
    ((continuousOn_const.sub hq).pow 2).intervalIntegrable_of_Icc hab.le
  rw [← intervalIntegral.integral_sub (hi x) (hi y)]
  simp_rw [eq]
  have hq' : IntervalIntegrable (fun z => (2*(x-y))*q z) volume a b :=
    (continuousOn_const.mul hq).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_sub intervalIntegrable_const hq',
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  unfold binMean
  have h := (sub_pos.mpr hab).ne'
  field_simp
  ring

private theorem merge_algebra {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (x y z Q R : ℝ) (hz : (l+r)*z = l*x+r*y) :
    l*(z-x)*(z+x-2*Q) + r*(z-y)*(z+y-2*R) =
      l*r/(l+r)*((Q-R)^2 - ((x-y)-(Q-R))^2) := by
  have h : z = (l*x+r*y)/(l+r) := (eq_div_iff (by positivity)).mpr (by rw [mul_comm,hz])
  rw [h]
  field_simp
  ring

theorem histogramFee_merge (M : ℝ → ℝ) (price : ℝ)
    (hab : a < b) (hbc : b < c) (hq : ContinuousOn q (Icc a c)) :
    histogramFee M q price a c - (histogramFee M q price a b + histogramFee M q price b c) =
      (b-a)*(c-b)/(c-a)*((binMean q a b-binMean q b c)^2 -
        ((chordSlope M a b-chordSlope M b c)-(binMean q a b-binMean q b c))^2) - price := by
  have hl := hq.mono (Icc_subset_Icc le_rfl hbc.le)
  have hr := hq.mono (Icc_subset_Icc hab.le le_rfl)
  let z := chordSlope M a c
  have hsum : (b-a)+(c-b) = c-a := by ring
  have he : ((b-a)+(c-b))*z = (b-a)*chordSlope M a b + (c-b)*chordSlope M b c := by
    unfold z chordSlope
    rw [hsum, mul_div_cancel₀ _ (sub_pos.mpr (hab.trans hbc)).ne',
      mul_div_cancel₀ _ (sub_pos.mpr hab).ne',mul_div_cancel₀ _ (sub_pos.mpr hbc).ne']
    ring
  have h := merge_algebra (sub_pos.mpr hab) (sub_pos.mpr hbc) _ _ _
    (binMean q a b) (binMean q b c) he
  rw [hsum] at h
  have hi : ContinuousOn (fun u => (z-q u)^2) (Icc a c) := (continuousOn_const.sub hq).pow 2
  have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hi.mono (Icc_subset_Icc le_rfl hbc.le)).intervalIntegrable_of_Icc hab.le)
    ((hi.mono (Icc_subset_Icc hab.le le_rfl)).intervalIntegrable_of_Icc hbc.le)
  rw [← h, ← constant_fee_change hab hl, ← constant_fee_change hbc hr]
  unfold histogramFee
  unfold z chordSlope at *
  linarith only [ht]

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {i n : ℕ}

/-- An optimal path beats the path that deletes only its middle site. -/
theorem BestPath.no_merge (hx : BestPath S F x n) (hi : i+2 ≤ n) :
    F (x i) (x (i+1)) + F (x (i+1)) (x (i+2)) ≤ F (x i) (x (i+2)) := by
  let y : ℕ → ℝ := fun j => if j = 0 then x i else x (i+2)
  have hm (j) (_ : j ≤ 1) : y j ∈ S := by
    unfold y
    split <;> exact hx.mem _ (by omega)
  have hin (j) (hj : j < 1) : y j < y (j+1) := by
    have h : j = 0 := by omega
    simpa [h,y] using hx.mono (show i < i+2 by omega) hi
  have h := hx.segment (show i ≤ i+2 by omega) hi y 1 rfl rfl hm hin
  rw [← pathCost_add _ _ (Nat.le_succ i) (Nat.le_succ (i+1)),pathCost_single,
    pathCost_single,pathCost_single] at h
  exact h

end OracleCount.GridCone
