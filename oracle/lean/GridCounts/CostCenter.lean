module
public import GridCounts.WindowAdjacent
import Mathlib.Tactic

/-! # Removing the chord of a cumulative path and the level of a target

For oracle/notes/ratio-one-general.md, §5, step 1, (5.1). On a fixed
window the change of squared error is independent of the partition,
including when the two competitors have different numbers of bins.
-/

open Set Real MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {M g : ℝ → ℝ} {A B D p : ℝ} {x : ℕ → ℝ} {n : ℕ}

def costCenter (M : ℝ → ℝ) (A B t : ℝ) := M t - M A - chordSlope M A B * (t-A)

def targetCenter (g : ℝ → ℝ) (A t : ℝ) := g t - g A

def costOffset (M g : ℝ → ℝ) (A B : ℝ) :=
  let d := chordSlope M A B - g A
  2*d*(M B - M A - ∫ t in A..B, g t) - d^2*(B-A)

theorem BoundedSlope.target_center (hg : BoundedSlope A B D g) :
    BoundedSlope A B D (targetCenter g A) := by
  refine ⟨hg.nonneg,hg.cont.sub continuousOn_const,hg.diff.sub_const _,fun t ht => ?_⟩
  unfold targetCenter
  rw [deriv_sub_const]
  exact hg.bound t ht

private theorem center_bin {a b : ℝ} (M : ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
    (hab : a < b) (A B p : ℝ) :
    let d := chordSlope M A B - g A
    histogramFee M g p a b - histogramFee (costCenter M A B) (targetCenter g A) p a b =
      2*d*(M b - M a - ∫ t in a..b, g t) - d^2*(b-a) := by
  let d := chordSlope M A B - g A
  let h := chordSlope M a b
  have hn := (sub_pos.mpr hab).ne'
  have he (t : ℝ) :
      chordSlope (costCenter M A B) a b - targetCenter g A t = (h-d) - g t := by
    unfold h d costCenter targetCenter chordSlope
    field_simp
    ring
  have hsq (t : ℝ) : (h-g t)^2 - (h-d-g t)^2 = (2*d*h-d^2)-2*d*g t := by ring
  have hi (s : ℝ) : IntervalIntegrable (fun t => (s-g t)^2) volume a b :=
    ((continuousOn_const.sub hg).pow 2).intervalIntegrable_of_Icc hab.le
  have hi' : IntervalIntegrable (fun t => 2*d*g t) volume a b :=
    (continuousOn_const.mul hg).intervalIntegrable_of_Icc hab.le
  unfold histogramFee
  rw [add_sub_add_right_eq_sub]
  change (∫ t in a..b, (h-g t)^2) -
    (∫ t in a..b, (chordSlope (costCenter M A B) a b - targetCenter g A t)^2) =
      2*d*(M b - M a - ∫ t in a..b, g t) - d^2*(b-a)
  simp_rw [he]
  rw [← intervalIntegral.integral_sub (hi h) (hi (h-d))]
  simp_rw [hsq]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi',
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  unfold h chordSlope
  field_simp
  ring

theorem pathCost_center (M : ℝ → ℝ) (hg : ContinuousOn g (Icc A B))
    (ha : x 0 = A) (hb : x n = B) (hi : ∀ i < n, x i < x (i+1)) (p : ℝ) :
    pathCost (histogramFee M g p) x 0 n =
      pathCost (histogramFee (costCenter M A B) (targetCenter g A) p) x 0 n +
        costOffset M g A B := by
  have hm : StrictMonoOn x (Iic n) :=
    strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ h => hi i h
  have hc (i : ℕ) (h : i < n) : ContinuousOn g (Icc (x i) (x (i+1))) := by
    apply hg.mono
    rw [← ha,← hb]
    exact Icc_subset_Icc (hm.monotoneOn (Nat.zero_le n) h.le (Nat.zero_le i))
      (hm.monotoneOn h (le_refl n) h)
  have ht := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := x) (n := n) fun i h => (hc i h).intervalIntegrable_of_Icc (hi i h).le
  rw [← sub_eq_iff_eq_add',pathCost,pathCost,Nat.Ico_zero_eq_range,← Finset.sum_sub_distrib]
  let d := chordSlope M A B - g A
  trans ∑ i ∈ Finset.range n, (2*d*(M (x (i+1)) - M (x i) - ∫ t in x i..x (i+1), g t)
      - d^2*(x (i+1)-x i))
  · exact Finset.sum_congr rfl fun i h =>
      center_bin M (hc i (Finset.mem_range.mp h)) (hi i (Finset.mem_range.mp h)) A B p
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun i => M (x i)),ht,Finset.sum_range_sub,ha,hb]
  rfl

theorem BestPath.cost_center (hx : BestPath S (histogramFee M g p) x n)
    (hg : ContinuousOn g (Icc A B)) (ha : x 0 = A) (hb : x n = B) :
    BestPath S (histogramFee (costCenter M A B) (targetCenter g A) p) x n := by
  refine ⟨hx.mem,hx.inc,?_⟩
  intro y m h0 hm hy hinc
  have h := hx.best y m h0 hm hy hinc
  rwa [pathCost_center M hg ha hb hx.inc p,
    pathCost_center M hg (h0.trans ha) (hm.trans hb) hinc p,add_le_add_iff_right] at h

end OracleCount.GridCone
