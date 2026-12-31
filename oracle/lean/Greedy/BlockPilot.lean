import Greedy.BlockTheorem
import GeneralPilot.Spline

/-!
# Lines from a spline fitted to the sample

The spline pilot on J equal cells is the projection of the sample onto continuous splines that are linear on
each cell. Each cell is cut into s blocks. On a block the pilot is one line (`pilot_line`), and its mean error is
small if J is small compared with n^(1/3) (`pilot_err`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount GreedyStuck
open OracleCount.GeneralPilot (sampleLaw oracleLoss sqDist linPilot hatKernel hatSum nodal)
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

variable {f : ℝ → ℝ} {n : ℕ}

/-- The projection of the sample onto linear splines with J equal cells. It is computed from the sample alone. -/
def pilot (J : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := linPilot (hatKernel J) X

/-- The slope of q on block i. -/
def slopeOf (q : ℝ → ℝ) (M i : ℕ) : ℝ := M*(q (lo M (i+1)) - q (lo M i))

/-- The value at 0 of the line through q at the ends of block i. -/
def baseOf (q : ℝ → ℝ) (M i : ℕ) : ℝ := q (lo M i) - slopeOf q M i*lo M i

theorem pilot_cont (J : ℕ) (X : Fin n → ℝ) : Continuous (pilot J X) := by
  obtain ⟨c, hc⟩ := GeneralPilot.linPilot_hat J X
  rw [pilot, hc]; exact GeneralPilot.hatSum_cont J c

theorem pilot_meas (J : ℕ) (x : ℝ) : Measurable fun X : Fin n → ℝ => pilot J X x :=
  GeneralPilot.measurable_linPilot_hat J n x

theorem slope_meas (J M i : ℕ) : Measurable fun X : Fin n → ℝ => slopeOf (pilot J X) M i :=
  ((pilot_meas J _).sub (pilot_meas J _)).const_mul _

theorem base_meas (J M i : ℕ) : Measurable fun X : Fin n → ℝ => baseOf (pilot J X) M i :=
  (pilot_meas J _).sub ((slope_meas J M i).mul_const _)

/-- The pilot is a line on each block. -/
theorem pilot_line {s J : ℕ} (hs : 0 < s) (X : Fin n → ℝ) {i : ℕ} (hi : i < s*J) {x : ℝ}
    (hx : x ∈ Icc (lo (s*J) i) (lo (s*J) (i+1))) :
    pilot J X x = lineAt (baseOf (pilot J X) (s*J) i) (slopeOf (pilot J X) (s*J) i) x := by
  obtain ⟨c, hc⟩ := GeneralPilot.linPilot_hat J X
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hM : 0 < s*J := Nat.mul_pos hs hJ
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hk : i/s < J := Nat.div_lt_of_lt_mul hi
  have k1 : ((i/s:ℕ):ℝ)*s ≤ i := by exact_mod_cast Nat.div_mul_le_self i s
  have k2 : (i:ℝ)+1 ≤ (((i/s:ℕ):ℝ)+1)*s := by exact_mod_cast Nat.lt_div_mul_add hs |>.trans_eq (by ring)
  have key : ∀ y ∈ Icc (lo (s*J) i) (lo (s*J) (i+1)), pilot J X y =
      c (i/s) + (c (i/s+1) - c (i/s))*(J*y - (i/s:ℕ)) := by
    intro y hy
    have e1 : lo (s*J) i = i/(s*J) := by unfold lo; push_cast; rfl
    have e2 : lo (s*J) (i+1) = (i+1)/(s*J) := by unfold lo; push_cast; rfl
    rw [e1, e2] at hy
    have h1 := (div_le_iff₀ (by positivity)).mp hy.1
    have h2 := (le_div_iff₀ (by positivity)).mp hy.2
    rw [pilot, hc]
    refine GeneralPilot.hatSum_cell hk c ?_ ?_
    · refine le_of_mul_le_mul_right (k1.trans ?_) hs'; linarith
    · refine le_of_mul_le_mul_right (le_trans ?_ k2) hs'; linarith
  have hw := lo_width hM i
  have hlt := (lo_lt hM i).le
  unfold lineAt baseOf slopeOf
  rw [key x hx, key _ ⟨le_rfl, hlt⟩, key _ ⟨hlt, le_rfl⟩]
  have hw2 : ((s*J:ℕ):ℝ)*(lo (s*J) (i+1) - lo (s*J) i) = 1 := by
    rw [hw]; field_simp
  linear_combination (-(c (i/s+1) - c (i/s))*J*(x - lo (s*J) i))*hw2

theorem pilot_lineErr (hf : ContinuousOn f (Icc 0 1)) {s J : ℕ} (hs : 0 < s) (hJ : 0 < J) (X : Fin n → ℝ) :
    lineErr f (s*J) (baseOf (pilot J X) (s*J)) (slopeOf (pilot J X) (s*J)) = sqDist (pilot J X) f := by
  have hM : 0 < s*J := Nat.mul_pos hs hJ
  have hci : ∀ k < s*J, IntervalIntegrable (fun x => (pilot J X x - f x)^2) volume (lo (s*J) k) (lo (s*J) (k+1)) := by
    intro k hk
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (lo_lt hM k).le]
    exact ((pilot_cont J X).continuousOn.sub (hf.mono (Icc_subset_Icc (lo_nonneg _ _) (lo_le_one hk)))).pow 2
  have h := intervalIntegral.sum_integral_adjacent_intervals hci
  rw [lo_end hM, lo_zero] at h
  rw [sqDist, ← h]
  refine Finset.sum_congr rfl fun i hi => intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (lo_lt hM i).le] at hx
  change (f x - _)^2 = (pilot J X x - f x)^2
  rw [← pilot_line hs X (Finset.mem_range.mp hi) hx]; ring

/-- **The mean error of the pilot.** -/
theorem pilot_err (h : H1Density f) (hn : 1 ≤ n) {J : ℕ} (hJ : 0 < J) :
    Integrable (fun X => sqDist (pilot J X) f) (sampleLaw f n) ∧
      ∫ X, sqDist (pilot J X) f ∂sampleLaw f n ≤ sqDist (nodal J f) f + 4*J/n :=
  ⟨(GeneralPilot.linPilot_risk_le h (GeneralPilot.hatKernel_good' hJ) hn).1, GeneralPilot.cand_risk h hn hJ⟩

end GreedyBlock
