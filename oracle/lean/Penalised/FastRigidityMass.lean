module
public import Penalised.FastRigiditySplit
import Mathlib.Tactic

/-! Total absolute deviation is additive. Its geometric mean with the count is superadditive and controls the horizontal translation at each split. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityMass
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid SurvivalWindow
open scoped Classical

variable {m : ℕ} {G : Grid m} {B E D : Bins} {x y : ℝ}

def deviation (D : Bins) := ∑ e ∈ D, |e.2-e.1-1|
def squares (D : Bins) := ∑ e ∈ D, (e.2-e.1-1)^2
def weight (D : Bins) := √(D.card * deviation D)

theorem dev_pos (D : Bins) : 0 ≤ deviation D := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem sq_pos (D : Bins) : 0 ≤ squares D := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem deviation_le (hd : piece G x y D) (hc : 0 < D.card) :
    |y-(x+D.card)| ≤ deviation D := by
  have he : ∑ e ∈ D, (e.2-e.1-1) = y-(x+D.card) := by
    rw [Finset.sum_sub_distrib,ShapePatch.sum_length hd.1 (RigiditySplit.span hd hc),
      Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  rw [← he]
  exact Finset.abs_sum_le_sum_abs _ _

theorem cauchy (D : Bins) : deviation D ^ 2 ≤ D.card * squares D := by
  simpa [deviation,squares] using D.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ))
    (fun e => |e.2-e.1-1|)

theorem concave {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(a*b) + √(c*d) ≤ √((a+c)*(b+d)) := by
  have e : √(a*b)*√(c*d) = √(a*d)*√(c*b) := by
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity),show a*b*(c*d) = a*d*(c*b) by ring]
  apply (le_sqrt (by positivity) (by positivity)).mpr
  nlinarith [sq_sqrt (mul_nonneg ha hb),sq_sqrt (mul_nonneg hc hd),
    sq_sqrt (mul_nonneg ha hd),sq_sqrt (mul_nonneg hc hb),sq_nonneg (√(a*d)-√(c*b))]

theorem combine (h : Disjoint B E) : weight B + weight E ≤ weight (B ∪ E) := by
  have he : deviation (B ∪ E) = deviation B + deviation E := Finset.sum_union h
  unfold weight
  rw [he,Finset.card_union_of_disjoint h,Nat.cast_add]
  exact concave (by positivity) (dev_pos B) (by positivity) (dev_pos E)

theorem shift_le (hd : piece G x y B) (hc : 0 < B.card) (h : Disjoint B E) :
    √(E.card * |y-(x+B.card)|) ≤ weight (B ∪ E) := by
  have he : deviation (B ∪ E) = deviation B + deviation E := Finset.sum_union h
  rw [weight,he,Finset.card_union_of_disjoint h,Nat.cast_add]
  exact sqrt_le_sqrt (mul_le_mul (le_add_of_nonneg_left (by positivity))
    ((deviation_le hd hc).trans (le_add_of_nonneg_right (dev_pos E))) (abs_nonneg _)
    (by positivity))

end OracleCount.Penalised.Extreme.Fast.RigidityMass
