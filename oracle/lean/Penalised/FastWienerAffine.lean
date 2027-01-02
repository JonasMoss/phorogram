module
public import Penalised.FastWienerMap
import Mathlib.Tactic

/-! Exact change of time on both random terms, including the path integral. See oracle/notes/response-dilation.md, Dilation and the observable. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerAffine
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap
open scoped Classical

variable {T l r s : ℝ} {D : Bins}

def atTime (a s x : ℝ) := a+s^2*x
def stretch (a s : ℝ) (D : Bins) := WienerMap.image (atTime a s) D
def viewed (a s : ℝ) := look a (s^2)

theorem mono (a s : ℝ) : Monotone (atTime a s) := fun _ _ h =>
  add_le_add_right (mul_le_mul_of_nonneg_left h (sq_nonneg s)) _

theorem eval (a : ℝ) (hs : 0 < s) (W : Path) (hl : 0 ≤ l) :
    viewed a s W l = (W (atTime a s l) - W a)/s := by
  simp [viewed,look,atTime,max_eq_left hl,sqrt_sq hs.le]

theorem area (a : ℝ) (hs : 0 < s) (W : Path) (hl : 0 ≤ l) (hr : l ≤ r) :
    (∫ x in l..r, viewed a s W x) =
      ((s^2)⁻¹ * (∫ x in atTime a s l..atTime a s r, W x) - (r-l)*W a)/s := by
  have he : (∫ x in l..r, viewed a s W x) =
      ∫ x in l..r, (W (a+s^2*x)-W a)/s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    exact fun x hx => eval a hs W (hl.trans hx.1)
  rw [he,intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((show Continuous fun x => W (a+s^2*x) by fun_prop).intervalIntegrable l r) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_comp_mul_left (fun y => W (a+y)) (by positivity : s^2 ≠ 0),
    smul_eq_mul,intervalIntegral.integral_comp_add_left]
  rfl

def weighted (s t : ℝ) (W : Path) (e : Bin) :=
  s^6 * cubic e + 1 - t*s^3 * xterm W e - t^2 * Local.noise W e

theorem edge (a : ℝ) (hs : 0 < s) (t : ℝ) (W : Path) (hl : 0 ≤ l) (hr : l < r) :
    bill W t (WienerMap.pair (atTime a s) (l,r)) = weighted s t (viewed a s W) (l,r) := by
  have he : atTime a s r - atTime a s l = s^2 * (r-l) := by unfold atTime; ring
  have hx : s^3 * xterm (viewed a s W) (l,r) =
      xterm W (WienerMap.pair (atTime a s) (l,r)) := by
    simp only [xterm,Local.cross,WienerMap.pair,area a hs W hl hr.le,eval a hs W hl,
      eval a hs W (hl.trans hr.le),he]
    field_simp
    ring
  have hq : Local.noise W (WienerMap.pair (atTime a s) (l,r)) =
      Local.noise (viewed a s W) (l,r) := by
    simp only [Local.noise,WienerMap.pair,eval a hs W hl,eval a hs W (hl.trans hr.le),he]
    have := sub_pos.mpr hr
    field_simp
    ring
  rw [bill,weighted,hq,← hx]
  simp only [cubic,WienerMap.pair,he]
  ring

theorem total (a : ℝ) (hs : 0 < s) (t : ℝ) (W : Path) (h : Fits 0 T D) :
    sumCost W t (stretch a s D) = ∑ e ∈ D, weighted s t (viewed a s W) e := by
  have hin : Function.Injective (atTime a s) := fun x y hxy =>
    mul_left_cancel₀ (by positivity : s^2 ≠ 0) (add_left_cancel hxy)
  have hi : InjOn (WienerMap.pair (atTime a s)) ↑D := fun _ _ _ _ he =>
    Prod.ext (hin (congrArg Prod.fst he)) (hin (congrArg Prod.snd he))
  unfold sumCost stretch WienerMap.image
  rw [Finset.sum_image hi]
  exact Finset.sum_congr rfl fun e he => edge a hs t W (h.1.proper _ he).1 (h.1.proper _ he).2.1

end OracleCount.Penalised.Extreme.Fast.WienerAffine
