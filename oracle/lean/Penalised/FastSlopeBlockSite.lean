module
public import Penalised.FastSlopeBlockEvent
import Mathlib.Tactic

/-! Control of the true and frozen probability clocks using only deterministic local density estimates. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockSite
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

def time (f : ℝ → ℝ) (y h r x : ℝ) := prim f (coord y h r x)
def frozen (f : ℝ → ℝ) (u y h r x : ℝ) := prim f y + h*r*u*x

structure Site (f : ℝ → ℝ) (b m u y h r L Z T ε : ℝ) : Prop where
  scale : Scale b u r h L
  derivative : m*r = b*√6
  large : 1 ≤ Z
  level : 1 ≤ L
  small : h ≤ 1
  lower : 1 ≤ r*Z
  upper : r ≤ Z
  high : u ≤ Z
  span : T ≤ Z
  start : 0 ≤ y
  stop : coord y h r T ≤ 1
  cont : Continuous f
  prob : ∀ x ∈ Icc (0:ℝ) 1, prim f x ∈ Icc (0:ℝ) 1
  near : ∀ x ∈ Icc y (coord y h r T), |f x-u| ≤ h*Z^4
  linear : ∀ x ∈ Icc y (coord y h r T), |f x-u-m*(x-y)| ≤ h*ε
  clock : coarse h Z ≤ 1

variable (s : Site f b m u y h r L Z T ε)
include s

theorem Site.inside (hx : a ∈ Icc 0 T) : coord y h r a ∈ Icc y (coord y h r T) :=
  ⟨by simpa only [coord,mul_zero,add_zero] using (s.scale.mono y).monotone hx.1,
   (s.scale.mono y).monotone hx.2⟩

theorem Site.realTime (hx : a ∈ Icc 0 T) : time f y h r a ∈ Icc (0:ℝ) 1 :=
  s.prob _ ⟨s.start.trans (s.inside hx).1,(s.inside hx).2.trans s.stop⟩

theorem Site.frozenTime (hx : a ∈ Icc 0 T) :
    frozen f u y h r a ∈ Icc (0:ℝ) 2 ∧ h*r*u*a ≤ coarse h Z := by
  have hy := s.prob _ ⟨s.start,(s.inside hx).1.trans ((s.inside hx).2.trans s.stop)⟩
  have hh := s.scale.width
  have hr := s.scale.length
  have hu := s.scale.height
  have hz := zero_lt_one.trans_le s.large
  have ha := hx.1
  have h : h*r*u*a ≤ coarse h Z := calc
    _ ≤ h*Z*Z*Z := by gcongr; exact s.upper; exact s.high; exact hx.2.trans s.span
    _ ≤ _ := by
      rw [coarse,show h*Z*Z*Z = h*Z^3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.large (by decide)) hh.le
  unfold frozen
  exact ⟨⟨add_nonneg hy.1 (by positivity),by linarith only [hy.2,h,s.clock]⟩,h⟩

theorem Site.close (hx : a ∈ Icc 0 T) :
    |time f y h r a - frozen f u y h r a| ≤ fine h Z := by
  have hh := s.scale.width
  have hr := s.scale.length
  have hz := zero_lt_one.trans_le s.large
  have he := (s.inside hx).1
  rcases he.eq_or_lt with he|he
  · rw [show a = 0 from (s.scale.mono y).injective (by simpa [coord] using he.symm)]
    simp only [time,frozen,coord,mul_zero,add_zero,sub_self,abs_zero,fine]
    positivity
  have ha := ShapeLinear.average (D := 0) (y := y) (v := u) s.cont he
    (fun x hx' => by
      simpa only [zero_mul,sub_zero] using s.near x ⟨hx'.1,hx'.2.trans (s.inside hx).2⟩)
  simp only [ShapeLinear.slopeMean,zero_mul,zero_div,sub_zero] at ha
  have hq : coord y h r a-y ≤ h*Z^4 := by
    rw [coord,add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.upper hh.le) hx.1).trans
      ((mul_le_mul_of_nonneg_left (hx.2.trans s.span) (by positivity : 0 ≤ h*Z)).trans
        ((show h*Z*Z = h*Z^2 by ring).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.large (by decide)) hh.le)))
  have hi : time f y h r a - frozen f u y h r a =
      (ShapeResidual.avg f y (coord y h r a)-u)*(coord y h r a-y) := by
    rw [ShapeResidual.avg,sub_mul,div_mul_cancel₀ _ (sub_pos.mpr he).ne',time,frozen,coord]
    ring
  rw [hi,abs_mul,abs_of_pos (sub_pos.mpr he)]
  exact (mul_le_mul ha hq (sub_pos.mpr he).le (by positivity)).trans_eq (by unfold fine; ring)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockSite
