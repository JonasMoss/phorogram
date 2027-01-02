module
public import Penalised.FastSlopeBlockSite
import Mathlib.Tactic

/-! Uniform count estimates after freezing the probability clock and removing the bridge endpoint. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockIncrements
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable (s : Site f b m u y h r L Z T ε)
include s

theorem clocks (hx : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |frozen f u y h r t-frozen f u y h r a| ≤ coarse h Z ∧
    |time f y h r t-time f y h r a| ≤ 3*coarse h Z := by
  have hh := s.scale.width
  have hr := s.scale.length
  have hu := s.scale.height
  have ha := hx.1
  have ht' := ht.1
  have hi : |frozen f u y h r t-frozen f u y h r a| ≤ coarse h Z := by
    rw [frozen,frozen,add_sub_add_left_eq_sub,abs_le]
    constructor <;> linarith only [(s.frozenTime hx).2,(s.frozenTime ht).2,
      show 0 ≤ h*r*u*t by positivity,show 0 ≤ h*r*u*a by positivity]
  have hc : fine h Z ≤ coarse h Z := by
    rw [show fine h Z = coarse h Z ^ 2 by unfold fine coarse; ring]
    rw [sq]
    exact mul_le_of_le_one_right (by unfold coarse; positivity) s.clock
  refine ⟨hi,abs_le.mpr ?_⟩
  constructor <;> linarith only [abs_le.mp hi,abs_le.mp (s.close hx),abs_le.mp (s.close ht),hc]

variable (g : Good h Z f X B)
include g

theorem clock_error (hx : a ∈ Icc 0 T) :
    |B (time f y h r a)-B (frozen f u y h r a)| ≤ 2*h*Z^5 := by
  have hh := s.scale.width
  obtain ⟨hl,hu⟩ := s.realTime hx
  obtain ⟨hq,hr⟩ := (s.frozenTime hx).1
  refine (g.narrow _ _ hl hq (by linarith) hr (s.close hx)).trans_eq ?_
  rw [fine,sqrt_mul (by positivity),sqrt_sq hh.le,
    show Z^8 = (Z^4)^2 by ring,sqrt_sq (by positivity)]
  ring

theorem wide (hx : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |B (frozen f u y h r t)-B (frozen f u y h r a)| ≤ 2*√h*Z^3 := by
  have hh := s.scale.width
  obtain ⟨hl,hu⟩ := (s.frozenTime hx).1
  obtain ⟨hq,hr⟩ := (s.frozenTime ht).1
  refine (g.wide _ _ hq hl hr hu (clocks s hx ht).1).trans_eq ?_
  rw [coarse,sqrt_mul hh.le,show Z^4 = (Z^2)^2 by ring,sqrt_sq (by positivity)]
  ring

theorem bridge (hx : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |(B (time f y h r t)-B (time f y h r a)-
        (time f y h r t-time f y h r a)*(B 1-B 0)) -
      (B (frozen f u y h r t)-B (frozen f u y h r a))| ≤ 10*h*Z^5 := by
  have he : |(time f y h r t-time f y h r a)*(B 1-B 0)| ≤ 6*h*Z^5 := by
    rw [abs_mul]
    have := s.scale.width
    exact (mul_le_mul (clocks s hx ht).2 g.last (abs_nonneg _)
      (by unfold coarse; positivity)).trans_eq (by unfold coarse;ring)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp (clock_error s g hx),
    abs_le.mp (clock_error s g ht)]

theorem counts (hx : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (he : a ≤ t) :
    |(n:ℝ)*massErr f X (coord y h r a) (coord y h r t) -
        √(n:ℝ)*(B (frozen f u y h r t)-B (frozen f u y h r a))| ≤
      2*Z+√(n:ℝ)*(10*h*Z^5) := by
  have hi := g.approx.interval (s.start.trans (s.inside hx).1)
    ((s.scale.mono y).monotone he) ((s.inside ht).2.trans s.stop)
  refine (abs_sub_le _ _ _).trans (add_le_add hi ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bridge s g hx ht) (sqrt_nonneg _)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockIncrements
