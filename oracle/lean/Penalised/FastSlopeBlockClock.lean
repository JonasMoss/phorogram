module
public import Penalised.FastSlopeBlockKmt
import Mathlib.Tactic

/-! Read both slope orientations from the same Wiener path. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockClock
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}

open scoped NNReal

def orient (b : ℝ) (B : Path) := if 0 ≤ b then B else -B

def read (b a d : ℝ) (B : Path) := WienerClock.look a d (orient b B)

theorem law {d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (b : ℝ) :
    MeasurePreserving (read b a d) wiener wiener := by
  by_cases hb : 0 ≤ b
  · rw [show read b a d = WienerClock.look a d by ext W; simp [read,orient,hb]]
    exact WienerClock.law ha hd
  constructor
  · exact (WienerClock.law ha hd).measurable.comp
      (show Measurable (orient b) by unfold orient; simp only [hb,ite_false]; fun_prop)
  refine Eq.trans (Measure.map_congr ?_) (scaledPath_map wiener_brownian.neg ha hd)
  filter_upwards with W
  have hc : Continuous (fun t => Local.clock (-(fun s : ℝ≥0 => fun X : Path => X s)) a d t W) := by
    unfold Local.clock
    simp only [Pi.neg_apply]
    fun_prop
  ext t
  rw [scaledPath,dite_eq_left hc]
  simp [Local.clock,read,orient,hb,WienerClock.look,Real.coe_toNNReal _ hd.le,
    Real.coe_toNNReal _ ha,Real.coe_toNNReal',div_eq_inv_mul]

theorem factor (s : Scale b u r h L) (hc : (n:ℝ)*h^3 = L) :
    √(n:ℝ)*√(h*r*u) = (n:ℝ)*h^2*r*|b|/√L := by
  have hh := s.width
  have hr := s.length
  have hu := s.height
  have hL := s.level
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),div_pow,sq_sqrt hL.le,
    mul_pow,sq_abs,← hc,← s.balance]
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (hL.trans_eq hc.symm) (by positivity)
  field_simp

theorem increment (s : Scale b u r h L) (hc : (n:ℝ)*h^3 = L) (B : Path)
    (a : ℝ) (hl : 0 ≤ e.1) (ht : 0 ≤ e.2) :
    let V := read b a (h*r*u) B
    √(n:ℝ)*(B (a+h*r*u*e.2)-B (a+h*r*u*e.1)) =
      (n:ℝ)*h^2*r*(b/√L)*(V e.2-V e.1) := by
  have hh := s.width
  have hr := s.length
  have hu := s.height
  have hq : 0 < √(h*r*u) := by positivity
  have hf := factor s hc
  simp only [read,WienerClock.look,ContinuousMap.coe_mk]
  unfold orient
  split
  · rename_i hb
    rw [abs_of_nonneg hb] at hf
    rw [max_eq_left hl,max_eq_left ht,
      show (n:ℝ)*h^2*r*(b/√L) = √(n:ℝ)*√(h*r*u) by rw [hf];ring]
    field_simp
    ring
  rename_i hb
  rw [abs_of_neg (lt_of_not_ge hb)] at hf
  rw [max_eq_left hl,max_eq_left ht,
    show (n:ℝ)*h^2*r*(b/√L) = -(√(n:ℝ)*√(h*r*u)) by rw [hf];ring]
  simp only [neg_apply]
  field_simp
  ring

end OracleCount.Penalised.Extreme.Fast.SlopeBlockClock
