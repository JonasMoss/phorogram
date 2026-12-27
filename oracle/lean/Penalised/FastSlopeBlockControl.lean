module
public import Penalised.FastSlopeBlockHeight
import Mathlib.Tactic

/-! From the common KMT event to the hypotheses for every tested patch, including the KL adjustment. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockControl
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable (s : Site f b m u y h r L Z T ε)
include s

variable (g : Good h Z f X B) (hc : (n:ℝ)*h^3 = L)
include g hc

omit g in
theorem mixture {x : ℝ} (γ : ℝ) (hx : |x-u| ≤ h*(57*Z^6))
    (hn : h*reach Z/u ≤ 1/2) :
    |mixHeight (MarkedBase.mix γ n) x-x| ≤ h*(4*√h*Z^6) := by
  have hh := s.scale.width
  have hu := s.scale.height
  have hz := zero_lt_one.trans_le s.large
  have hn' := SlopeBlockUnits.count_pos s hc
  have hm : |MarkedBase.mix γ n| ≤ h^2 := by
    unfold MarkedBase.mix
    split
    · rw [abs_of_pos (by positivity : 0 < 1/(n:ℝ)),div_le_iff₀ hn',mul_comm]
      exact SlopeBlockUnits.size s hc
    simp [sq_nonneg]
  have hq : |1-x| ≤ 4*Z^6 := by
    have hk := (div_le_iff₀ hu).mp hn
    unfold reach at hk
    rw [abs_le]
    constructor <;> linarith only [hk,abs_le.mp hx,s.large,s.high,hu,
      le_self_pow₀ s.large (by decide : (6:ℕ) ≠ 0),show 0 ≤ h*Z^6 by positivity]
  rw [show mixHeight (MarkedBase.mix γ n) x-x = MarkedBase.mix γ n*(1-x) by
    unfold mixHeight;ring,abs_mul]
  have hp : h ≤ √h := (le_sqrt hh.le hh.le).mpr (by
    rw [sq];exact mul_le_of_le_one_right hh.le s.small)
  refine (mul_le_mul hm hq (abs_nonneg _) (sq_nonneg h)).trans ?_
  exact (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ h*(4*Z^6) by positivity)).trans_eq' (by ring) |>.trans_eq (by ring)

theorem control (γ : ℝ) (hε : 0 ≤ ε) (hn : h*reach Z/u ≤ 1/2) :
    Control γ b u y h r L (reach Z) (precision h Z ε) 0 T f X
      (read b (prim f y) (h*r*u) B) := by
  have hh := s.scale.width
  have hz := zero_lt_one.trans_le s.large
  have hz' : √h ≤ 1 := by simpa using sqrt_le_sqrt s.small
  refine ⟨s.scale,⟨s.scale.height,hh,by unfold reach;positivity,
    by unfold precision;positivity,hn⟩,hc,s.cont,?_,?_⟩
  · intro x hx
    have ha := s.inside hx
    constructor
    · refine (s.near _ ha).trans (mul_le_mul_of_nonneg_left ?_ hh.le)
      unfold reach
      exact (pow_le_pow_right₀ s.large (by decide : 4 ≤ (6:ℕ))).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    rw [show h*trend b x = m*(coord y h r x-y) by rw [trend,← s.derivative,coord];ring]
    exact (s.linear _ ha).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hh.le)
  intro e hl ht hw
  obtain ⟨ha,hb⟩ := raw s g hc hl ht hw.1
  have hm := mixture s hc γ ha hn
  have hu : 0 ≤ h*Z^6 := by positivity
  have hv : 0 ≤ h*√h*Z^6 := by positivity
  have ht' := mul_le_mul_of_nonneg_left hz' hu
  unfold Near SlopeBlockLoss.fitted reach precision
  refine ⟨⟨by linarith only [ha,hu],by linarith only [hb,hv]⟩,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hm,ht',hu]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hb,abs_le.mp hm]

end OracleCount.Penalised.Extreme.Fast.SlopeBlockControl
