module
public import Penalised.FastSlopeBlockPatch
import Mathlib.Tactic

/-! The uncapped empirical charge with a common telescoping baseline for every regular competitor. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockCompare
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}

def budget (α γ p v u r h L M δ : ℝ) :=
  scoreError α p u r h L M δ + |v| * lossError γ u r h M δ

def cost (α γ p v u y h r L : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (W : Path) (e : Bin) :=
  let l := coord y h r e.1
  let t := coord y h r e.2
  u^α * (affine α p u X l t + (potential L W e.2 - potential L W e.1) -
    actual α p u X l t) + v * (MarkedBase.cell γ f X (physical y h r e)/h^3)

structure Control (γ b u y h r L M δ a t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (W : Path) : Prop where
  scale : Scale b u r h L
  window : Window u h M δ
  size : (n:ℝ)*h^3 = L
  cont : Continuous f
  truth : ∀ x ∈ Icc a t, Near u h M δ (f (coord y h r x)) (trend b x)
  counts : ∀ e : Bin, a ≤ e.1 → e.2 ≤ t → e.2-e.1 ∈ Icc (1/4:ℝ) 4 →
    Near u h M δ (height X y h r e) (SlopeBlockModel.target b L W e) ∧
    Near u h M δ (fitted γ X y h r e) (SlopeBlockModel.target b L W e)

theorem Control.term (c : Control γ b u y h r L M δ a t f X W) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (p v : ℝ) (hl : a ≤ e.1) (ht : e.2 ≤ t) (hw : e.2-e.1 ∈ Icc (1/4:ℝ) 4) :
    |cost α γ p v u y h r L f X W e -
      u^α * WienerPhysical.item L p v (u^γ/u^α) W e| ≤
        (e.2-e.1)*budget α γ p v u r h L M δ := by
  obtain ⟨hx,hy⟩ := c.counts e hl ht hw
  have hs := SlopeBlockScore.score c.scale c.window c.size ha p hw.1 hx
  have hq := SlopeBlockLoss.loss c.scale c.window c.cont hg (by linarith [hw.1] : e.1 < e.2)
    hy (fun x h => c.truth x ⟨hl.trans h.1,h.2.trans ht⟩)
  have hu := rpow_pos_of_pos c.scale.height α
  let l := coord y h r e.1
  let d := coord y h r e.2
  rw [show cost α γ p v u y h r L f X W e - u^α * WienerPhysical.item L p v (u^γ/u^α) W e =
    v*(MarkedBase.cell γ f X (physical y h r e)/h^3 - u^γ*riskTerm L W e) -
    u^α * (actual α p u X l d - affine α p u X l d - (SlopeBlockModel.gain L W e - p)) by
      unfold cost l d WienerPhysical.item SlopeBlockModel.gain riskTerm
      dsimp only
      field_simp
      ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg v)) hs).trans_eq
    (by unfold budget; ring)

def base (α p u y h r L a t : ℝ) (X : Fin n → ℝ) (W : Path) :=
  u^α * (affine α p u X (coord y h r a) (coord y h r t) +
    (potential L W t - potential L W a))

theorem total (s : Scale b u r h L) (hD : Regular a t D) (ht : a < t)
    (hw : h/L^6 < h*r/4) (α γ p v y : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (W : Path) :
    (∑ e ∈ D, cost α γ p v u y h r L (ext f) X W e) =
      base α p u y h r L a t X W -
        PressureValue.scoreAt α γ f h L p v X (SlopeBlockPatch.cells y h r D)/h := by
  have hh := s.width
  have hr := s.length
  have hu := rpow_pos_of_pos s.height α
  have he := piece hD.1 hh hr y
  have hs := s.mono y ht
  have h₁ := ShapePatch.sum_affine he hs α p u X
  have h₂ := sum_actual α p u X (SlopeBlockPatch.cells y h r D)
  rw [sum_cells hh hr] at h₁ h₂
  dsimp only [cost,PressureValue.scoreAt,PressureValue.charge]
  rw [all_long s hD hw,powerLoss,sum_cells hh hr,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,ShapePatch.sum_sub hD.1 ht (potential L W),
    ← Finset.mul_sum,← Finset.sum_div]
  simp only [physical,WienerMap.pair] at h₁ h₂
  rw [h₁,h₂,base]
  unfold MarkedBase.cell
  field_simp
  ring

theorem Control.compare (c : Control γ b u y h r L M δ a t (ext f) X W) (ha : 0 ≤ α)
    (hg : 0 ≤ γ) (p v : ℝ) (hw : h/L^6 < h*r/4) (ht : a < t) (hD : Regular a t D) :
    |base α p u y h r L a t X W -
      PressureValue.scoreAt α γ f h L p v X (SlopeBlockPatch.cells y h r D)/h -
        u^α * WienerPhysical.expense L p v (u^γ/u^α) W D| ≤
          (t-a)*budget α γ p v u r h L M δ := by
  rw [← total c.scale hD ht hw,WienerPhysical.expense,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum fun e he => c.term ha hg p v (hD.1.proper _ he).1
    (hD.1.proper _ he).2.2 (hD.2 e he)).trans_eq ?_
  rw [← Finset.sum_mul,ShapePatch.sum_length hD.1 ht]

end OracleCount.Penalised.Extreme.Fast.SlopeBlockCompare
