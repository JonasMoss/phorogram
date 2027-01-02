module
public import Penalised.FastFlankCriterion
import Mathlib.Tactic

/-! Continuous-path costs and the finite experiment. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerCost
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu SurvivalSample SurvivalConfidence
open scoped Classical

variable {m : ℕ} {G : Grid m} {l r t : ℝ} {D : Bins}

def Fits (l r : ℝ) (D : Bins) : Prop :=
  Patch (fun _ => True) l r D ∧ ∀ e ∈ D, e.2-e.1 ∈ Icc (1/2:ℝ) 2

theorem fits (h : legal G D) : Fits 0 (m*G.step) D :=
  ⟨⟨h.1.proper,fun _ _ => ⟨trivial,trivial⟩,h.1.sep,h.1.covers⟩,h.2⟩

def cubic (e : Bin) := (e.2-e.1)^3 / 2
def xterm (W : Path) (e : Bin) := -2 * Local.cross W (√6) e
def bill (W : Path) (t : ℝ) (e : Bin) :=
  cubic e + 1 - t * xterm W e - t^2 * Local.noise W e

def sumCost (W : Path) (t : ℝ) (D : Bins) := ∑ e ∈ D, bill W t e

theorem expansion (W : Path) (t : ℝ) (D : Bins) :
    sumCost W t D = (∑ e ∈ D, cubic e) + (D.card:ℝ) -
      t * (∑ e ∈ D, xterm W e) - t^2 * (∑ e ∈ D, Local.noise W e) := by
  simp [sumCost,bill,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]

def pot (W : Path) (t x : ℝ) :=
  2*x^3 + 2*√6*t*(x * W x - ∫ y in (0:ℝ)..x, W y)

theorem inc (W : Path) {x : ℝ} (hx : vertex G x) :
    RefreshPrune.noise G (sample G W) x = W x - W 0 := by
  obtain ⟨i,rfl⟩ := hx
  exact at_vertex G W (Nat.le_of_lt_succ i.isLt)

theorem edge (W : Path) (t : ℝ) (hl : vertex G l) (hr : vertex G r) (hh : l < r) :
    LongResponse.Interlace.edge (path G (t • sample G W)) l r =
      pot W t r - pot W t l - bill W t (l,r) := by
  have h := SurvivalPenalty.identity (Y := path G (t • sample G W)) (u := t*W l) (v := t*W r)
    hh (by rw [RefreshPrune.path_eq,RefreshPrune.path_eq,inc W hl,inc W hr]; ring)
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (W.continuous.intervalIntegrable (0:ℝ) l) (W.continuous.intervalIntegrable l r)
  rw [h]
  simp only [pot,SurvivalPenalty.potential,SurvivalPenalty.loss,SurvivalPenalty.remainder,
    bill,xterm,Local.noise,cubic,Local.cross,← ha]
  ring

theorem gain_eq (W : Path) (t : ℝ) (h : legal G D) :
    PressureGrid.gain G (t • sample G W) D = pot W t (m*G.step) - pot W t 0 - sumCost W t D := by
  have hH : 0 < (m:ℝ)*G.step := mul_pos (Nat.cast_pos.mpr G.size) G.pos
  unfold PressureGrid.gain sumCost
  rw [← ShapePatch.sum_sub h.1 hH,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e he =>
    edge W t (h.1.knots _ he).1 (h.1.knots _ he).2 (h.1.proper _ he).2.1

def pick (G : Grid m) (t : ℝ) (W : Path) := select G (t • sample G W)

theorem valid (hg : Full G) (t : ℝ) (W : Path) : legal G (pick G t W) :=
  FlankLocal.valid hg _

theorem best (hg : Full G) (t : ℝ) (W : Path) (hd : legal G D) :
    sumCost W t (pick G t W) ≤ sumCost W t D := by
  have h := (winner G).best (t • sample G W) D ((hg D).mpr hd)
  rw [gain_eq W t hd,gain_eq W t (FlankLocal.valid hg (t • sample G W))] at h
  unfold pick
  linarith only [h]

end OracleCount.Penalised.Extreme.Fast.WienerCost
