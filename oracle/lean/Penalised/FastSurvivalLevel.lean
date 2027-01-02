module
public import Penalised.FastSurvivalCount
import Mathlib.Tactic

/-! One spatial level of retained innovations. Extra pruning and removal of boundary sites can only decrease the count. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalLevel
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalPair SurvivalKernel SurvivalCount
open scoped Classical

variable (P : Barrier) {x R F L : ℝ} {N : ℕ}

def atSite (x : ℝ) (i : ℕ) :=
  {W : Path | P.n*P.h ≤ x+i*P.h ∧ W ∈ P.node (x+i*P.h)}

theorem site_meas (x : ℝ) (i : ℕ) : MeasurableSet (atSite P x i) :=
  (MeasurableSet.const _).inter (P.meas _)

theorem sites (x : ℝ) (i j : ℕ) (hij : i ≤ j) :
    wiener.real (atSite P x i ∩ atSite P x j) ≤ weight P (j-i) := by
  by_cases hi : P.n*P.h ≤ x+i*P.h
  · have he : x+i*P.h+(↑(j-i:ℕ):ℝ)*P.h ≤ x+j*P.h := by
      rw [Nat.cast_sub hij]
      exact le_of_eq (by ring)
    refine le_trans (measureReal_mono ?_) (distance P hi he)
    exact fun _ h => ⟨h.1.2,h.2.2⟩
  simp [atSite,hi,SurvivalKernel.nonneg]

def count (x : ℝ) (N : ℕ) := number (atSite P x) N

theorem square (x : ℝ) (N : ℕ) :
    (∫ W, count P x N W ^ 2 ∂wiener) ≤
      2 * P.K^4 * ((N:ℝ)/P.n) * ((N:ℝ)/P.n + 4*(1+log N)) := by
  refine (second (N := N) (site_meas P x) (SurvivalKernel.nonneg P)
    (fun i j hij _ => sites P x i j hij)).trans ?_
  exact (mul_le_mul_of_nonneg_left (row P N) (by positivity : 0 ≤ (2:ℝ)*N)).trans_eq (by ring)

structure Size (P : Barrier) (N : ℕ) (R F L : ℝ) : Prop where
  ratio : 1 ≤ R
  scale : (N:ℝ)/P.n ≤ R
  cost : P.K ≤ F
  logs : log N ≤ L
  nonneg : 0 ≤ L

theorem size_bound (hs : Size P N R F L) :
    2 * P.K^4 * ((N:ℝ)/P.n) * ((N:ℝ)/P.n + 4*(1+log N)) ≤ 10 * F^4 * R^2 * (1+L) := by
  have hr := hs.ratio
  have hl := hs.nonneg
  have hk := P.pos
  have hf := hk.trans_le hs.cost
  have hz : (N:ℝ)/P.n + 4*(1+log N) ≤ 5*R*(1+L) := by
    nlinarith [hs.logs,hs.scale,mul_nonneg (sub_nonneg.mpr hr) hl]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  calc
    _ ≤ 2 * F^4 * R * (5*R*(1+L)) := by
      have hR : 0 ≤ R := by linarith
      gcongr
      · exact hs.cost
      · exact hs.scale
    _ = _ := by ring

theorem level (hs : Size P N R F L) (x : ℝ) :
    Integrable (fun W => count P x N W ^ 2) wiener ∧
    (∫ W, count P x N W ^ 2 ∂wiener) ≤ 10 * F^4 * R^2 * (1+L) :=
  ⟨(lp (site_meas P x) N).integrable_sq,(square P x N).trans (size_bound P hs)⟩

end OracleCount.Penalised.Extreme.Fast.SurvivalLevel
