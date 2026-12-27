module
public import Penalised.FastSlopeSumMask
import Mathlib.Tactic

/-! The uncovered and excess charges on an observable fit are integrable. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMissed
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip SlopeSumFree SlopeSumOptimum SlopeSumLocal SlopeSumMask AttainedFamily PressureIntegral SlopeSumPressure
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}
variable {γ v : ℝ} {ν : Measure (Fin n → ℝ)} {P : ℝ → Bins}

variable {fit : (Fin n → ℝ) → Bins} {Z : ℕ → ℝ}
variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

def residue (G : Finset ℝ) (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ) (fit : (Fin n → ℝ) → Bins) :=
  ∫ Y, missed G γ f h L Y (fit Y) ∂ScanPooled.data f n

theorem measurable (hf : Continuous (ext f)) (hg : 0 ≤ γ) (G : Finset ℝ) (h L : ℝ) :
    Measurable (Function.uncurry (omitted G γ f h L (n := n))) := by
  have hu : MeasurableSet {q : (Fin n → ℝ) × ℝ × ℝ | covered G (tileWidth h L) q.2} := by
    have he : {q : (Fin n → ℝ) × ℝ × ℝ | covered G (tileWidth h L) q.2} =
        ⋃ x ∈ (G : Set ℝ), {q | x ≤ q.2.1 ∧ q.2.2 ≤ x + tileWidth h L} := by
      ext q
      simp [covered,and_left_comm]
    rw [he]
    exact MeasurableSet.biUnion G.finite_toSet.countable fun x _ =>
      (measurableSet_le measurable_const measurable_snd.fst).inter
        (measurableSet_le measurable_snd.snd measurable_const)
  have hc : Measurable fun q : (Fin n → ℝ) × ℝ × ℝ =>
      PressureValue.charge γ f h L q.1 {q.2} := by
    simp only [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton]
    exact (Measurable.ite (measurableSet_le
      (measurable_snd.snd.sub measurable_snd.fst) measurable_const).compl
      (MarkedMeas.cell_meas hf hg) measurable_const).const_mul _
  exact Measurable.ite hu ((hc.sub measurable_const).max measurable_const) hc

theorem range (R : Safe n k f α γ w h L) (hB : Valid w B) (G : Finset ℝ) (Y : Fin n → ℝ) :
    missed G γ f h L Y B ∈ Icc 0 (PressureValue.charge γ f h L Y B) := by
  have hL : 0 ≤ L := by linarith [R.level]
  have he (e) (he : e ∈ B) :
      omitted G γ f h L Y e ∈ Icc 0 (PressureValue.charge γ f h L Y {e}) := by
    have hq := cell_nonneg R (hB.1.proper _ he) Y
    unfold omitted
    split
    · exact ⟨le_max_right ..,max_le (sub_le_self _ (mul_nonneg R.small.1.le hL)) hq⟩
    exact ⟨hq,le_rfl⟩
  refine ⟨Finset.sum_nonneg fun e h => (he e h).1,(Finset.sum_le_sum fun e h =>
    (he e h).2).trans_eq ?_⟩
  simp only [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton,Finset.mul_sum]

theorem integrable [SFinite ν] (R : Safe n k f α γ w h L)
    (ho : EventMeas.Observable fit ν) (hv : ∀ᵐ Y ∂ν, Valid w (fit Y))
    (hi : Integrable (fun Y => PressureValue.charge γ f h L Y (fit Y)) ν) (G : Finset ℝ) :
    Integrable (fun Y => missed G γ f h L Y (fit Y)) ν := by
  refine hi.mono' (RawMeas.aemeasurable (g := omitted G γ f h L)
    (RawMeas.single ho) hv (measurable R.cont R.loss G h L)).aestronglyMeasurable ?_
  filter_upwards [hv] with Y hy
  have hh := range R hy G Y
  rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2

end OracleCount.Penalised.Extreme.Fast.SlopeSumMissed
