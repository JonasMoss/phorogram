module
public import Penalised.FastSlopeSumBoundary
import Mathlib.Tactic

/-! For positive tilt the full empirical score is bounded above by the clipped version, and all marks on the exterior are nonpositive. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumClip
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}
variable {γ v : ℝ} {ν : Measure (Fin n → ℝ)} {P : ℝ → Bins}

def mark (γ : ℝ) (f : ℝ → ℝ) (h L v : ℝ) (Y : Fin n → ℝ) (e : ℝ × ℝ) :=
  max (-L) (min L (-v * PressureValue.charge γ f h L Y {e}/h))

theorem bounded (hL : 0 ≤ L) (γ : ℝ) (f : ℝ → ℝ) (h v : ℝ) (Y : Fin n → ℝ) (e : ℝ × ℝ) :
    |mark γ f h L v Y e| ≤ L :=
  abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩

theorem cell_nonneg (R : Safe n k f α γ w h L)
    {e : ℝ × ℝ} (he : Bias.Inside e) (Y : Fin n → ℝ) :
    0 ≤ PressureValue.charge γ f h L Y {e} := by
  rw [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton]
  apply mul_nonneg (sq_nonneg _)
  split
  · exact MarkedCrude.nonneg (fun x hx => (R.values x hx).1) R.loss R.sample he
  exact le_rfl

theorem nonpos (R : Safe n k f α γ w h L) (hv : 0 ≤ v)
    {e : ℝ × ℝ} (he : Bias.Inside e) (Y : Fin n → ℝ) :
    -v * PressureValue.charge γ f h L Y {e} ≤ h*mark γ f h L v Y e ∧
    mark γ f h L v Y e ≤ 0 := by
  have hq := cell_nonneg R he Y
  have hh := R.small.1
  have ha := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hq) hh.le
  unfold mark
  rw [min_eq_right (ha.trans (by linarith [R.level]))]
  exact ⟨(div_le_iff₀' hh).mp (le_max_right ..),max_le (by linarith [R.level]) ha⟩

theorem expression (γ : ℝ) (f : ℝ → ℝ) (h L p v α : ℝ) (Y : Fin n → ℝ) (B : Bins) :
    capped γ f h L p v α Y B = h*∑ e ∈ B, marked α p Y (mark γ f h L v Y) e := by
  simp only [capped,marked,Finset.sum_add_distrib,← criterion_sum,mul_add,mark]

theorem sandwich (R : Safe n k f α γ w h L) (hv : 0 ≤ v)
    (hb : ∀ e ∈ B, Bias.Inside e) (Y : Fin n → ℝ) (p : ℝ) :
    scoreAt α γ f h L p v Y B ≤ capped γ f h L p v α Y B ∧
    capped γ f h L p v α Y B ≤ scoreAt α γ f h L p 0 Y B := by
  constructor
  · rw [expression,SlopeSumGlue.score_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [scoreAt,marked,mul_add]
    linarith only [(nonpos R hv (hb e he) Y).1]
  rw [scoreAt,zero_mul,sub_zero,expression]
  simp only [marked,Finset.sum_add_distrib,← criterion_sum,mul_add,add_le_iff_nonpos_right]
  exact mul_nonpos_of_nonneg_of_nonpos R.small.1.le
    (Finset.sum_nonpos fun e he => (nonpos R hv (hb e he) Y).2)

theorem unperturbed (hL : 0 ≤ L) (γ : ℝ) (f : ℝ → ℝ) (h p α : ℝ) (Y : Fin n → ℝ) (B : Bins) :
    capped γ f h L p 0 α Y B = scoreAt α γ f h L p 0 Y B := by
  simp [capped,scoreAt,min_eq_right hL,max_eq_right (neg_nonpos.mpr hL)]


theorem code (hf : Continuous (ext f)) (hg : 0 ≤ γ) (n : ℕ) (α h L p v : ℝ) :
    Measurable fun q : (Fin n → ℝ) × Code => capped γ f h L p v α q.1 (decode q.2) := by
  have hu : Measurable fun q : (Fin n → ℝ) × Code =>
      ∑ e ∈ decode q.2, mark γ f h L v q.1 e := by
    refine sum_meas measurable_snd (g := fun q => mark γ f h L v q.1) ?_
    intro e he
    have hh : Measurable fun q : (Fin n → ℝ) × Code => PressureValue.charge γ f h L q.1 {e q} := by
      simp only [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton]
      exact (Measurable.ite (measurableSet_le (he.snd.sub he.fst) measurable_const).compl
        ((MarkedMeas.cell_meas (n := n) hf hg).comp (measurable_fst.prodMk he))
        measurable_const).const_mul _
    exact measurable_const.max (measurable_const.min ((hh.const_mul _).div_const _))
  exact ((criterion_meas α p n).const_mul h).add (hu.const_mul h)

theorem negative (R : Safe n k f α γ w h L) (hv : v ≤ 0)
    (hb : ∀ e ∈ B, Bias.Inside e) (Y : Fin n → ℝ) (p : ℝ) :
    scoreAt α γ f h L p 0 Y B ≤ capped γ f h L p v α Y B ∧
    capped γ f h L p v α Y B ≤ scoreAt α γ f h L p v Y B := by
  have hL : 0 ≤ L := by linarith [R.level]
  have hm (e) (he : e ∈ B) :
      0 ≤ mark γ f h L v Y e ∧ h*mark γ f h L v Y e ≤ -v * PressureValue.charge γ f h L Y {e} := by
    have hq := mul_nonneg (neg_nonneg.mpr hv) (cell_nonneg R (hb e he) Y)
    have hi := le_min hL (div_nonneg hq R.small.1.le)
    rw [mark,max_eq_right ((neg_nonpos.mpr hL).trans hi)]
    exact ⟨hi,(le_div_iff₀' R.small.1).mp (min_le_right ..)⟩
  constructor
  · rw [scoreAt,zero_mul,sub_zero,expression]
    simp only [marked,Finset.sum_add_distrib,← criterion_sum,mul_add,le_add_iff_nonneg_right]
    exact mul_nonneg R.small.1.le (Finset.sum_nonneg fun e he => (hm e he).1)
  rw [expression,SlopeSumGlue.score_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [scoreAt,marked,mul_add]
  linarith only [(hm e he).2]

end OracleCount.Penalised.Extreme.Fast.SlopeSumClip
