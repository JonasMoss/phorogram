module

public import PseudoRegular.WindowEnergy
public import PseudoRegular.WindowCorrection
public import PseudoRegular.WindowScan
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Finset
variable {m j : ℕ}

/-- The residual quadratic form, using the same triangular kernel for
every run on this mesh. -/
def ScanRun.noise (r : ScanRun m j) (δ : ℝ) (g : ℕ → ℝ) :=
  ∑ a ∈ range r.q, ∑ k ∈ range r.w,
    lagForm (r.i+a*r.w+k) (fun d => tent (scanWidth δ) d - lagBin r.w k d) g

def ScanRun.gap (r : ScanRun m j) (δ : ℝ) :=
  (r.q:ℝ)*(r.ratio δ-1)^2*(2+r.ratio δ)/2

theorem ScanRun.gap_eq (r : ScanRun m j) (δ : ℝ) :
    r.gap δ = r.q*((r.w*δ)^3/12 + 1) - regularK*r.len δ := by
  have hq : (0:ℝ) < r.q := by exact_mod_cast r.hq
  have h := count_penalty (H := r.len δ) hq
  unfold gap ratio
  unfold len at *
  rw [Nat.cast_mul] at h ⊢
  field_simp at h
  linear_combination -(r.q:ℝ)/24 * h

theorem ScanRun.gain_eq (r : ScanRun m j) (δ : ℝ) (g : ℕ → ℝ) :
    r.gain δ (windowB (scanWidth δ)) g = r.noise δ g - r.gap δ := by
  let B := windowB (scanWidth δ) g
  have h (a : ℕ) :
      (∑ k ∈ range r.w, lagForm (r.i+a*r.w+k)
        (fun d => tent (scanWidth δ) d - lagBin r.w k d) g) =
      ((r.w*δ)^3/12 + 1) -
      modelCost 1 1 δ g (r.i+a*r.w) (r.i+(a+1)*r.w) -
      (B (r.i+(a+1)*r.w)-B (r.i+a*r.w)) := by
    rw [window_block _ _ _ r.hw]
    simp only [modelCost,one_pow,one_mul,Nat.succ_mul,← Nat.add_assoc,B,
      show (↑(r.i+a*r.w+r.w):ℝ) - ↑(r.i+a*r.w) = r.w by push_cast; ring]
    ring
  have ht := sum_range_sub (fun a => B (r.i+a*r.w)) r.q
  simp only [zero_mul,add_zero] at ht
  rw [gain,noise,gap_eq]
  simp_rw [h,sum_sub_distrib]
  rw [sum_sub_distrib] at ht
  rw [ht,sum_const,card_range,nsmul_eq_mul]
  unfold stretch B
  ring

end OracleCount.PseudoRegular
