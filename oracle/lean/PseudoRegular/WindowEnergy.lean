module

public import PseudoRegular.WindowRows
public import PseudoRegular.WindowTriangle
public import PseudoRegular.WindowCross
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Finset

def blockEnergy (x : ℝ) (i w : ℕ) :=
  ∑ k ∈ range w, lagEnergy (i+k) (fun d => tent x d - lagBin w k d)

private theorem bin_energy {w : ℕ} (hw : 0 < w) :
    (∑ k ∈ range w, (1+2*(k:ℝ))/(w:ℝ)^2) = 1 := by
  have hh (n : ℕ) : (∑ k ∈ range n, (1+2*(k:ℝ))) = (n:ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  rw [← sum_div,hh,div_self (by positivity)]

private theorem block_energy_bound {x : ℝ} (hx : 0 < x) (hu : x ≤ 2)
    (i : ℕ) {w : ℕ} (hw : 0 < w) :
    blockEnergy x i w ≤ w*(2*x/3+x^3/2) + 1 -
      2/w*(∑ k ∈ range w, (x + 2*∑ d ∈ range k, tent x (d+1))) := by
  unfold blockEnergy
  simp_rw [lag_energy_sub (Nat.le_add_left _ i),sum_sub_distrib,sum_add_distrib,
    bin_energy hw,show tent x 0 = x by simp [tent],← mul_sum]
  have h := sum_le_card_nsmul (range w) (fun k => lagEnergy (i+k) (tent x))
    (2*x/3+x^3/2) (fun k _ => by
      unfold lagEnergy
      rw [show tent x 0 = x by simp [tent]]
      exact tent_sq_row hx hu _)
  rw [card_range,nsmul_eq_mul] at h
  simp_rw [sum_add_distrib,← mul_sum]
  linarith

theorem block_energy_sharp {x : ℝ} (hx : 0 < x) (i : ℕ) {w : ℕ} (hw : 0 < w)
    (h : w*x ≤ 4/3) :
    blockEnergy x i w ≤ 1/3+2/3*(w*x-1)^2 := by
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hu : x ≤ 2 := by nlinarith
  refine (block_energy_bound hx hu i hw).trans (le_trans ?_ (lag_residual hx hw' h))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (lag_cross hx w) (by positivity)) _


theorem block_energy_rough {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) (i : ℕ) {w : ℕ}
    (hw : 0 < w) : blockEnergy x i w ≤ 3*w*x+1 := by
  have hp : 0 ≤ 2/(w:ℝ)*(∑ k ∈ range w, (x + 2*∑ d ∈ range k, tent x (d+1))) := by
    unfold tent
    positivity
  refine (block_energy_bound hx hu i hw).trans ((sub_le_self _ hp).trans ?_)
  have he : 2*x/3 + x^3/2 ≤ 3*x := by nlinarith [mul_le_mul_of_nonneg_right (show x^2 ≤ 4 by nlinarith) hx.le]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg w)]

variable {m j : ℕ}

def scanWidth (δ : ℝ) := min (binRate*δ) 2

def ScanRun.energy (r : ScanRun m j) (δ : ℝ) :=
  ∑ a ∈ range r.q, blockEnergy (scanWidth δ) (r.i+a*r.w) r.w

def ScanRun.ratio (r : ScanRun m j) (δ : ℝ) := (r.w:ℝ)*(binRate*δ)

theorem ScanRun.energy_rough (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ) :
    r.energy δ ≤ 3*binRate*r.len δ + r.q := by
  have hv := binRate_pos
  have hx : 0 < scanWidth δ := by unfold scanWidth; positivity
  have h := sum_le_card_nsmul (range r.q)
    (fun a => blockEnergy (scanWidth δ) (r.i+a*r.w) r.w) (3*r.w*scanWidth δ+1)
    (fun a _ => block_energy_rough hx (min_le_right _ _) _ r.hw)
  rw [card_range,nsmul_eq_mul] at h
  refine h.trans ?_
  unfold len
  rw [Nat.cast_mul]
  have hs : scanWidth δ ≤ binRate*δ := min_le_left _ _
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (r.q:ℝ)*r.w by positivity)]

theorem ScanRun.energy_sharp (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ)
    (h : r.ratio δ ≤ 4/3) :
    r.energy δ ≤ r.q*(1/3+2/3*(r.ratio δ-1)^2) := by
  have hx := mul_pos binRate_pos hd
  have hu : binRate*δ ≤ 2 := by
    unfold ratio at h
    nlinarith [show 1 ≤ (r.w:ℝ) by exact_mod_cast r.hw]
  unfold energy scanWidth
  rw [min_eq_left hu]
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range r.q)
    (fun a => blockEnergy (binRate*δ) (r.i+a*r.w) r.w) (1/3+2/3*(r.ratio δ-1)^2)
    (fun a _ => block_energy_sharp hx _ r.hw h)

end OracleCount.PseudoRegular
