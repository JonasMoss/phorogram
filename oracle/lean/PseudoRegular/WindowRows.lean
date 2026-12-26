module

public import PseudoRegular.WindowBand
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Finset

/-- Row contribution to the squared Hilbert-Schmidt norm, recording a
symmetric matrix by lower triangular rows in order of increasing lag. -/
def lagEnergy (k : ℕ) (f : ℕ → ℝ) :=
  f 0 ^ 2 + 2*∑ d ∈ range k, f (d+1)^2

/-- Row of the bin projection at offset r within a bin of width w. -/
def lagBin (w r d : ℕ) : ℝ := if d ≤ r then (w:ℝ)⁻¹ else 0

theorem lag_prefix {k r : ℕ} (hr : r ≤ k) (w : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ range k, f (d+1) * lagBin w r (d+1)) =
    (∑ d ∈ range r, f (d+1)) / w := by
  rw [sum_div]
  refine (sum_subset (range_mono hr) (f := fun d => f (d+1) * lagBin w r (d+1)) ?_).symm.trans ?_
  · intro d _ hd
    simp [lagBin,show ¬ d+1 ≤ r from fun h => hd (mem_range.mpr h)]
  exact sum_congr rfl fun d hd => by simp [lagBin,show d+1 ≤ r from mem_range.mp hd,div_eq_mul_inv]

theorem lag_energy_sub {k r : ℕ} (hr : r ≤ k) (w : ℕ) (f : ℕ → ℝ) :
    lagEnergy k (fun d => f d - lagBin w r d) =
    lagEnergy k f + (1+2*(r:ℝ))/(w:ℝ)^2 -
      2/w*(f 0 + 2*∑ d ∈ range r, f (d+1)) := by
  have he : (∑ d ∈ range k, lagBin w r (d+1)^2) = (r:ℝ)/(w:ℝ)^2 := by
    simp_rw [sq]
    rw [lag_prefix hr w (lagBin w r)]
    have h : ∑ d ∈ range r, lagBin w r (d+1) = ∑ _d ∈ range r, (w:ℝ)⁻¹ :=
      sum_congr rfl fun d hd => by simp [lagBin,show d+1 ≤ r from mem_range.mp hd]
    rw [h,sum_const,card_range,nsmul_eq_mul]
    simp [div_eq_mul_inv,mul_assoc]
  unfold lagEnergy
  simp_rw [sub_sq, mul_assoc, sum_add_distrib,sum_sub_distrib,← mul_sum,lag_prefix hr,he]
  simp only [lagBin,Nat.zero_le,ite_true,div_eq_mul_inv,inv_pow]
  ring

end OracleCount.PseudoRegular
