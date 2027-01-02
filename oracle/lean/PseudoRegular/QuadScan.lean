module

public import PseudoRegular.QuadLag
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {m j : ℕ}

private theorem scan_blocks (i q w : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (q*w), g (i+k) =
      ∑ a ∈ range q, ∑ k ∈ range w, g (i+a*w+k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    simp [Nat.add_assoc]

private theorem scan_rows (r : ScanRun m j) (δ : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ)
    (hf : ∀ k, f k (fun _ => 0) = 0) :
    ∑ k ∈ range m, f k (r.rows δ k) =
      ∑ a ∈ range r.q, ∑ k ∈ range r.w,
        f (r.i+a*r.w+k) (fun d => tent (scanWidth δ) d - lagBin r.w k d) := by
  let g (k : ℕ) := f k (r.rows δ k)
  have h0 (k : ℕ) (h : ¬(r.i ≤ k ∧ k < r.i+r.q*r.w)) : g k = 0 := by
    unfold g ScanRun.rows
    simp only [h,ite_false,hf]
  have hs : ∑ k ∈ range r.i, g k = 0 :=
    sum_eq_zero fun k hk => h0 k (fun h => not_lt_of_ge h.1 (mem_range.mp hk))
  have he := sum_subset (range_mono r.fit) (f := g)
    (fun k _ hk => h0 k (fun h => hk (mem_range.mpr h.2)))
  change ∑ k ∈ range m, g k = _
  rw [← he,sum_range_add,hs,zero_add,scan_blocks]
  refine sum_congr rfl fun a ha => sum_congr rfl fun k hk => ?_
  have h1 := Nat.mul_le_mul_right r.w (show a+1 ≤ r.q from mem_range.mp ha)
  rw [Nat.succ_mul] at h1
  have h2 := mem_range.mp hk
  have h3 : r.i ≤ r.i+a*r.w+k ∧ r.i+a*r.w+k < r.i+r.q*r.w := by omega
  have h4 : (r.i+a*r.w+k-r.i)%r.w = k := by
    rw [show r.i+a*r.w+k-r.i = k+a*r.w by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h2]
  unfold g ScanRun.rows
  simp only [h3,and_self,ite_true,h4]

theorem ScanRun.mat_energy (r : ScanRun m j) (δ : ℝ) :
    (∑ a, ∑ b, (r.mat δ a b)^2) = r.energy δ := by
  rw [mat,lagMatrix_energy]
  exact scan_rows r δ lagEnergy (fun k => by simp [lagEnergy])

theorem ScanRun.mat_value (r : ScanRun m j) (δ : ℝ) (g : ℕ → ℝ) :
    quadValue (r.mat δ) g = r.noise δ g := by
  rw [mat,lagMatrix_value]
  exact scan_rows r δ (fun k f => lagForm k f g) (fun k => by simp [lagForm])

end OracleCount.PseudoRegular
