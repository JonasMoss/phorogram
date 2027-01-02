module

public import PseudoRegular.QuadGrid
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem quad_tri (m : ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) =
      ∑ i ∈ range m, (f i i + 2 * ∑ d ∈ range i, f i (i-1-d)) := by
  simp_rw [Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ i ∈ range m, f k i)]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib, ih]
    have h : ∑ i ∈ range n, f i n = ∑ i ∈ range n, f n i :=
      sum_congr rfl fun i _ => hs i n
    rw [h, sum_range_reflect]
    ring

theorem lagMatrix_energy (m : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i, ∑ j, (lagMatrix m F i j)^2) = ∑ k ∈ range m, lagEnergy k (F k) := by
  let f := fun i j => (F (max i j) (max i j - min i j))^2
  have hs (i j) : f i j = f j i := by simp [f,max_comm,min_comm]
  refine (quad_tri m f hs).trans (sum_congr rfl fun k _ => ?_)
  simp only [f,max_self,min_self, Nat.sub_self, lagEnergy]
  congr 2
  refine sum_congr rfl fun d hd => ?_
  have h : k-1-d ≤ k := by omega
  have := mem_range.mp hd
  rw [max_eq_left h,min_eq_right h,show k-(k-1-d) = d+1 by omega]

theorem lagMatrix_value (m : ℕ) (F : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    quadValue (lagMatrix m F) g = ∑ k ∈ range m, lagForm k (F k) g := by
  let f := fun i j => g i * (F (max i j) (max i j - min i j) * g j)
  have hs (i j) : f i j = f j i := by unfold f; rw [max_comm,min_comm]; ring
  have ht : (lagMatrix m F).trace = ∑ k ∈ range m, F k 0 := by
    rw [Matrix.trace,← Fin.sum_univ_eq_sum_range (fun k => F k 0)]
    simp [lagMatrix]
  unfold quadValue Matrix.mulVec dotProduct
  simp_rw [mul_sum]
  change (∑ i : Fin m, ∑ j : Fin m, f i j) - _ = _
  rw [quad_tri m f hs,ht,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold lagForm
  rw [sum_range_succ',mul_sum]
  have h : (∑ d ∈ range k, 2 * f k (k-1-d)) =
      ∑ d ∈ range k, F k (d+1) * lagNoise g k (d+1) := by
    refine sum_congr rfl fun d hd => ?_
    have hb : k-1-d ≤ k := by omega
    have := mem_range.mp hd
    simp only [f,max_eq_left hb,min_eq_right hb,show k-(k-1-d) = d+1 by omega,
      lagNoise,Nat.succ_ne_zero,ite_false,show k-(d+1)= k-1-d by omega]
    ring
  rw [h]
  simp only [f,max_self,min_self,Nat.sub_self,lagNoise,ite_true]
  ring

end OracleCount.PseudoRegular
