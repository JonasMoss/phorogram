module
public import GridCounts.StableTollHorizon
import Mathlib.Tactic

/-! # How many prefix tests can exceed their savings threshold

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Sum all savings increments across sliding intervals of K+1 knots.
An increment contributes at most K+1 times.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

theorem toll_slide_sum (G : ℕ → ℝ) (j n : ℕ)
    (hm : ∀ i k, i ≤ k → k ≤ j → G i ≤ G k) (h₀ : 0 ≤ G 0) :
    ∑ i ∈ range j, (G (min (i+n) j) - G i) ≤ n * G j := by
  let F := fun k => G (min k j)
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonpos fun i h => by
      rw [Nat.add_zero,min_eq_left (mem_range.mp h).le,sub_self]
  | succ n ih =>
    have ht : ∑ i ∈ range j, (F (i+n+1) - F (i+n)) ≤ G j := by
      simp_rw [show ∀ i : ℕ, i+n+1 = i+1+n from fun i => by omega]
      rw [sum_range_sub (fun i => F (i+n))]
      unfold F
      rw [min_eq_right (Nat.le_add_right j n)]
      exact sub_le_self _ (h₀.trans (hm _ _ (Nat.zero_le _) (min_le_right ..)))
    rw [Nat.cast_succ,add_mul,one_mul]
    refine le_trans (le_of_eq ?_) (add_le_add ih ht)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold F; rw [← Nat.add_assoc]; ring

def tollLarge (G : ℕ → ℝ) (j K : ℕ) (γ : ℝ) :=
  (range j).filter fun i => γ < G (min (i+1+K) j) - G i

theorem Route.toll_large (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (F : ℝ → ℝ → ℝ) (K : ℕ) (γ : ℝ) :
    ((tollLarge (tollGain S l x F) j K γ).card:ℝ)*γ ≤ ((K:ℝ)+1)*tollGain S l x F j := by
  let G := tollGain S l x F
  have hm (i k : ℕ) (hi : i ≤ k) (hk : k ≤ j) : G i ≤ G k := hx.toll_gain_mono hs hi hk F
  have h₀ : 0 ≤ G 0 := by
    have h := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites]) (Nat.zero_le j) F).2
    rw [tollPrefix_empty] at h
    exact sub_nonneg.mpr h
  have h := toll_slide_sum G j (K+1) hm h₀
  rw [Nat.cast_add,Nat.cast_one] at h
  simp_rw [← Nat.add_assoc,show ∀ i : ℕ, i+K+1 = i+1+K from fun i => by omega] at h
  refine le_trans ?_ h
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (s:=tollLarge G j K γ)
    (g:=fun i => G (min (i+1+K) j) - G i) (fun i hi => (mem_filter.mp hi).2.le)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ =>
    sub_nonneg.mpr (hm _ _ (le_min (by omega) (mem_range.mp hi).le) (min_le_right ..)))

end OracleCount.GridCone
