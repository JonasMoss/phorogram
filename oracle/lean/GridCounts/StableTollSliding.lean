module
public import GridCounts.StableTollOverlapProb
public import GridCounts.StableTollTotalProb
import Mathlib.Tactic

/-! # Savings over a small set of sliding windows

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Split by starting index modulo K+1. Each class consists of disjoint
closed intervals. Use the full gain if the class is too large.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}

theorem tollFamily.phase (hK : 0 < K) (hI : ∀ i ∈ I, i+K ≤ j) (k : ℕ) :
    tollFamily (I.filter fun i => i%(K+1) = k) id (fun i => i+K) j := by
  have sep {a b : ℕ} (ha : a%(K+1) = k) (hb : b%(K+1) = k) (hlt : a < b) :
      a+K < b := by
    have h₁ := Nat.div_add_mod a (K+1)
    have h₂ := Nat.div_add_mod b (K+1)
    have hd : a/(K+1) < b/(K+1) :=
      lt_of_le_of_ne (Nat.div_le_div_right hlt.le) (fun he => by rw [he] at h₁; omega)
    have hm := Nat.mul_le_mul_left (K+1) hd
    rw [Nat.mul_succ] at hm
    omega
  refine ⟨fun i hi => ⟨Nat.lt_add_of_pos_right hK,hI _ (mem_filter.mp hi).1⟩,?_⟩
  intro i hi b hb hne
  have hi' := (mem_filter.mp hi).2
  have hb' := (mem_filter.mp hb).2
  exact (lt_or_gt_of_ne hne).imp (sep hi' hb') (sep hb' hi')

/-- The error is proportional to the window length, with no extra factor
for the position of a cut or the number of selected intervals. -/
theorem tollTotal.sliding (h : tollTotal S W x j D v e) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (he : 0 ≤ e) (hB : 0 ≤ B)
    (hg : tollGain S 0 x (fee W id v) j ≤ D*B)
    (hK : 0 < K) (hI : ∀ i ∈ I, i+K ≤ j) :
    ∑ i ∈ I, tollLocal S W x i (i+K) v ≤
      (K+1:ℝ)*(e*|v|) + I.card*((K:ℝ)*B) := by
  let f i := i%(K+1)
  have hmap (i : ℕ) (_ : i ∈ I) : f i ∈ range (K+1) :=
    mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
  have hcard : (∑ k ∈ range (K+1), (((I.filter fun i => f i = k).card):ℝ)) = I.card := by
    simpa using sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))
  rw [← sum_fiberwise_of_maps_to hmap,← hcard,sum_mul]
  have heq : (K+1:ℝ)*(e*|v|) = ∑ _k ∈ range (K+1), e*|v| := by simp
  rw [heq,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have hdis := tollFamily.phase hK hI k
  let J := I.filter fun i => f i = k
  by_cases hd : (J.card:ℝ)*K ≤ D
  · refine le_add_of_le_of_nonneg (h J id (fun i => i+K) hdis ?_) (by positivity)
    simpa using hd
  refine le_add_of_nonneg_of_le (by positivity) ((hdis.local_sum hx hs W v).trans (hg.trans ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge hd) hB

end OracleCount.GridCone
