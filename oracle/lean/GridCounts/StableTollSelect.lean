module
public import GridCounts.StableTollRadius
import Mathlib.Tactic

/-! # Disjoint intervals carrying concentrated increments

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep a largest available radius. Every discarded increment fits
inside the fivefold interval of a retained center, where maximality
bounds the total gain.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}

theorem tollRadius.select {I : Finset ℕ} {p : ℕ → ℕ}
    (hm : ∀ a b, a ≤ b → b ≤ j → G a ≤ G b) (hK : 0 < K)
    (hI : I ⊆ range (j/K)) (hp : ∀ i ∈ I, tollRadius G j K (tollBlock j K i) (p i) C) :
    let s := tollBlock j K
    ∃ J ⊆ I, tollFamily J (fun i => s i-2*p i) (fun i => s i+2*p i) j ∧
      ∑ i ∈ I, tollRise G j K i ≤ 5*C*∑ i ∈ J, (p i:ℝ) := by
  intro s
  let L i := s i-2*p i
  let U i := s i+2*p i
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,Subset.rfl,by simp [tollFamily],by simp⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image I p h
    obtain ⟨hk,hl,hr,_,he⟩ := hp i hi
    change 2*p i ≤ s i at hl
    change s i+2*p i ≤ j at hr
    let A (k : ℕ) := U k < L i ∨ U i < L k
    let T := I.filter A
    have hnot : i ∉ T := by
      simp [T,A,U,L]
      omega
    have ht : T ⊂ I := ssubset_iff_of_subset (filter_subset _ _) |>.mpr ⟨i,hi,hnot⟩
    obtain ⟨J,hJ,hdis,hbound⟩ := ih T ht (ht.1.trans hI) (fun k h => hp k (ht.1 h))
    have hsep (k) (hh : k ∈ J) : U k < L i ∨ U i < L k := (mem_filter.mp (hJ hh)).2
    refine ⟨insert i J,insert_subset hi (hJ.trans ht.1),⟨?_,?_⟩,?_⟩
    · intro k h
      rcases mem_insert.mp h with rfl|h
      · dsimp only; constructor <;> omega
      exact hdis.1 k h
    · intro k h₁ m h₂ hne
      rcases mem_insert.mp h₁ with rfl|hkJ <;> rcases mem_insert.mp h₂ with rfl|hmJ
      · exact (hne rfl).elim
      · exact (hsep _ hmJ).symm
      · exact hsep _ hkJ
      · exact hdis.2 _ hkJ _ hmJ hne
    have hsum : ∑ k ∈ I with ¬ A k, tollRise G j K k ≤ C*((5*p i:ℕ):ℝ) := by
      refine le_trans ?_ (he (5*p i) (by omega))
      refine tollRise.sum hm ((filter_subset _ _).trans hI)
        (by change s i-5*p i ≤ min (s i+5*p i) j; omega) (min_le_right ..) ?_
      intro k h
      obtain ⟨hkI,hk'⟩ := mem_filter.mp h
      have hp' := hmax k hkI
      have he' : s (k+1) ≤ s k+K := by
        unfold s tollBlock
        rw [min_eq_left (tollBlock.start (hI hkI) hK),Nat.succ_mul (k+1)]
        exact min_le_left ..
      have hj : s (k+1) ≤ j := min_le_right ..
      unfold A U L at hk'
      change s i-5*p i ≤ s k ∧ s (k+1) ≤ min (s i+5*p i) j
      omega
    rw [sum_insert (fun h => hnot (hJ h)),← sum_filter_add_sum_filter_not I A]
    push_cast at hsum
    exact (add_le_add hbound hsum).trans_eq (by ring)

end OracleCount.GridCone
