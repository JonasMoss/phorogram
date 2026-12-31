module
public import GridCounts.StableTollBlocks
public import GridCounts.StableTollSupport
import Mathlib.Tactic

/-! # Few blocks have a positive barrier

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A positive barrier forces the entire preceding block into the
exceptional set of the growing prefix test. Those blocks are disjoint.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j m a b c d : ℕ} {ι : Type} {I : Finset ι} {f g : ι → ℕ}
variable {K i : ℕ} {e : ℝ}

def tollObstacles (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v : ℝ) :=
  (range (j/K)).filter fun i => 0 < tollBarrier S l W x j K i v

theorem Route.toll_obstacles {J : Finset ℕ} (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hK : 0 < K)
    (hw : tollWindow S l v γ (3*K) W x j J) (hg : 0 ≤ γ) :
    (tollObstacles S l W x j K v).card*K ≤ J.card := by
  let A := tollObstacles S l W x j K v
  let B (i : ℕ) := Finset.Ico (i*K) ((i+1)*K)
  let X (n : ℕ) := x (n+1)
  have hd : (↑A : Set ℕ).PairwiseDisjoint B := by
    intro i _ k _ hne
    refine disjoint_left.mpr fun n hn hn' => ?_
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    obtain ⟨hl',hr'⟩ := mem_Ico.mp hn'
    rcases lt_or_gt_of_ne hne with h|h
    · exact hr.not_ge ((Nat.mul_le_mul_right K h).trans hl')
    exact hr'.not_ge ((Nat.mul_le_mul_right K h).trans hl)
  have hnj (n) (hn : n ∈ A.biUnion B) : n+1 ≤ j := by
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    exact le_trans (mem_Ico.mp hn).2 (tollBlock.start (mem_filter.mp hi).1 hK)
  have hsub : (A.biUnion B).image X ⊆ J.image X := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    have h₁ : n+1 ≤ tollBlock j K i := le_min hr (le_trans hr (tollBlock.start hi hK))
    have h₂ : tollBlock j K i ≤ tollBlock j K (i+1) := by unfold tollBlock; gcongr; omega
    have h₃ : tollBlock j K (i+1) ≤ tollBlock j K (i+2) := by unfold tollBlock; gcongr; omega
    have hgap : tollBlock j K (i+1) - (n+1) ≤ 3*K := by
      unfold tollBlock
      simp only [Nat.succ_mul]
      omega
    by_contra hn'
    exact hp.not_ge ((hx.toll_barrier_le hs (Nat.le_succ_of_le hl) h₁ le_rfl h₃ W v).trans
      (hx.toll_window_pin hs hw hg (h₁.trans h₂) (min_le_right ..) hgap hn'))
  have h := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injOn (show Set.InjOn X ↑(A.biUnion B) from fun n hn k hk he =>
    Nat.succ.inj (hx.mono.injOn (hnj n hn) (hnj k hk) he)),card_biUnion hd] at h
  simpa [B,Nat.succ_mul,A] using h

end OracleCount.GridCone
