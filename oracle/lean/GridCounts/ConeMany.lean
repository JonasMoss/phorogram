module
public import GridCounts.ConeLimit
import Mathlib.Tactic

/-! # Existence on the line for all admissible prices at once

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Common sites on the
two sides give endpoints for expanding finite optimizations. Each fixed
common site eventually lies in all of those optimizers.
-/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Y : ℝ → ℝ} {a u price : ℝ}

/-- Successful intervals on both sides of every bounded set. -/
def manySites (Y : ℝ → ℝ) (a u : ℝ) : Prop :=
  ∀ m : ℕ, ∃ d : ℝ, 1 ≤ d ∧ lineSite Y a u m d ∧ lineSite Y a u (-m-d) d

theorem manySites.exists_optimal (h : manySites Y a u) (hu : 0 < u)
    (hl : -(u/10^13) ≤ price) (hp : price ≤ 1/10^26) :
    ∃ K, optimalLine (latticeSites a u) (fee Y id price) K := by
  have fits (m : ℕ) : ∃ (x : ℕ → ℝ) (n : ℕ), x 0 ≤ -(m:ℝ) ∧ (m:ℝ) ≤ x n ∧
      BestPath (latticeSites a u) (fee Y id price) x n := by
    obtain ⟨d,_,⟨r,hr,hR,_⟩,l,hl,hL,_⟩ := h (m+1)
    have h1 : l ≤ -((m:ℝ)+1) := by push_cast at hL; linarith [hL.2]
    have h2 : (m:ℝ)+1 ≤ r := by simpa using hR.1
    obtain ⟨x,n,h0,hn,hx⟩ := lattice_best_path (fee Y id price) hu hl hr (by linarith)
    exact ⟨x,n,by linarith,by linarith,hx⟩
  choose X N hfit using fits
  have he {L d t : ℝ} (ht : forcesSite Y a u L d t) :
      ∀ᶠ m in atTop, t ∈ X m '' Iic (N m) := by
    obtain ⟨m,hm⟩ := exists_nat_gt (max (-L) (L+d))
    filter_upwards [eventually_ge_atTop m] with j hj
    have : (m:ℝ) ≤ j := by exact_mod_cast hj
    obtain ⟨h1,h2,hx⟩ := hfit j
    obtain ⟨k,_,hk,hkt⟩ := ht hl hp (Or.inl hx)
      (by linarith [(max_lt_iff.mp hm).1]) (by linarith [(max_lt_iff.mp hm).2])
    exact ⟨k,hk.le,hkt⟩
  refine optimalLine_of_finite hu (fun m => (hfit m).2.2) ?_ ?_
  · intro z
    obtain ⟨m,hm⟩ := exists_nat_gt (-z)
    obtain ⟨_,_,_,t,_,ht,hf⟩ := h m
    exact ⟨t,by linarith [ht.2],he hf⟩
  · intro z
    obtain ⟨m,hm⟩ := exists_nat_gt z
    obtain ⟨_,_,⟨t,_,ht,hf⟩,_⟩ := h m
    exact ⟨t,hm.le.trans ht.1,he hf⟩

end OracleCount.GridCone
