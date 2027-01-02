module
public import GridCounts.StableTollWindow
public import GridCounts.StableTollReturn
import Mathlib.Tactic

/-! # A count bound for long gaps in any prescribed set

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The reference indices between a pin and the next pin are disjoint
as the pin varies. No spacing hypothesis is required.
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

variable {A : Finset ℝ} {K : ℕ}

/-- Reference bin starts in a half-open gap. -/
def tollInterval (x : ℕ → ℝ) (j : ℕ) (a b : ℝ) :=
  (range j).filter fun i => a ≤ x i ∧ x i < b

theorem Route.toll_interval (hx : Route S l r x j) (hi : i ≤ j) (hm : m ≤ j) :
    tollInterval x j (x i) (x m) = Finset.Ico i m := by
  ext p
  simp only [tollInterval,mem_filter,mem_range,mem_Ico]
  constructor
  · rintro ⟨hp,ha,hb⟩
    exact ⟨(hx.mono.le_iff_le hi hp.le).mp ha,(hx.mono.lt_iff_lt hp.le hm).mp hb⟩
  rintro ⟨hl,hr⟩
  exact ⟨hr.trans_le hm,hx.mono.monotoneOn hi (hr.le.trans hm) hl,
    hx.mono (hr.le.trans hm) hm hr⟩

def tollLong (A : Finset ℝ) (r : ℝ) (x : ℕ → ℝ) (j K : ℕ) :=
  A.filter fun z => K < (tollInterval x j z (pinNext A r z)).card

theorem toll_long_pack (A : Finset ℝ) (r : ℝ) (x : ℕ → ℝ) (j K : ℕ) :
    (tollLong A r x j K).card * K ≤ j := by
  let U := tollLong A r x j K
  let D := fun z => tollInterval x j z (pinNext A r z)
  have hd {z z' : ℝ} (hz' : z' ∈ U) (hlt : z < z') : Disjoint (D z) (D z') := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    exact (mem_filter.mp hi).2.2.not_ge
      ((pinNext_le (.inr ⟨(mem_filter.mp hz').1,hlt⟩)).trans (mem_filter.mp hi').2.1)
  have he : ∀ z ∈ U, ∀ z' ∈ U, z ≠ z' → Disjoint (D z) (D z') := by
    intro z hz z' hz' hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hd hz' h
    exact (hd hz h).symm
  have hsub : U.biUnion D ⊆ range j := by
    intro i hi
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hz).1
  have hh := card_le_card hsub
  rw [card_biUnion (fun z hz z' hz' hn => he z hz z' hz' hn),card_range] at hh
  calc
    _ = ∑ _z ∈ U, K := by simp [U]
    _ ≤ ∑ z ∈ U, (D z).card := sum_le_sum fun z hz => (mem_filter.mp hz).2.le
    _ ≤ j := hh

end OracleCount.GridCone
