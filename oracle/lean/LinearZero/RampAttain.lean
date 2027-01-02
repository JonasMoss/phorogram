module

public import LinearZero.RampGapDecision
public import TameBins.Defs
import TameBins.LinksUnit

/-!
# Attainment for a prescribed composition

The two descriptions of occupied bin counts agree even when there are
empty intervals. The compactness theorem for `TameBins.contents` therefore
applies directly to the upper set of losses for a ramp composition.
-/

open Set
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {P : List Knot}

theorem composition_eq_contents (P : List Knot) : composition P = TameBins.contents P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    cases P with
    | nil => rfl
    | cons q s =>
      simp only [composition, List.map_cons] at ih ⊢
      rw [increments, TameBins.contents, ih]

/-- Closedness holds for any ordered count list, feasible or otherwise. -/
theorem closed_composition_losses {f : ℝ → ℝ} (hf : IsDensity f) (hn : 0 < n)
    (inside : ∀ i, X i ∈ Icc (0:ℝ) 1) (c : List ℕ) :
    IsClosed {v : ℝ | ∃ Q, IsPartition X Q ∧ composition Q = c ∧ loss f n Q ≤ v} := by
  have h1 : below X 1 ≤ n ∧ n ≤ upto X 1 := by
    refine ⟨(below_le_upto X 1).trans (upto_le X 1), le_of_eq ?_⟩
    rw [upto, Finset.filter_true_of_mem fun i _ => (inside i).2]
    simp
  have eq : {v : ℝ | ∃ Q, IsPartition X Q ∧ composition Q = c ∧ loss f n Q ≤ v} =
      (fun v : ℝ => (0,v)) ⁻¹' TameBins.reachWith f X c 0 := by
    ext v
    constructor
    · rintro ⟨Q,hQ,hc,hl⟩
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hQ.first
      rw [composition_eq_contents] at hc
      exact ⟨le_rfl, t, ⟨hQ.chain,hQ.last,hQ.count⟩, hc, hl⟩
    · rintro ⟨_,t,ht,hc,hl⟩
      exact ⟨(0,0) :: t, ⟨ht.chain,rfl,ht.last,ht.count⟩,
        (composition_eq_contents _).trans hc, hl⟩
  rw [eq]
  exact (TameBins.closed_reachWith hf hn h1 c 0).preimage (by fun_prop)

/-- Each feasible composition has a minimizing placement. Neither distinct
observations nor any particular arrangement of empty bins are required. -/
theorem attain_composition (hn : 0 < n) (inside : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hp : IsPartition X P) :
    ∃ Q, IsPartition X Q ∧ composition Q = composition P ∧
      ∀ S, IsPartition X S → composition S = composition Q → loss ramp n Q ≤ loss ramp n S := by
  let V := {v : ℝ | ∃ Q, IsPartition X Q ∧ composition Q = composition P ∧ loss ramp n Q ≤ v}
  have hclosed : IsClosed V := closed_composition_losses ramp_density hn
    (fun i => Ioo_subset_Icc_self (inside i)) (composition P)
  have hne : V.Nonempty := ⟨_, P, hp, rfl, le_rfl⟩
  have hbd : BddBelow V := by
    refine ⟨-4, ?_⟩
    rintro v ⟨Q,hQ,_,hl⟩
    exact (GapMove.lower_bound hn hQ).trans hl
  obtain ⟨Q,hQ,hc,hl⟩ := hclosed.csInf_mem hne hbd
  refine ⟨Q,hQ,hc,fun S hS he => hl.trans ?_⟩
  exact csInf_le hbd ⟨S,hS,he.trans hc,le_rfl⟩

end LinearZero.GapIntegral
