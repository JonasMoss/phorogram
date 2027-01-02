module
public import GridCounts.StableVisitFaultRule
public import GridCounts.StableSignedBudget
public import GridCounts.StableBridgePin
public import GridCounts.StableCellSlope
import Mathlib.Tactic

/-! # Few unsuitable bins on every signed optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same width budget controls the number of marked bins and ensures
that all optimal paths lie within the tolerance for the slope estimate.
-/

open Real MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_fault_rare {R Q ε q : ℝ} (hR : 1 ≤ R) (hQ : 0 < Q)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∃ H > (0:ℝ), ∃ N : ℕ, 0 < N ∧ ∃ a > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
        0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, BridgeOpt k u β p x j →
            ((ruleMarks (visitFault hu (Q/t^2) (4*(Q/t^2)^2) (H*√u) N)
              (linePath p) x j).card:ℝ) ≤ ε*t ∧
            ∀ n ≤ j, ∀ l ≤ j, |linePath p (x n)-linePath p (x l)| ≤ C*|x n-x l| := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨C,hC,δ,hδ,hs⟩ := stable_cell_slope hR hq'
  obtain ⟨K,hK,hb⟩ := stable_signed_budget hR hq'
  obtain ⟨a,ha,ha'⟩ := ((hb δ hδ).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨H,hH,N,hN,hrule⟩ := visitFault_rule (show 0 < markCut K ε from exp_pos _)
    hQ (show 0 < 4*Q^2 by positivity)
  refine ⟨C,hC,H,hH,N,hN,a,ha'.1,?_⟩
  filter_upwards [hs,ha,sideRule_rare hK hε hq'] with u hs ha hr' hu k hk hl hr t
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hs k hk hl hr
  obtain ⟨F,hF,hf⟩ := ha k hk hl hr
  obtain ⟨G,hG,hg⟩ := hr' _ (hrule ht hu (jump_units hu rfl).1) k hk
  refine ⟨(E ∪ F) ∪ G,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) hG).trans ?_)
    linarith only [hE,hF]
  intro p hp β hβ x j hx
  have hbest := bestPath_bridgeField.mp hx.2.2
  have hroute := hbest.route hx.1 hx.2.1
  obtain ⟨hbudget,hnear⟩ := hf p (fun h => hp (.inl (.inr h))) hβ hroute hbest
  refine ⟨?_,he p (fun h => hp (.inl (.inl h))) hnear⟩
  rw [show 4*(Q/t^2)^2 = 4*Q^2/t^4 by ring]
  exact (hg p (fun h => hp (.inr h)) (hβ.trans ha'.2.le) hroute hbest hbudget).le

end OracleCount.GridCone
