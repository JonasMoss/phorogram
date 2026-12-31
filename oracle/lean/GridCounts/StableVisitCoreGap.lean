module
public import GridCounts.StableVisitCoreWindow
import Mathlib.Tactic

/-! # Signed counts on common interiors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each path loses a nonnegative number of starts bounded by the same
allowance. Subtracting loses this allowance only once.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

theorem visitCoreBlocks_comm (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    (I : Finset ℕ) : visitCoreBlocks b N r x j y m I = visitCoreBlocks b N r y m x j I := by
  ext
  simp only [visitCoreBlocks,mem_filter,and_comm]

def visitCoreGap (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    (J : Finset ℕ) :=
  ∑ i ∈ J, (((visitCore b N r x j y m i).card:ℝ) - (visitCore b N r y m x j i).card)

theorem stable_visit_core {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ ρ > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β γ : ℝ, |β| ≤ a → |γ| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u β p x j → BridgeOpt k u γ p y m →
            ∀ b > (0:ℝ), ∀ N r : ℕ, ∀ I : Finset ℕ, (I.card:ℝ) ≤ ρ*t →
              let J := visitCoreBlocks b N r x j y m I
              |(∑ i ∈ I, (visitLoad b N r x j i - visitLoad b N r y m i)) -
                visitCoreGap b N r x j y m J| ≤ ε*t := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨ρ,hρ,a,ha,δ,hδ,hc⟩ := stable_visit_core_loss hR hε hq'
  obtain ⟨_,_,hs⟩ := stable_signed hR hq'
  obtain ⟨v,hv,hv'⟩ := ((hs δ hδ).and self_mem_nhdsWithin).exists
  change 0 < v at hv'
  refine ⟨ρ,hρ,min a v,lt_min ha hv',?_⟩
  filter_upwards [hc,hv] with u hc hs k hk hl hr β γ hβ hγ t
  obtain ⟨F,hF,hf⟩ := hc k hk hl hr β (le_min_iff.mp hβ).1
  obtain ⟨G,hG,hg⟩ := hc k hk hl hr γ (le_min_iff.mp hγ).1
  obtain ⟨H,hH,hh⟩ := hs k hk hl hr
  refine ⟨F ∪ (G ∪ H),(measureReal_union_le _ _).trans ((add_le_add hF
    ((measureReal_union_le _ _).trans (add_le_add hG hH))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hxo hyo b hb N r I hi J
  have ox := bestPath_bridgeField.mp hxo.2.2
  have oy := bestPath_bridgeField.mp hyo.2.2
  have hx := ox.route hxo.1 hxo.2.1
  have hy := oy.route hyo.1 hyo.2.1
  have hw := hh p (fun h => hp (.inr (.inr h)))
  have nx := (hw (le_min_iff.mp hβ).2 hx ox).2.mono (min_le_left _ _)
  have ny := (hw (le_min_iff.mp hγ).2 hy oy).2.mono (min_le_left _ _)
  have h₁ := hg p (fun h => hp (.inr (.inl h))) hy oy nx b hb N r I hi
  have h₂ := hf p (fun h => hp (.inl h)) hx ox ny b hb N r I hi
  have hj : J ⊆ I := filter_subset _ _
  rw [← visitCoreBlocks_comm] at h₂
  change ((visitCoreLost b N r x j y m I J).card:ℝ) ≤ ε*t at h₁
  change ((visitCoreLost b N r y m x j I J).card:ℝ) ≤ ε*t at h₂
  rw [visitCoreGap,sum_sub_distrib,sum_sub_distrib,sub_sub_sub_comm,
    visitCore_loss _ _ _ _ _ _ _ hj,visitCore_loss _ _ _ _ _ _ _ hj]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans h₁,
    (sub_le_self _ (by positivity)).trans h₂⟩

end OracleCount.GridCone
