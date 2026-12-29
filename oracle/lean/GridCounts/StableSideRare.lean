module
public import GridCounts.StableSideMark
import Mathlib.Tactic

/-! # Simultaneous control of chord contacts on optimal subsequences

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The reference sites may depend on the sample. The signed price
may also vary over the unit interval in absolute value.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

variable {K B ε : ℝ}

def sideMarks (W : ℝ → ℝ) (u s h : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j-1)).filter fun i => sideContact u s h W (x (i+1)) (x (i+2))

def ruleMarks (Q : BinTest) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j-1)).filter fun i => Q W (x (i+1)) (x (i+2))

theorem sideRule_rare (hK : 0 < K) (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ Q : BinTest, SideRule (markCut K ε) Q →
      ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, |β| ≤ 1 → Route S 0 (u*k) x j →
        ∀ ⦃T : Set ℝ⦄, BestPath T (fee (linePath p) id (linePrice u β)) x j → markBudget t x j ≤ K*t →
        ((ruleMarks Q (linePath p) x j).card:ℝ) < ε*t := by
  let a := markCut K ε
  have hn : Tendsto (fun t : ℝ => K*(t^4*exp (-t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul K
  filter_upwards [self_mem_nhdsWithin,stable_large_scale.eventually (hn.eventually
    (ge_mem_nhds hq))] with u hu hq' Q hQ k hk
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  let I := Finset.Icc 1 ⌊K*t⌋₊
  let F := sideEvent Q u t a K ε k
  refine ⟨⋃ i ∈ I, F i,?_,?_⟩
  · refine (measureReal_biUnion_finset_le I F).trans ?_
    have h (i : ℕ) (hi : i ∈ I) : lineLaw.real (F i) ≤ t^3*exp (-t) := by
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
      exact side_event hu ht hut hQ hε hK rfl hl (Nat.le_floor_iff (by positivity) |>.mp hr) k
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul,show I.card = ⌊K*t⌋₊ by simp [I,Nat.card_Icc]]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans ?_
    convert hq' using 1
    unfold t
    ring
  · intro p hp β x j hβ hx T hb hbudget
    by_contra! hn
    have hj : 1 ≤ j := by
      by_contra! he
      have hz : u*k = 0 := hx.right.symm.trans (by rw [show j = 0 by omega,hx.left])
      exact (show 0 < u*k by positivity).ne' hz
    have hjI : j ∈ I := Finset.mem_Icc.mpr ⟨hj,(Nat.le_floor_iff (by positivity)).mpr
      ((markBudget_ge ht hx.inc).trans hbudget)⟩
    let P := ruleMarks Q (linePath p) x j
    exact hp (mem_biUnion hjI ⟨x,hx,P,filter_subset _ _,hbudget,hn,fun i hi =>
      ⟨markBound_turn hb ht hu hut hβ (fun _ hm => (Finset.notMem_empty _ hm).elim)
        i (mem_range.mpr hi),fun hm => (mem_filter.mp hm).2⟩⟩)

theorem side_rare (hB : 0 < B) (hK : 0 < K) (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    let a := markCut K ε
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, |β| ≤ 1 → Route S 0 (u*k) x j →
        ∀ ⦃T : Set ℝ⦄, BestPath T (fee (linePath p) id (linePrice u β)) x j → markBudget t x j ≤ K*t →
        ((sideMarks (linePath p) u (B/t^2) (a/(8*√B)/t^4) x j).card:ℝ) < ε*t := by
  intro a
  filter_upwards [sideRule_rare hK hε hq,self_mem_nhdsWithin] with u h hu
  change 0 < u at hu
  have ht : 0 < (1/u)^((1:ℝ)/5) := by positivity
  exact h _ (sideContact_rule ht hu (jump_units hu rfl).1 (show 0 < a from exp_pos _) hB)

end OracleCount.GridCone
