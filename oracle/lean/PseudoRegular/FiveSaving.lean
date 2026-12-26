module

public import PseudoRegular.FiveReplace
public import PseudoRegular.FiveForced
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : Set ℝ} {B D : Bins} {S : Finset ℕ}

/-- Replacements on separate test blocks preserve all previously created
pairs. The total increase of cube cost is at most half a unit per block. -/
theorem five_replacements (hb : ThinNear false Z B)
    (h : ∀ i ∈ S, FivePattern true (28*i) Z) :
    ∃ D, ThinCover Z D ∧ D.card ≤ B.card ∧ thinCubes D ≤ thinCubes B + S.card/2 ∧
      (∀ i ∈ S, FivePair (28*i) D) ∧ ∀ j : ℕ, j ∉ S → KeepsOn (28*j) B D := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨B,hb.toThinCover,le_rfl,by simp,by simp,fun _ _ _ he _ _ => he⟩
  | @insert i S hi ih =>
    obtain ⟨D,hd,hcard,hcost,hpair,hkeep⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨K,hk,hcard',hcost',hpair',hkeep'⟩ :=
      (h i (Finset.mem_insert_self _ _)).replace hb hd (hkeep i hi)
    refine ⟨K,hk,hcard'.trans hcard,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.cast_add_one]
      linarith
    · intro j hj
      by_cases hji : j = i
      · subst j; exact hpair'
      exact (hpair j ((Finset.mem_insert.mp hj).resolve_left hji)).keep (hkeep' j hji)
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      exact (hkeep j hj.2).trans (hkeep' j hj.1)

theorem five_pairs_count (h : ∀ i ∈ S, FivePair (28*i) D) :
    S.card ≤ (pairedEnds D).card := by
  choose! b c d h1 h2 h3 h4 h5 h6 h7 using h
  refine pattern_triples S b c d h5 h6 h7 ?_
  have hc (i) (hi : i ∈ S) : c i ∈ Ioo ((28:ℝ)*i) (28*i+28) :=
    ⟨(h1 i hi).trans (h2 i hi),(h3 i hi).trans (h4 i hi)⟩
  intro i hi j hj he
  apply five_block_inj (hc i hi)
  rw [he]
  exact hc j hj

/-- The run price saves at least half a unit per saving block. This
argument applies to compact sets without a no-four assumption. -/
theorem five_saving_cost (hc : IsCompact Z)
    (h : ∀ i ∈ S, FivePattern true (28*i) Z) :
    thinCost true 1 Z + S.card / 2 ≤ thinCost false 1 Z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨B,hb,hε'⟩ := thinNear_exists hc false hε
  obtain ⟨D,hd,hcard,hcost,hpair,_⟩ := five_replacements hb h
  have hs := paired_saving (E := thinCubes) hcard (five_pairs_count hpair) hcost
  have h1 := thinRaw_le (r := true) (s := 1) zero_le_one hd
  simp only [thinCount, Bool.false_eq_true,ite_false,ite_true,one_mul] at hε' h1
  unfold thinCost
  linarith

end OracleCount.PseudoRegular
