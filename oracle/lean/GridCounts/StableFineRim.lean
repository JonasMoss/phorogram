module
public import GridCounts.StableRimRate
public import GridCounts.StableGroupRun
public import GridCounts.StableMissing
import Mathlib.Tactic

/-! # A time match at a large height difference

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count preceding starts as well as the contacts. A nearby optimal knot either agrees with the rival time or the time belongs to one of the two strips in its containing bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r b ρ H : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i P : ℕ}

def highMatch (W : ℝ → ℝ) (b ρ H : ℝ) (x : ℕ → ℝ) (j : ℕ) (p : ℝ) : Prop :=
  UsesSite x j p ∨ ∃ v < j, x v < p ∧ p < x (v+1) ∧
    (p-x v < b ∨ x (v+1)-p < ρ) ∧ H < |W p - splitChord W p (x v) (x (v+1))|

theorem highMatch_of_near (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (hi : i+2 ≤ m) (hb : b ≤ ρ)
    (hn : ∃ n ≤ j, x n ∈ Set.Ioo (y (i+1)-b) (y (i+1)+ρ))
    (hr : i ∉ rimKnots W ρ H x j y m) :
    highMatch W b ρ H x j (y (i+1)) := by
  apply or_iff_not_imp_left.mpr
  intro hm
  obtain ⟨v,hv,hl,hu⟩ := hx.missing_bracket hy (i:=i)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),hi,hm⟩)
  obtain ⟨n,hj,hn,hn'⟩ := hn
  have he : y (i+1)-x v < b ∨ x (v+1)-y (i+1) < ρ := by
    rcases le_or_gt n v with h|h
    · have ht := hx.mono.monotoneOn hj hv.le h
      left; linarith only [ht,hn]
    have ht := hx.mono.monotoneOn hv hj h
    right; linarith only [ht,hn']
  refine ⟨v,hv,hl,hu,he,lt_of_not_ge (fun h => hr ?_)⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hi,v,hv,hl,hu,
    he.imp (fun h => h.le.trans hb) (fun h => h.le),h⟩

def highControl (W : ℝ → ℝ) (D F b ρ H A s : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ k : ℕ, i+1 ≤ k ∧ k < i+1+P ∧ D < y (k+1)-y k ∧
    ∃ a c : ℕ, i ≤ a ∧ a < c ∧ c ≤ k ∧
      b ≤ y (a+1)-y a ∧ y c-y (a+1) ≤ b ∧ F ≤ y (c+1)-y c ∧
      y (a+1)-y a + 3*F/4 ≤ y (c+1)-y c ∧
      ∀ u v e f, returnPair W A s x j y m u v e f → e ≤ a → c+1 ≤ f → f-e ≤ M →
        highMatch W b ρ H x j (y (a+1))

def highFailures (W : ℝ → ℝ) (D F b ρ H A s : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+1+P ≤ m ∧ ¬highControl W D F b ρ H A s P M x j y m i

theorem highFailures_count {D F A s : ℝ} {M : ℕ} (hx : Route S 0 r x j)
    (hy : Route S 0 r y m) (hb : b ≤ ρ) :
    (highFailures W D F b ρ H A s P M x j y m).card ≤
      (groupFailures W D F b b ρ A s P M x j y m).card +
        (P+1)*(rimKnots W ρ H x j y m).card := by
  let V := rimKnots W ρ H x j y m
  let U := fun l : ℕ => V.image fun a => a-l
  refine le_trans (card_le_card (show highFailures W D F b ρ H A s P M x j y m ⊆
    groupFailures W D F b b ρ A s P M x j y m ∪ (range (P+1)).biUnion U from ?_))
    ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  · intro i hi
    obtain ⟨hi,hi',hn⟩ := mem_filter.mp hi
    by_contra h
    rw [mem_union,not_or] at h
    have hg : groupControl W D F b b ρ A s P M x j y m i := by
      by_contra h'
      exact h.1 (mem_filter.mpr ⟨hi,hi',h'⟩)
    obtain ⟨k,hik,hk,hw,a,c,ha,hac,hc,hv,ht,hF,hgap,hm⟩ := hg
    apply hn
    refine ⟨k,hik,hk,hw,a,c,ha,hac,hc,hv,ht,hF,hgap,?_⟩
    intro u v e f hp he hf hM
    exact highMatch_of_near hx hy (by omega) hb (hm u v e f hp he hf hM)
      (fun hv => h.2 (mem_biUnion.mpr ⟨a-i,mem_range.mpr (by omega),
        mem_image.mpr ⟨a,hv,by omega⟩⟩))
  · exact card_biUnion_le.trans ((sum_le_sum (fun l (_ : l ∈ range (P+1)) =>
      show (U l).card ≤ V.card from card_image_le)).trans (by simp [V]))

end OracleCount.GridCone
