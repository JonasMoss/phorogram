module
public import GridCounts.StableTurnDef
public import GridCounts.StableCrossCost
import Mathlib.Tactic

/-! # Knot disagreements between two common endpoints

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Only the path through the disputed knot needs a bound on its
number of edges between the common endpoints. The rival path can
use arbitrarily many edges in that interval.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Index i refers to the disputed interior knot x (i+1). -/
def localDisputed (W : ℝ → ℝ) (s R : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.range j).filter fun i => i+2 ≤ j ∧ ¬ UsesSite y m (x (i+1)) ∧ x (i+1)-x i ≤ s ∧
    R ≤ |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))| ∧
    ∃ a b c d : ℕ, a ≤ i ∧ i+2 ≤ b ∧ b ≤ j ∧ b-a ≤ M ∧ c ≤ d ∧ d ≤ m ∧
      x a = y c ∧ x b = y d

variable {W : ℝ → ℝ} {s R l r γ : ℝ} {M i j m : ℕ} {x y : ℕ → ℝ} {S : Set ℝ}

theorem mem_localDisputed : i ∈ localDisputed W s R M x j y m ↔
    i+2 ≤ j ∧ ¬ UsesSite y m (x (i+1)) ∧ x (i+1)-x i ≤ s ∧
    R ≤ |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))| ∧
    ∃ a b c d : ℕ, a ≤ i ∧ i+2 ≤ b ∧ b ≤ j ∧ b-a ≤ M ∧ c ≤ d ∧ d ≤ m ∧
      x a = y c ∧ x b = y d := by
  simp only [localDisputed,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨by have := h.1; omega,h⟩⟩

/-- The position z belongs to a segment of the through path of at
most M edges spanning x (i+1). -/
def localSpan (x : ℕ → ℝ) (j M i : ℕ) (z : ℝ) : Prop :=
  ∃ a b : ℕ, a ≤ i ∧ i+2 ≤ b ∧ b ≤ j ∧ b-a ≤ M ∧ x a ≤ z ∧ z < x b

theorem localSpan_card (hx : Route S l r x j) (M : ℕ) (I : Finset ℕ) (z : ℝ) :
    (I.filter fun i => localSpan x j M i z).card ≤ 2*M := by
  let T := I.filter fun i => localSpan x j M i z
  change T.card ≤ 2*M
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h]
  let i := T.min' h
  obtain ⟨a,b,ha,hb,hbj,hM,_,hz⟩ := (Finset.mem_filter.mp (T.min'_mem h)).2
  have hv : T ⊆ Finset.Ico i (i+2*M) := by
    intro k hk
    obtain ⟨c,d,hc,hd,hdj,hM',hz',_⟩ := (Finset.mem_filter.mp hk).2
    have hcb : c < b := by
      by_contra! hbc
      exact (hz'.trans_lt hz).not_ge (hx.mono.monotoneOn hbj (show c ≤ j by omega) hbc)
    exact Finset.mem_Ico.mpr ⟨T.min'_le k hk,by unfold i; omega⟩
  exact (Finset.card_le_card hv).trans (by rw [Nat.card_Ico]; omega)

/-- Double counting the charge from each edge t to every disputed
knot with a witnessing interval containing the edge. -/
theorem localSpan_bound (hx : Route S l r x j) (hγ : 0 < γ)
    {I : Finset ℕ} {E : ℕ → ℝ} (hE : ∀ t < m, 0 ≤ E t)
    (h : ∀ i ∈ I, ∃ c d : ℕ, d ≤ m ∧ (∀ t ∈ Finset.Ico c d, localSpan x j M i (y t)) ∧
      γ ≤ ∑ t ∈ Finset.Ico c d, E t) :
    (I.card:ℝ) ≤ 2*(M:ℝ)*(∑ t ∈ Finset.range m, E t)/γ := by
  let F (i t : ℕ) := if localSpan x j M i (y t) then E t else 0
  have h₁ (i) (hi : i ∈ I) : γ ≤ ∑ t ∈ Finset.range m, F i t := by
    obtain ⟨c,d,hd,hs,hg⟩ := h i hi
    have hsub : Finset.Ico c d ⊆ Finset.range m :=
      fun t ht => Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le hd)
    refine hg.trans ((Finset.sum_congr rfl (g := F i) (fun t ht => ?_)).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_))
    · simp [F,hs t ht]
    · intro t ht _
      split
      · exact hE t (Finset.mem_range.mp ht)
      · exact le_rfl
  have h₂ (t) (ht : t ∈ Finset.range m) : (∑ i ∈ I, F i t) ≤ 2*(M:ℝ)*E t := by
    simp only [F]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hE t (Finset.mem_range.mp ht))
    exact_mod_cast localSpan_card hx M I (y t)
  have h₃ := Finset.sum_le_sum h₁
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at h₃
  rw [le_div_iff₀ hγ,Finset.mul_sum]
  exact h₃.trans (Finset.sum_le_sum h₂)

end OracleCount.GridCone
