module
public import GridCounts.StableTollForceProb
public import GridCounts.StableVisitSignedTurns
public import GridCounts.StableTriple
import Mathlib.Tactic

/-! # All earlier endpoints up to the chosen one

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Discard bad triples and sites where a zero-price successor is avoidable.
A prefix to an earlier knot can be extended to the chosen endpoint
using just the savings from that portion of the reference.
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
    {rule : ℝ → Finset ℝ → ℝ}

/-- If the reference gains little up to the chosen endpoint, the site
is forced on every near-best prefix ending at any intervening knot. -/
def tollRuleTest (S : Set ℝ) (l v γ : ℝ) (rule : ℝ → Finset ℝ → ℝ)
    (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∉ I, ∀ k : ℕ, i+2 ≤ k → k ≤ j →
    rule (x (i+1)) ((Finset.Icc (i+2) j).image x) = x k →
    tollGain S l x (fee W id v) k - tollGain S l x (fee W id v) i ≤ γ →
    ∀ b : ℕ, i+2 ≤ b → b ≤ k → ¬ visitAvoid S l (x b) (x (i+1)) v γ W

theorem Route.toll_rule {N P : Finset ℝ} {δ : ℝ}
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hR : R ≤ a) (hδ : 6*s*R ≤ δ)
    (h : tollForceTest S l r s R v (2*γ) rule W N)
    (hc : visitTurnCover S l r 0 s a δ W P) (hg : 0 ≤ δ) :
    ∃ I : Finset ℕ, I.card ≤ 2*(badTriple W s a x j).card + N.card + P.card + 1 ∧
      tollRuleTest S l v γ rule W x j I := by
  let A := badTriple W s a x j
  let D := (range (j-1)).filter fun i => x (i+1) ∈ N
  let E := (range (j-1)).filter fun i => x (i+2) ∈ P
  have hd : D.card ≤ N.card := by
    refine card_le_card_of_injOn (fun i => x (i+1)) (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi k hk hik
    have h₁ := mem_range.mp (mem_filter.mp hi).1
    have h₂ := mem_range.mp (mem_filter.mp hk).1
    exact Nat.succ.inj (hx.mono.injOn (show i+1 ≤ j by omega) (show k+1 ≤ j by omega) hik)
  have he : E.card ≤ P.card := by
    refine card_le_card_of_injOn (fun i => x (i+2)) (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi k hk hik
    have h₁ := mem_range.mp (mem_filter.mp hi).1
    have h₂ := mem_range.mp (mem_filter.mp hk).1
    exact Nat.add_right_cancel (hx.mono.injOn (show i+2 ≤ j by omega) (show k+2 ≤ j by omega) hik)
  refine ⟨insert (j-2) (((A ∪ A.image Nat.pred) ∪ D) ∪ E),?_,?_⟩
  · refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le ..).trans (Nat.add_le_add ?_ he)
    refine (card_union_le ..).trans (Nat.add_le_add ?_ hd)
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  intro i hi k hik hk hr hgain b hb hbk hav
  simp only [mem_insert,mem_union,not_or] at hi
  have hj : i+3 ≤ j := by omega
  have ha (p) (hp : p ∉ A) (hl : p+2 ≤ j) :
      x (p+1)-x p ≤ s ∧ a ≤ |W (x (p+1)) - splitChord W (x (p+1)) (x p) (x (p+2))| :=
    by_contra fun hn => hp (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)
  obtain ⟨hw,h₁⟩ := ha i hi.2.1.1.1 (by omega)
  obtain ⟨hw',h₂⟩ := ha (i+1) (fun h' => hi.2.1.1.2 (mem_image.mpr ⟨i+1,h',rfl⟩)) hj
  have hm : ¬ visitAvoid S l r (x (i+2)) 0 (6*s*R) W := by
    rintro ⟨y,m,hy,hn,hcost⟩
    have hu : x (i+2) ∉ P := fun h' => hi.2.2 (mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩)
    exact hc hx (fun _ _ hy => (hx.turnNear_of_best hs ox hg).le hs hy)
      (i+1) hj hw' h₂ hu ⟨y,m,hy,hn,hcost.trans (by gcongr)⟩
  have hu : x (i+1) ∉ N := fun h' => hi.2.1.2 (mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩)
  have hm' := hx.toll_gain_mono hs (show i ≤ b by omega) (hbk.trans hk) (fee W id v)
  have hh := hx.toll_gain_mono hs (show i ≤ k by omega) hk (fee W id v)
  apply h hx ox i k hik hk hw hw' (hR.trans h₁) hm hr (by linarith only [hgain,hh]) hu
  exact hx.toll_avoid_later (hx.mono (show i+1 ≤ j by omega) (hbk.trans hk) (by omega)) hbk hk hav
    (by linarith only [hm',hgain])

end OracleCount.GridCone
