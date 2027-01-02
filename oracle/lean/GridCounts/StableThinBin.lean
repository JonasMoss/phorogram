module
public import GridCounts.StableThinSegment
import Mathlib.Tactic

/-! # Locating new knots in retained bins

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. A fine knot inside a retained coarse edge has both adjacent
fine edges in that coarse edge's refinement interval.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped Classical

def inBin (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ t < j, UsesSite y m (x t) ∧ UsesSite y m (x (t+1)) ∧ x t < y (i+1) ∧ y (i+1) < x (t+1)

variable {S : Set ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {s d l r : ℝ} {j m i t a b : ℕ}

theorem inBin_refine (hy : Route S l r y m) (hi : i < m) (h : inBin x j y m i) :
    i ∈ (Finset.range j).biUnion (fun t => refineInterval (x t) (x (t+1)) y m) := by
  obtain ⟨t,ht,⟨c,hc,he⟩,h₂,hl,hr⟩ := h
  have hci : c ≤ i := by
    by_contra! h
    exact hl.not_ge ((hy.mono.monotoneOn (show i+1 ≤ m from hi) hc h).trans_eq he)
  exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr ht,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,⟨c,hc,he⟩,h₂,
      he.symm.trans_le (hy.mono.monotoneOn hc hi.le hci),(hy.inc i hi).trans hr⟩⟩

theorem thinKnots_interval (ht : t < j) (he : y b = x (t+1))
    (hi : i ∈ Finset.Ico a b) (hk : i ∈ thinKnots W s d x j y m) :
    a ≤ i ∧ i+2 ≤ b ∧ s ≤ y (i+1)-y i ∧ s ≤ y (i+2)-y (i+1) ∧
      |edgeTurn W (y i) (y (i+1)) (y (i+2))|+d ≤ (y (i+2)-y i)/2 := by
  obtain ⟨hai,hib⟩ := Finset.mem_Ico.mp hi
  obtain ⟨him,h⟩ := Finset.mem_filter.mp hk
  have hn := (Finset.mem_filter.mp him).2.2
  have hi₁ : i+1 ≠ b := fun eq => hn ⟨t+1,ht,by rw [eq,he]⟩
  exact ⟨hai,by omega,h⟩

/-- A sum of per-bin charges covers the corresponding count, even
if some coarse edge endpoints are missing from the fine route. -/
theorem thinKnots_sum {Q : ℕ → ℝ} {K : Finset ℕ}
    (hx : Route S l r x j) (hy : Route S l r y m) (hsub : K ⊆ thinKnots W s d x j y m)
    (hbin : ∀ i ∈ K, inBin x j y m i) (hQ : ∀ t < j, 0 ≤ Q t)
    (h : ∀ t < j, ∀ a b, a ≤ b → b ≤ m → y a = x t → y b = x (t+1) →
      ∀ I : Finset ℕ, (∀ i ∈ I, a ≤ i ∧ i+2 ≤ b ∧ s ≤ y (i+1)-y i ∧ s ≤ y (i+2)-y (i+1) ∧
        |edgeTurn W (y i) (y (i+1)) (y (i+2))|+d ≤ (y (i+2)-y i)/2) →
      ∑ _i ∈ I, s^2*d ≤ Q t) :
    s^2*d*(K.card:ℝ) ≤ ∑ t ∈ Finset.range j, Q t := by
  let F := fun t => refineInterval (x t) (x (t+1)) y m
  let U := (Finset.range j).biUnion F
  have hk : K ⊆ U := by
    intro i hi
    have him := (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub hi)).1).1
    exact inBin_refine hy (Finset.mem_range.mp him) (hbin i hi)
  have he : (∑ i ∈ U, if i ∈ K then s^2*d else 0) = s^2*d*(K.card:ℝ) := by
    have hK : U.filter (fun i => i ∈ K) = K :=
      Finset.Subset.antisymm (fun _ hi => (Finset.mem_filter.mp hi).2)
        (fun _ hi => Finset.mem_filter.mpr ⟨hk hi,hi⟩)
    rw [← Finset.sum_filter,hK,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [← he]
  unfold U F
  rw [Finset.sum_biUnion (hx.refine_disjoint y m)]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  rcases (F t).eq_empty_or_nonempty with hz|⟨i,hi⟩
  · unfold F at hz
    rw [hz,Finset.sum_empty]
    exact hQ t ht'
  obtain ⟨_,⟨a,ha,h₁⟩,⟨b,hb,h₂⟩,_⟩ := Finset.mem_filter.mp hi
  have hab : a ≤ b := by
    by_contra! hba
    have hn := hy.mono hb ha hba
    rw [h₁,h₂] at hn
    exact (hx.inc _ ht').not_ge hn.le
  have hu := hy.refineInterval_eq ha hb
  rw [h₁,h₂] at hu
  rw [hu,← Finset.sum_filter]
  apply h t ht' a b hab hb h₁ h₂
  intro k hk
  obtain ⟨hk',hk''⟩ := Finset.mem_filter.mp hk
  exact thinKnots_interval ht' h₂ hk' (hsub hk'')

end OracleCount.GridCone
