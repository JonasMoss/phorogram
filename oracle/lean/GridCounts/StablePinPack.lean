module
public import GridCounts.StableReversePack
public import GridCounts.StableInsert
public import GridCounts.StableCrossHits
import Mathlib.Tactic

/-! # Packing the extra knots of a route with prescribed endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Prescribe both ends of each long reference bin. Outside bins
with both endpoints retained, only short bins incident to a missing
knot can contain extra knots. Compare oracle/notes/micro-bridge.md §2.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def pinsWide (D : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ i < j, D < x (i+1) - x i → UsesSite y m (x i) ∧ UsesSite y m (x (i+1))

variable {S : Set ℝ} {l r D s : ℝ} {x y : ℕ → ℝ} {j m C : ℕ}

theorem pinsWide.mono (hp : pinsWide D x j y m) {D' : ℝ} (hd : D ≤ D') :
    pinsWide D' x j y m := fun i hi hw => hp i hi (hd.trans_lt hw)

theorem Route.pin_pack (hx : Route S l r x j) (hy : Route S l r y m)
    (hp : pinsWide D x j y m) (hs : 0 < s) (hc : D ≤ C*s) (W : ℝ → ℝ) (d : ℝ) :
    (missedKnots y m x j).card ≤ (insertedKnots x j y m).card +
      (deleteExceptions W s d y m).card + 2*C*(missedKnots x j y m).card := by
  let N := (missedKnots x j y m).image fun i => x (i+1)
  have hn (v : ℕ) (hv : v ≤ j) (h : ¬ UsesSite y m (x v)) : x v ∈ N := by
    have h₀ : v ≠ 0 := fun e => h ⟨0,Nat.zero_le _,by rw [e,hx.left,hy.left]⟩
    have h₁ : v ≠ j := fun e => h ⟨m,le_rfl,by rw [e,hx.right,hy.right]⟩
    have he : v-1+1 = v := by omega
    exact mem_image.mpr ⟨v-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
      by rw [he]; exact h⟩,congrArg x he⟩
  let I := fun v => (range m).filter fun i => s ≤ y (i+1)-y i ∧
    x v ≤ y (i+1) ∧ y (i+1) < x v + C*s
  have hi (v : ℕ) (_ : v ∈ hitBins N x j) : (I v).card ≤ C := by
    refine hy.reverse_pack hs (x v) _ ?_
    intro i hi
    exact ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hsub : missedKnots y m x j ⊆ (insertedKnots x j y m ∪
      deleteExceptions W s d y m) ∪ (hitBins N x j).biUnion I := by
    intro i hi
    obtain ⟨v,hv,ha,hb⟩ := hx.missing_bracket hy hi
    obtain ⟨hij,him,_⟩ := mem_filter.mp hi
    by_cases he : UsesSite y m (x v) ∧ UsesSite y m (x (v+1))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,v,hv,he.1,he.2,ha,hb⟩))
    by_cases hw : y (i+1)-y i ≤ s
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega),Or.inl hw⟩))
    have hv' : v ∈ hitBins N x j := by
      refine mem_filter.mpr ⟨mem_range.mpr hv,?_⟩
      rcases not_and_or.mp he with h|h
      · exact ⟨_,hn v hv.le h,le_rfl,(hx.inc v hv).le⟩
      exact ⟨_,hn _ hv h,(hx.inc v hv).le,le_rfl⟩
    have hD := (le_of_not_gt fun h => he (hp v hv h)).trans hc
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv',mem_filter.mpr
      ⟨hij,(not_le.mp hw).le,ha.le,by linarith only [hb,hD]⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le _ _) (card_biUnion_le.trans ((sum_le_sum hi).trans ?_))))
  rw [sum_const,smul_eq_mul]
  have hN : N.card ≤ (missedKnots x j y m).card := card_image_le
  exact (Nat.mul_le_mul_right _ ((hx.hitBins_le N).trans (Nat.mul_le_mul_left 2 hN))).trans_eq
    (by ring)

end OracleCount.GridCone
