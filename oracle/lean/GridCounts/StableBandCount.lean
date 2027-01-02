module
public import GridCounts.StableBandLine
public import GridCounts.StableBandWide
public import GridCounts.StableRim
public import GridCounts.StableSlideWideRun
public import GridCounts.StableLong
import Mathlib.Tactic

/-! # Counting low central knots on ordered runs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the middle of a run whose two halves each contain a long edge. A short enclosing rival bin lies inside the run. One close rival knot in this run can pay for at most the length of the run in starts.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r h A X H D s b d ρ : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m P : ℕ}

private theorem band_span (hx : Route S 0 r x j) {i : ℕ}
    (hi : i+1+P ≤ j) (hs : i ∉ shortRuns D P x j) :
    D < x (i+1+P)-x (i+1) := by
  by_contra! h
  refine hs (mem_filter.mpr ⟨mem_range.mpr (by omega),hi,?_⟩)
  intro v hv hv'
  exact (sub_le_sub (hx.mono.monotoneOn (show v+1 ≤ j by omega) hi hv')
    (hx.mono.monotoneOn (show i+1 ≤ j by omega) (show v ≤ j by omega) hv)).trans h

theorem Route.band_count (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (ho : BestPath S (fee W id 0) x j) (hh : 0 < h) (hP : 0 < P)
    (hs : s ≤ b) (hs' : s ≤ ρ) (hH : A+2*X^2 ≤ H) (d : ℝ) :
    (orderedKnots W h (2*P) x j y m).card ≤
      (heightOff W A x j y m).card + (deleteExceptions W b d x j).card +
      (rimKnots W ρ A y m x j).card + (bandWide W A s D x j y m).card +
      2*(shortRuns D P x j).card + (wideStarts X (2*P) x j).card +
      2*P*(bandEdges W H x j y m).card := by
  let T := shortRuns D P x j
  let C := heightOff W A x j y m ∪ deleteExceptions W b d x j ∪ rimKnots W ρ A y m x j ∪
    bandWide W A s D x j y m ∪ T
  let B := bandEdges W H x j y m
  let V := (range (2*P)).biUnion fun v => B.image fun k => k-(v+1)
  have hc : C.card ≤ (heightOff W A x j y m).card + (deleteExceptions W b d x j).card +
      (rimKnots W ρ A y m x j).card + (bandWide W A s D x j y m).card + T.card := by
    unfold C
    repeat' first | apply le_rfl | refine (card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl)
  have hv : V.card ≤ 2*P*B.card := card_biUnion_le.trans ((sum_le_sum fun v (_ : v ∈ range (2*P)) =>
    show (B.image fun k => k-(v+1)).card ≤ B.card from card_image_le).trans (by simp))
  have hcover : orderedKnots W h (2*P) x j y m ⊆
      C.image (fun k => k-P) ∪ T ∪ wideStarts X (2*P) x j ∪ V := by
    intro i hi
    obtain ⟨_,hi,σ,hσ,hr⟩ := mem_filter.mp hi
    by_contra he
    simp only [mem_union,not_or] at he
    have hn : i+P ∉ C := fun h => he.1.1.1 (mem_image.mpr ⟨i+P,h,by omega⟩)
    unfold C at hn
    simp only [mem_union,not_or] at hn
    have h₁ := band_span hx (by omega : i+1+P ≤ j) he.1.1.2
    have h₂ := band_span hx (by omega : i+P+1+P ≤ j) hn.2
    have h₃ : x (i+1+2*P)-x (i+1) ≤ X := by
      by_contra! h
      exact he.1.2 (mem_filter.mpr ⟨mem_range.mpr (by omega),i+1,i+1+2*P,by omega,
        by omega,by omega,hi,by omega,h⟩)
    obtain ⟨a,ha,hl,hr',_⟩ := (hr P (by omega)).1
    have hm : i+P ∈ range (j-1) := mem_range.mpr (by omega)
    have hA : |W (x (i+P+1))-splitChord W (x (i+P+1)) (y a) (y (a+1))| ≤ A := by
      by_contra! h
      exact hn.1.1.1.1 (mem_filter.mpr ⟨hm,a,ha,hl,hr',h⟩)
    have hw : s ≤ x (i+P+1)-x (i+P) := hs.trans (le_of_not_ge fun h =>
      hn.1.1.1.2 (mem_filter.mpr ⟨hm,Or.inl h⟩))
    have hnear : ¬ (x (i+P+1)-y a ≤ ρ ∨ y (a+1)-x (i+P+1) ≤ ρ) := fun h =>
      hn.1.1.2 (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,a,ha,hl,hr',h,hA⟩)
    rw [not_or,not_le,not_le] at hnear
    have hshort : y (a+1)-y a < D := by
      by_contra! h
      exact hn.1.2 (mem_filter.mpr ⟨hm,hw,a,ha,hs'.trans hnear.1.le,hs'.trans hnear.2.le,h,hA⟩)
    rw [show i+1+P = i+P+1 by omega] at h₁
    rw [show i+P+1+P = i+1+2*P by omega] at h₂
    obtain ⟨k,hk,hk',hkB⟩ := hx.band_transfer hy ho hh hσ hi h₃ (by
      intro k hk hk'
      have := hr (k-(i+1)) (by omega)
      rwa [show i+(k-(i+1))+1 = k by omega,show i+(k-(i+1))+2 = k+1 by omega] at this)
      ha (by linarith only [h₁,hr',hshort]) (by linarith only [h₂,hl,hshort])
      hl hr' (by omega) hA hH
    exact he.2 (mem_biUnion.mpr ⟨k-(i+1),mem_range.mpr (by omega),
      mem_image.mpr ⟨k,hkB,by omega⟩⟩)
  have h := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) le_rfl)) hv))
  unfold T at h hc
  unfold B at h
  omega

end OracleCount.GridCone
