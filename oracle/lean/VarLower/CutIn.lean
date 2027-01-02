module

public import VarLower.Slope
public import TameBins.RestSeg
public import TameBins.RestInside
import Mathlib.Tactic

/-!
# A best histogram with a cut

Let `τ` be a cut near `x` (`Gap.Cuts`). A best histogram need not have the knot `τ`, since the knots
around it may come with the right counts. But it can be changed between its knots at a distance of at
most `L` from `x` into a best histogram with the knot `τ` (`with_cut`). The number of bins changes by
at most the number of bins of best histograms within `L` of `x`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Rest
open TameBins.Gap (Cuts IsBest Common)
open FreeCuts (Knot below bins)
open FreeCuts.Notch (bins_middle)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {lo hi κ L x τ y : ℝ} {s : List Knot}

/-- **A best histogram with the cut**, and with the same knots away from `x`. -/
theorem with_cut (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (hX : Function.Injective X)
    (h : Slant f κ lo hi) (hκ : 0 < κ) (hL : 0 < L) (ht : Tight f (κ * (L / 32) ^ 2) X)
    (hI : Icc lo hi ⊆ D) (h1 : lo < x - L) (h2 : x + L < hi)
    (hy : ∀ s, IsBest f D X s → (inside (Icc (x - L) (x + L)) s : ℝ) ≤ y)
    (hcut : Cuts f D X lo hi (x - L / 4) (x + L / 4) τ) (hs : IsBest f D X s) :
    ∃ s', IsBest f D X s' ∧ (τ, below X τ) ∈ s' ∧ (∀ z ∈ s, z.1 ∉ Icc (x - L) (x + L) → z ∈ s') ∧
      (bins s' : ℝ) ≤ bins s + y ∧ (bins s : ℝ) ≤ bins s' + y := by
  have hr : 0 < L / 32 := by positivity
  obtain ⟨p, hp, p1⟩ := knot_short hf hX h hκ hr ht hI (x := x - L) h1.le (by linarith) hs
  obtain ⟨q, hq, q1⟩ := knot_short hf hX h hκ hr ht hI (x := x + 3 * L / 4) (by linarith)
    (by linarith) hs
  have hpq : p.1 < q.1 := by linarith [p1.2, q1.1]
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hs.1.chain hp hq hpq
  obtain ⟨m', k1, k2⟩ := Gap.best_with_cut hf hD hn hX hI hcut hs (by linarith [p1.1])
    (by linarith [p1.2]) (by linarith [q1.1]) (by linarith [q1.2])
  have sub : Icc p.1 q.1 ⊆ Icc (x - L) (x + L) :=
    Icc_subset_Icc p1.1 (by linarith [q1.2])
  have i1 := inside_part hs.1.chain
  have i2 := inside_part k2.1.chain
  have j1 := inside_mono sub (u ++ p :: (m ++ q :: v))
  have j2 := inside_mono sub (u ++ p :: (m' ++ q :: v))
  rw [i1] at j1
  rw [i2] at j2
  have b1 : ((bins (p :: (m ++ [q])) : ℕ) : ℝ) ≤ y := (Nat.cast_le.2 j1).trans (hy _ hs)
  have b2 : ((bins (p :: (m' ++ [q])) : ℕ) : ℝ) ≤ y := (Nat.cast_le.2 j2).trans (hy _ k2)
  have c1 : (0 : ℝ) ≤ bins (p :: (m ++ [q])) := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ bins (p :: (m' ++ [q])) := Nat.cast_nonneg _
  refine ⟨_, k2, by simp [k1], fun z hz hz' => ?_, ?_, ?_⟩
  · have hm := (Gap.places hs.1.chain).2.2.1
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    rcases hz with hz | rfl | hz | rfl | hz
    · tauto
    · tauto
    · exact absurd (sub ⟨(hm z hz).1.le, (hm z hz).2.le⟩) hz'
    · tauto
    · tauto
  · rw [bins_middle, bins_middle]; push_cast; linarith
  · rw [bins_middle, bins_middle]; push_cast; linarith

end VarLower
