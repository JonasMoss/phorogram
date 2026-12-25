module

public import TameBins.LinksBins

/-!
# The line: the same counts as in `TailCounts`

`OracleCount.leastCount` uses disjoint bins [l,r) with gaps, without a choice at the knots, and the
integrated squared error. If no two observations are equal, the occupied counts arbitrarily close
to the least loss are the same as here.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss)
open OracleCount (Bins LineFit lineLoss binValue occupied lineCounts leastCount SquareDensity)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {m : ℕ}

/-- The counts here and the counts for a family `P` of finite sets of bins agree, if the losses
differ by a constant. -/
theorem lengths_eq_bins (hf : Integrable f) (hD : D.OrdConnected) (hD' : D.Nonempty)
    (hX : Function.Injective X) (hr : ∀ i, X i ∈ D → ∃ b ∈ D, X i < b) {P : Bins → Prop}
    {l : Bins → ℝ} (c : ℝ) (hP : ∀ B, P B → LineFit X B ∧ ∀ e ∈ B, e.1 ∈ D ∧ e.2 ∈ D)
    (hl : ∀ B, P B → l B = c + ∑ e ∈ B, binValue f X e.1 e.2)
    (hs : ∀ s, IsHist D X s → (∀ p ∈ s, p.2 = below X p.1) → ∃ B, P B ∧
      ∑ e ∈ B, binValue f X e.1 e.2 = loss f n s ∧ occupied X B = (contents s).length) :
    m ∈ List.length '' best f D X ↔ ∀ ε : ℝ, 0 < ε →
      ∃ B, (P B ∧ ∀ C, P C → l B ≤ l C + ε) ∧ occupied X B = m := by
  rw [mem_lengths]
  refine near_transfer (A := IsHist D X) (a := loss f n) (k := fun s => (contents s).length) c
    (fun s h ε hε => ?_) (fun B h ε hε => ?_) m
  · obtain ⟨t, h1, h2, h3, h4⟩ := h.move hf (reaches_left hD hX hr) hε
    obtain ⟨B, h5, h6, h7⟩ := hs t h1 h2
    exact ⟨B, h5, by rw [h7, h3], by rw [hl B h5, h6]; linarith⟩
  · obtain ⟨h1, h2⟩ := hP B h
    obtain ⟨s, h3, h4, h5⟩ := exists_hist_of_bins hD' h1 h2 f
    exact ⟨s, h3, h5, by rw [hl B h, h4]; linarith⟩

/-- **The counts on the line** are those of `TailCounts`, for samples without ties. -/
theorem lengths_line (hf : SquareDensity f) (hX : Function.Injective X) :
    List.length '' best f univ X = lineCounts f X := by
  ext m
  exact lengths_eq_bins (P := LineFit X) (l := lineLoss f X) hf.integrable ordConnected_univ
    univ_nonempty hX (fun i _ => ⟨X i + 1, mem_univ _, by linarith⟩) (∫ x, f x ^ 2)
    (fun B h => ⟨h, by simp⟩) (fun B h => h.loss_eq hf.integrable hf.sq)
    (fun s h h' => by
      obtain ⟨B, h1, -, h2, h3, -⟩ := h.exists_bins h' f
      exact ⟨B, h1, h2, h3⟩)

/-- **The least count on the line** is that of `TailCounts`, for samples without ties. -/
theorem least_line (hf : SquareDensity f) (hX : Function.Injective X) :
    least f univ X = leastCount f X := by
  rw [least, lengths_line hf hX, leastCount]

theorem greatest_line (hf : SquareDensity f) (hX : Function.Injective X) :
    greatest f univ X = sSup (lineCounts f X) := by
  rw [greatest, lengths_line hf hX]

/-- Both hold for almost every sample. -/
theorem ae_line (hf : SquareDensity f) (n : ℕ) : ∀ᵐ X ∂samples f n,
    least f univ X = leastCount f X ∧ greatest f univ X = sSup (lineCounts f X) := by
  filter_upwards [ae_injective f n] with X hX
  exact ⟨least_line hf hX, greatest_line hf hX⟩

end TameBins
