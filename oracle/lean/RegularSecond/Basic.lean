module

public import Mathlib

/-! # Regular grids on the line

One set of definitions serves $\mathbb R$, $[0,\infty)$ and $[0,1]$. A density on a smaller domain is
a density on ℝ that vanishes outside it, and only grids with an edge at 0 (and at 1) are allowed.
Bins are $(a+jh, a+(j+1)h]$. -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The index of the bin that contains x. -/
def bin (h a x : ℝ) : ℤ := ⌈(x - a) / h⌉ - 1

/-- The bin with index j. -/
def cell (h a : ℝ) (j : ℤ) : Set ℝ := Ioc (a + j * h) (a + (j + 1) * h)

theorem bin_eq_iff {h a x : ℝ} {j : ℤ} (hh : 0 < h) : bin h a x = j ↔ x ∈ cell h a j := by
  rw [bin, sub_eq_iff_eq_add, Int.ceil_eq_iff, cell, mem_Ioc, lt_div_iff₀ hh, div_le_iff₀ hh]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurable_bin (h a : ℝ) : Measurable (bin h a) :=
  (measurable_of_countable (fun k : ℤ => k - 1)).comp
    ((measurable_id.sub_const a).div_const h).ceil

/-- The number of observations in bin j. -/
def count {n : ℕ} (h a : ℝ) (X : Fin n → ℝ) (j : ℤ) : ℕ :=
  (Finset.univ.filter fun i => bin h a (X i) = j).card

/-- The histogram. -/
def hist {n : ℕ} (h a : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := count h a X (bin h a x) / (n * h)

/-- The mass of bin j. -/
def mass (f : ℝ → ℝ) (h a : ℝ) (j : ℤ) : ℝ := ∫ x in cell h a j, f x

/-- The bin averages of f. -/
def avg (f : ℝ → ℝ) (h a x : ℝ) : ℝ := mass f h a (bin h a x) / h

/-- Integrated squared error. -/
def loss {n : ℕ} (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) : ℝ := ∫ x, (hist h a X x - f x) ^ 2

/-- The law of n independent observations. -/
def sampleLaw (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume.withDensity fun x => ENNReal.ofReal (f x)

/-- Mean integrated squared error. -/
def risk (f : ℝ → ℝ) (n : ℕ) (h a : ℝ) : ℝ := ∫ X, loss f h a X ∂sampleLaw f n

end OracleCount.RegularSecond
