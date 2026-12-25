module

public import TameBins.CountInterface
public import TameBins.GapAgree

/-!
# No long bins: the statement

Lemma 3 of `oracle/notes/tame-variance-soft.md`, for exactly `n` observations and any density.
A *stretch* is an interval `[α,β]` on which `f` is at most `φ` and is monotone with a slope of at
least `s`. In the note `H³ = n s² (β-α)³ / φ` is `cube`. Off one event with a probability of at most
`C (1 + log⁺ (1/(φ(β-α)))) exp (-c H³)` every histogram whose loss is within `room` of the least one
has a knot inside of the stretch. So no bin contains the stretch, also no infinitely long one, and
the stretch does not lie outside of all knots. The event does not depend on the interval `D` of the
histogram problem, and it is a measurable set. `room` is a fixed number that depends on the stretch
only. The lower bound `φ/4 ≤ f` of the note is not needed.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Long
open FreeCuts (Knot loss)
open Rigid (IsSeg)

variable {n : ℕ}

/-- On `[α,β]` the function `f` is at most `φ` and is monotone with a slope of at least `s`. Nothing
is assumed outside of `[α,β]`. -/
structure Stretch (f : ℝ → ℝ) (α β φ s : ℝ) : Prop where
  lt : α < β
  slope_pos : 0 < s
  top : ∀ x ∈ Icc α β, f x ≤ φ
  slope : (∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x ≤ y → s * (y - x) ≤ f y - f x) ∨
    ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x ≤ y → s * (y - x) ≤ f x - f y

/-- `H³`, where `H` is the length of the stretch in the local unit `(φ/(n s²))^(1/3)`. -/
def cube (n : ℕ) (α β φ s : ℝ) : ℝ := n * s ^ 2 * (β - α) ^ 3 / φ

/-- The gain of the cuts in the stretch. -/
def room (α β s : ℝ) : ℝ := s ^ 2 * (β - α) ^ 3 / 256

/-- One of the knots lies inside of the stretch. -/
def Hits (α β : ℝ) (s : List Knot) : Prop := ∃ z ∈ s, z.1 ∈ Ioo α β

/-- For the sample `X` all histograms within less than `γ` of the least loss have a knot in `(α,β)`,
for all four kinds of histograms in use, and on all intervals `D` at once. -/
structure Short (f : ℝ → ℝ) (X : Fin n → ℝ) (α β γ : ℝ) : Prop where
  /-- Histograms on `D`. With `ε → 0` these are all best histograms in the sense of `best`. -/
  hist : ∀ D : Set ℝ, D.OrdConnected → Icc α β ⊆ D → ∀ ε s, ε < γ → Near f D X ε s → Hits α β s
  /-- Histograms on `D` whose end bins may be infinitely long. -/
  core : ∀ D : Set ℝ, D.OrdConnected → Icc α β ⊆ D → ∀ ε s, ε < γ → Gap.IsCore D X s →
    (∀ s', Gap.IsCore D X s' → loss f n s ≤ loss f n s' + ε) → Hits α β s
  /-- Parts of histograms between two knots. -/
  seg : ∀ p q : Knot, p.1 ≤ α → β ≤ q.1 → ∀ D : Set ℝ, Icc α β ⊆ D → ∀ ε s, ε < γ →
    IsSeg (Gap.knots D X) p q s →
    (∀ s', IsSeg (Gap.knots D X) p q s' → loss f n s ≤ loss f n s' + ε) → Hits α β s
  /-- Finite sets of half-open bins. -/
  fit : ∀ D : Set ℝ, D.OrdConnected → ∀ τ B, τ < γ → NearD D f X τ B →
    ∀ e ∈ B, ¬(e.1 ≤ α ∧ β ≤ e.2)

/-- **No long bins.** The constants are absolute, and `n` is any number of observations. -/
def NoLongBin : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (α β φ s : ℝ), Density f →
  Stretch f α β φ s → ∀ n : ℕ, ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
    samples f n Bad ≤ ENNReal.ofReal
      (C * (1 + Real.posLog (1 / (φ * (β - α)))) * Real.exp (-(c * cube n α β φ s))) ∧
    ∀ X ∉ Bad, Short f X α β (room α β s)

/-! ## How to use it -/

variable {f : ℝ → ℝ} {X : Fin n → ℝ} {D : Set ℝ} {α β γ φ s : ℝ}

/-- A stretch lies in every domain of the density. -/
theorem Stretch.subset (h : Stretch f α β φ s) (hf : Density f) (hD : IsDomain f D) :
    Icc α β ⊆ D := by
  have h1 : Ioo α β ⊆ D := by
    intro x hx
    by_contra h0
    have h2 := hD.support x h0
    have hx' := Ioo_subset_Icc_self hx
    rcases h.slope with h3 | h3
    · have := h3 α (left_mem_Icc.2 h.lt.le) x hx' hx.1.le
      nlinarith [hf.nonneg α, mul_pos h.slope_pos (sub_pos.2 hx.1)]
    · have := h3 x hx' β (right_mem_Icc.2 h.lt.le) hx.2.le
      nlinarith [hf.nonneg β, mul_pos h.slope_pos (sub_pos.2 hx.2)]
  rw [← closure_Ioo h.lt.ne]
  exact hD.closed.closure_subset_iff.2 h1

/-- All best histograms with end bins that may be infinite. -/
theorem Short.best (h : Short f X α β γ) (hγ : 0 < γ) (hD : D.OrdConnected) (hE : Icc α β ⊆ D)
    {s : List Knot} (hs : Gap.IsBest f D X s) : Hits α β s :=
  h.core D hD hE 0 s hγ hs.1 fun s' h' => by simpa using hs.2 s' h'

/-- All best parts of histograms between two knots. -/
theorem Short.best_seg (h : Short f X α β γ) (hγ : 0 < γ) (hE : Icc α β ⊆ D) {p q : Knot}
    (hp : p.1 ≤ α) (hq : β ≤ q.1) {s : List Knot}
    (hs : Rigid.IsBest f n (Gap.knots D X) p q s) : Hits α β s :=
  h.seg p q hp hq D hE 0 s hγ hs.1 fun s' h' => by simpa using hs.2 s' h'

/-- If a knot lies in `(α,β)`, no bin between neighbouring knots contains `[α,β]`. -/
theorem Hits.not_mem {u v : List Knot} {p q : Knot} (h : Hits α β (u ++ p :: q :: v))
    (hc : Steps (u ++ p :: q :: v)) : ¬(p.1 ≤ α ∧ β ≤ q.1) := by
  rintro ⟨h1, h2⟩
  obtain ⟨z, hz, h3, h4⟩ := h
  have h5 := List.pairwise_append.1 (FreeCuts.Notch.chain_iff.1 hc)
  simp only [List.mem_append, List.mem_cons, List.pairwise_cons] at hz h5
  rcases hz with hz | rfl | rfl | hz
  · linarith [(h5.2.2 z hz p (.inl rfl)).1]
  · linarith
  · linarith
  · linarith [(h5.2.1.2.1 z hz).1]

end TameBins.Long
