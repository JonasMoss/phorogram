module
public import GridCounts.ConeTrial
public import GridCounts.ConeGuard

/-! # Distant guards for a local trial

Lemma 1 of oracle/notes/ratio-one-general.md, rate paragraph. Start an
outward walk in each buffer. On the local shape event, reaching a bad site
from any allowed anchor entails a large increment on one of these walks.
-/

open Set MeasureTheory ProbabilityTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.Trial

variable {Ω : Type*} {T : Trial Ω} {R : ℝ}

/-- The two walks start at sites in the outer parts of the buffers.
Every site outside the window is covered, no closer than time R and
no further in elapsed time than its distance to the guard anchor. -/
structure Tracks (T : Trial Ω) (R : ℝ) where
  loc : Fin 2 → ℕ → ℝ
  time : Fin 2 → ℕ → ℝ
  last : Fin 2 → ℕ
  mono : ∀ i, Monotone (time i)
  zero : ∀ i, time i 0 = 0
  start : ∀ i, loc i 0 ∈ T.grid ∩ buffers
  cover : ∀ r ∈ T.grid, (|r+128| ≤ 1 ∨ |r-129| ≤ 1) → ∀ z ∈ T.grid, z ∉ T.window →
    ∃ i j, j ≤ last i ∧ loc i j = z ∧ R ≤ time i j ∧ time i j ≤ |z-r|

namespace Tracks
variable (w : Tracks T R)

def walk (i : Fin 2) (j : ℕ) (ω : Ω) : ℝ := T.path ω (w.loc i j)

def crossing (i : Fin 2) : Set Ω :=
  {ω | ∃ j ≤ w.last i, R ≤ w.time i j ∧ 31 + w.time i j ≤ |w.walk i j ω - w.walk i 0 ω|}

theorem subset : T.guardFail ⊆ ⋃ i, w.crossing i := by
  rintro ω ⟨⟨_,k,_,_,shape,_⟩,h⟩
  by_contra hn
  apply h
  intro r hr ha z hz hout
  obtain ⟨i,j,hj,he,hR,hd⟩ := w.cover r hr ha z hz hout
  have b₁ := shape.buffer _ (w.start i).1 (w.start i).2
  have b₂ := shape.buffer r hr (by
    rcases ha with hl|hr
    · left
      constructor <;> linarith [abs_le.mp hl]
    · right
      constructor <;> linarith [abs_le.mp hr])
  have small : |w.walk i j ω - w.walk i 0 ω| < 31 + w.time i j :=
    lt_of_not_ge fun hbig => hn (mem_iUnion.mpr ⟨i,j,hj,hR,hbig⟩)
  unfold walk at small
  rw [he] at small
  refine (abs_sub_le _ (T.path ω (w.loc i 0)) _).trans ?_
  linarith only [small, hd, b₁, b₂, abs_sub (T.path ω (w.loc i 0)) (T.path ω r)]

/-- The two outward walks may be dependent on each other and on the
central event. Only increments on the same walk must be independent. -/
theorem bound [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {t C : ℝ}
    (hm : ∀ i j, Measurable (step (w.walk i) j))
    (hi : ∀ i, iIndepFun (step (w.walk i)) μ) (ht : 0 < t) (hc : C*t ≤ 1/2)
    (hg : ∀ i j, j < w.last i → ∀ u : ℝ, |u| = t →
      GuardMGF μ (step (w.walk i) j) (w.time i (j+1)-w.time i j) u C) :
    μ.real T.guardFail ≤ 4 * exp (-t * (31 + R/2)) := by
  refine (measureReal_mono w.subset).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ =>
    GuardMGF.both_sides (hm i) (hi i) (w.mono i) (w.zero i) ht hc (hg i) 31 R)).trans ?_
  simp
  linarith

end Tracks
end OracleCount.GridCone.Trial
