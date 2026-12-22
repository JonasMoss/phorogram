module

public import LineSteps.Merge
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Fin

/-! # Step densities on the whole line have an oracle fit with at most 2k+1 occupied bins

On an interval whose end points are fixed knots the bound is 2k-1. On the line the two end points
of the support are jumps like the others, which allows two more bins. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {n k : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ} {t : Fin (k + 1) → ℝ}

/-- f has k adjacent pieces with break points t_0 < … < t_k: it is constant on each open interval
(t_{j-1}, t_j) and zero outside [t_0, t_k]. Values at the break points are immaterial. -/
structure StepShape (f : ℝ → ℝ) (t : Fin (k + 1) → ℝ) : Prop where
  mono : StrictMono t
  const : ∀ j : Fin k, ∃ c, ∀ x ∈ Ioo (t j.castSucc) (t j.succ), f x = c
  left : ∀ x < t 0, f x = 0
  right : ∀ x > t (Fin.last k), f x = 0

/-- The set of break points. -/
def breaks (t : Fin (k + 1) → ℝ) : Finset ℝ := Finset.univ.image t

theorem mem_breaks (i : Fin (k + 1)) : t i ∈ breaks t :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem breaks_card_le (t : Fin (k + 1) → ℝ) : (breaks t).card ≤ k + 1 :=
  Finset.card_image_le.trans (by simp)

theorem StepShape.constOff (h : StepShape f t) : ConstOff f (breaks t) := by
  classical
  intro l r hlr hj
  have hj' (i) (h1 : l < t i) : r ≤ t i := not_lt.mp fun h2 => hj _ (mem_breaks i) ⟨h1, h2⟩
  by_cases h0 : l < t 0
  · exact ⟨0, fun x hx => h.left x (hx.2.trans_le (hj' 0 h0))⟩
  · let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i => t i ≤ l
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h0⟩⟩
    have hi := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hmax (i) (h1 : t i ≤ l) : i ≤ S.max' hS :=
      S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    generalize S.max' hS = i at hi hmax
    cases i using Fin.lastCases with
    | last => exact ⟨0, fun x hx => h.right x (hi.trans_lt hx.1)⟩
    | cast j =>
      obtain ⟨c, hc⟩ := h.const j
      have h1 : l < t j.succ := not_le.mp fun h1 =>
        absurd (hmax _ h1) (not_le.mpr Fin.castSucc_lt_succ)
      exact ⟨c, fun x hx => hc x ⟨hi.trans_lt hx.1, hx.2.trans_le (hj' _ h1)⟩⟩

/-- Every fit can be replaced by one with at most 2k+1 occupied bins and no larger loss, for every
sample in the closed support. -/
theorem StepShape.thin_fit (h : StepShape f t) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (hX : ∀ i, X i ∈ Icc (t 0) (t (Fin.last k)))
    (hB : LineFit X B) :
    ∃ C, LineFit X C ∧ lineLoss f X C ≤ lineLoss f X B ∧ occupied X C ≤ 2 * k + 1 := by
  obtain ⟨B', h1, h2, h3⟩ := hB.drop_empty hf hf2
  obtain ⟨C, a1, a2, a3, a4⟩ := h1.thin h.constOff hf hf2 h2
  refine ⟨C, a1, h3 ▸ a3, ?_⟩
  have := a1.card_le a2 a4 (mem_breaks 0) (mem_breaks (Fin.last k)) hX
  have := breaks_card_le t
  rw [a2.eq_card]
  omega

/-- If fits with at most K occupied bins come within every tolerance, then a count of at most K is
attainable arbitrarily close to the infimum. -/
theorem exists_count_le {K : ℕ}
    (h : ∀ τ : ℝ, 0 < τ → ∃ B, LineNear f X τ B ∧ occupied X B ≤ K) :
    ∃ m ∈ lineCounts f X, m ≤ K := by
  by_contra! hbad
  have hw : ∀ m ∈ Finset.range (K + 1), ∃ τ : ℝ, 0 < τ ∧ ∀ B, LineNear f X τ B → occupied X B ≠ m := by
    intro m hm
    by_contra! h'
    exact (hbad m h').not_ge (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  choose! s hs hs' using hw
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image (Finset.range (K + 1)) s ⟨0, by simp⟩
  obtain ⟨B, hB, hn⟩ := h (s m₀) (hs m₀ hm₀)
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  exact hs' _ hm B ⟨hB.1, fun D hD => (hB.2 D hD).trans (add_le_add le_rfl (hmin _ hm))⟩ rfl

/-- **Step densities on the line.** Let f be a square-integrable density with k adjacent constant
pieces and zero outside. For every sample in the closed support, some count m ≤ 2k+1 is attained by
fits arbitrarily close to the infimum of the loss over all finite families of disjoint bins on the
line. So `lineCounts f X` is not empty and its smallest element `leastCount f X`, itself attained
arbitrarily close to the infimum, is at most 2k+1. No condition on ties, or on observations at jumps. -/
theorem step_line_count (hf : SquareDensity f) (h : StepShape f t)
    (hX : ∀ i, X i ∈ Icc (t 0) (t (Fin.last k))) :
    (∃ m ∈ lineCounts f X, m ≤ 2 * k + 1) ∧ leastCount f X ∈ lineCounts f X ∧
      leastCount f X ≤ 2 * k + 1 := by
  have h1 : ∃ m ∈ lineCounts f X, m ≤ 2 * k + 1 := exists_count_le fun τ hτ => by
    obtain ⟨B, hB⟩ := exists_lineNear f X hτ
    obtain ⟨C, hC, hl, hn⟩ := h.thin_fit hf.integrable hf.sq hX hB.1
    exact ⟨C, ⟨hC, fun D hD => hl.trans (hB.2 D hD)⟩, hn⟩
  obtain ⟨m, hm, hle⟩ := h1
  exact ⟨⟨m, hm, hle⟩, leastCount_mem f X, (Nat.sInf_le hm).trans hle⟩

end OracleCount
