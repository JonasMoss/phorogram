module
public import GridCounts.VisitFit
public import GridCounts.ConeSampleSelect
import Mathlib.Tactic

/-! # Measurable maximum of local knot counts

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Include every
minimizer for every eligible target, price and pair of fitted endpoints.
The set of possible counts depends only on cumulative masses on the grid.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n j : ℕ} {T G a A B D β₀ : ℝ} {x : ℕ → ℝ} {z : Fin n → ℝ}

def visitCounts (n : ℕ) (T G a A B D β₀ : ℝ) (z : Fin n → ℝ) : Set ℕ :=
  insert 0 {k | ∃ x j, VisitFit z T G a A B D β₀ x j ∧ (x '' Iic j ∩ Icc A B).ncard = k}

/-- Maximum number of knots in [A,B], zero if no fit qualifies. -/
def visitMax (n : ℕ) (T G a A B D β₀ : ℝ) (z : Fin n → ℝ) : ℝ :=
  ↑(sSup (visitCounts n T G a A B D β₀ z))

theorem visitMax_nonneg (z : Fin n → ℝ) :
    0 ≤ visitMax n T G a A B D β₀ z := Nat.cast_nonneg _

private theorem visitCounts_bdd (hg : 0 < G) :
    BddAbove (visitCounts n T G a A B D β₀ z) := by
  refine ⟨(latticeSites a (1/G) ∩ Icc A B).ncard,?_⟩
  rintro k (rfl|⟨x,j,⟨q,β,hq,hβ,hx⟩,rfl⟩)
  · exact Nat.zero_le _
  · refine ncard_le_ncard (inter_subset_inter ?_ Subset.rfl)
      (sampleSites_finite a _ _ (by positivity))
    rintro _ ⟨l,hl,rfl⟩
    exact hx.mem _ hl

theorem VisitFit.le_visitMax (h : VisitFit z T G a A B D β₀ x j) (hg : 0 < G) :
    ((x '' Iic j ∩ Icc A B).ncard : ℝ) ≤ visitMax n T G a A B D β₀ z :=
  Nat.cast_le.mpr (le_csSup (visitCounts_bdd hg) (Or.inr ⟨x,j,h,rfl⟩))

theorem visitMax_le (hg : 0 < G) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ x j, VisitFit z T G a A B D β₀ x j → ((x '' Iic j ∩ Icc A B).ncard : ℝ) ≤ R) :
    visitMax n T G a A B D β₀ z ≤ R := by
  have he := Nat.sSup_mem (s := visitCounts n T G a A B D β₀ z) ⟨0,Or.inl rfl⟩
    (visitCounts_bdd hg)
  unfold visitMax
  rcases he with h₀|⟨x,j,hx,he⟩
  · rw [h₀,Nat.cast_zero]
    exact hr
  · rw [← he]
    exact h x j hx

private theorem visitCounts_subset {v : Fin n → ℝ}
    (he : EqOn (observedMass n (draw n z)) (observedMass n (draw n v))
      (latticeSites a (1/G))) :
    visitCounts n T G a A B D β₀ z ⊆ visitCounts n T G a A B D β₀ v := by
  rintro k (h|⟨x,j,⟨q,β,hq,hβ,hx⟩,rfl⟩)
  · exact Or.inl h
  refine Or.inr ⟨x,j,⟨q,β,hq,hβ,hx.recost ?_⟩,rfl⟩
  intro l hl u hu _
  rw [histogramFee,histogramFee,he hu,he hl]

theorem visitMax_meas (hg : 0 < G) : Measurable (visitMax n T G a A B D β₀) := by
  intro E _
  apply measurable_grid_event (a := a) hg
  intro z v he hz
  change visitMax n T G a A B D β₀ v ∈ E
  unfold visitMax
  rw [Subset.antisymm (visitCounts_subset he.symm) (visitCounts_subset he)]
  exact hz

end OracleCount.GridCone
