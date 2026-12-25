module

public import TameBins.ZoneInterface
public import TameBins.RestSeg

/-!
# The problem on a window in terms of knots

`winParts`: the counts of the problem on `[a,b)` are the least and the greatest number of occupied
bins of the best parts of histograms between the knots `a` and `b` with left counts. The set of all
limiting counts is the set of all numbers of bins (`Rest.part_count`), and it is finite.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Zone
open FreeCuts (Knot below)
open OracleCount (draw)
open OracleCount.CLT

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {a b : ℝ} {k : ℕ}

theorem exists_ext (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    ∃ F, Continuous F ∧ ∀ x ∈ Icc a b, f x = F x := by
  refine ⟨IccExtend hab.le (domRestrict (Icc a b) f), ?_, fun x hx => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp hc).Icc_extend'
  · rw [IccExtend_of_mem hab.le _ hx]; rfl

/-- The limiting counts are the numbers of bins of the best parts. -/
theorem mem_counts (hab : a < b) (hI : Icc a b ⊆ D) (hc : ContinuousOn f (Icc a b)) (hn : 0 < n)
    (hX : Function.Injective X) : k ∈ winCounts f n a b (draw n X) ↔
      ∃ s, Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) s ∧
        (contents s).length = k := by
  obtain ⟨F, hF, h⟩ := exists_ext hab hc
  simpa only [contents_length] using Rest.part_count hF h hI hn hX hab

theorem counts_nonempty (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hn : 0 < n)
    (w : OracleCount.Batch) : (winCounts f n a b w).Nonempty ∧ BddAbove (winCounts f n a b w) := by
  obtain ⟨F, hF, h⟩ := exists_ext hab hc
  rw [winCounts_congr (g := F) (.of_forall fun x hx => h x (Ioo_subset_Icc_self hx))]
  exact ⟨winCounts_nonempty hF hn hab w, winCounts_bdd hF hn hab w⟩

/-- **The problem on a window in terms of knots.** -/
theorem winParts : WinParts := by
  intro f D a b n X _ hab hI hc hn hX
  obtain ⟨h1, h2⟩ := counts_nonempty hab hc hn (draw n X)
  have e : (fun l => ((contents l).length : ℝ)) ''
      {l | Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) l} =
      (Nat.cast : ℕ → ℝ) '' winCounts f n a b (draw n X) := by
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, (mem_counts hab hI hc hn hX).2 ⟨l, hl, rfl⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (mem_counts hab hI hc hn hX).1 hk
      exact ⟨l, hl, rfl⟩
  rw [e]
  refine ⟨⟨⟨_, Nat.sInf_mem h1, rfl⟩, ?_⟩, ⟨_, Nat.sSup_mem h1 h2, rfl⟩, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.2 (Nat.sInf_le hk)
  · rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.2 (le_csSup h2 hk)

end TameBins.Zone
