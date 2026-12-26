module
public import Penalised.FastCurveAudit
import Mathlib.Tactic

/-! Deterministic part of Sections 4–5 of the fixed-offset argument. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CurveAudit

variable {I : Type*} [Fintype I]

/-- All coordinate choices can be combined in a feasible block. Approximation
of the empirical score costs twice the uniform block error. The optimiser's
slack is charged only once, even for unattained coordinate suprema. -/
theorem block_deficit {X : I → Type*} (score : ∀ i, X i → ℝ)
    (emp : ((i : I) → X i) → ℝ) (chosen : (i : I) → X i)
    (best : I → ℝ) {err slack : ℝ}
    (hbest : ∀ i, IsLUB (Set.range (score i)) (best i))
    (happrox : ∀ z, |emp z - ∑ i, score i (z i)| ≤ err)
    (hnear : ∀ z, emp z ≤ emp chosen + slack) :
    ∑ i, (best i - score i (chosen i)) ≤ slack + 2 * err := by
  rw [Finset.sum_sub_distrib]
  by_contra! h
  let gap := (∑ i, best i) - (∑ i, score i (chosen i)) - (slack + 2 * err)
  have hg : 0 < gap := sub_pos.mpr h
  let δ := gap / ((Fintype.card I : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have exists_score (i : I) : ∃ z, best i - δ ≤ score i z := by
    by_contra! hn
    have hu : best i ≤ best i - δ := (hbest i).2 (by
      rintro _ ⟨z,rfl⟩
      exact (hn z).le)
    linarith only [hd,hu]
  choose z hz using exists_score
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have he : ((Fintype.card I : ℝ) + 1) * δ = gap :=
    mul_div_cancel₀ _ (by positivity)
  unfold gap at he
  linarith only [hs,he,hd,(abs_le.mp (happrox z)).1,
    (abs_le.mp (happrox chosen)).2,hnear z]

/-- Count a test on a finite block, in real units. -/
def testCount (P : I → Prop) : ℝ := by
  classical
  exact ∑ i, if P i then (1 : ℝ) else 0

private theorem test_bound {P Q : I → Prop} {d : I → ℝ} {η budget : ℝ}
    (hη : 0 < η) (hn : ∀ i, 0 ≤ d i) (hs : ∑ i, d i ≤ budget)
    (ht : ∀ i, P i → d i ≤ η → Q i) :
    testCount P ≤ testCount Q + budget / η := by
  classical
  have hi (i : I) : (if P i then (1 : ℝ) else 0) ≤
      (if Q i then (1 : ℝ) else 0) + d i / η := by
    have h := div_nonneg (hn i) hη.le
    split_ifs with hp hq hq
    · linarith
    · have hd : η < d i := lt_of_not_ge fun h => hq (ht i hp h)
      simpa using (one_le_div hη).mpr hd.le
    · linarith
    · linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,← Finset.sum_div] at h
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hs hη.le))

/-- The selected mark count is trapped by two tests on the candidate.
Here V is the full gain supremum before price x, T its trimmed version,
and low means that a trimmed point has height cost at most η. The empty
test retains this witness even for minima near a core endpoint. -/
theorem mark_sandwich (marked low : I → Prop) (V T score : I → ℝ)
    {η budget x : ℝ} (hη : 0 < η)
    (htrim : ∀ i, T i ≤ V i)
    (hm : ∀ i, marked i → score i ≤ T i - x)
    (he : ∀ i, ¬ marked i → score i ≤ 0)
    (hw : ∀ i, ¬ marked i → -η ≤ score i → low i)
    (hs : ∑ i, (max 0 (V i - x) - score i) ≤ budget) :
    (Fintype.card I : ℝ) - testCount (fun i => V i ≤ x + η ∧ low i) - budget / η
      ≤ testCount marked ∧
    testCount marked ≤ testCount (fun i => x - η ≤ T i) + budget / η := by
  classical
  have hn (i : I) : 0 ≤ max 0 (V i - x) - score i := by
    apply sub_nonneg.mpr
    by_cases h : marked i
    · exact le_max_of_le_right ((hm i h).trans (sub_le_sub (htrim i) le_rfl))
    · exact le_max_of_le_left (he i h)
  have hc : testCount marked + testCount (fun i => ¬ marked i) = Fintype.card I := by
    unfold testCount
    rw [← Finset.sum_add_distrib]
    trans ∑ _i : I, (1 : ℝ)
    · refine Finset.sum_congr rfl ?_
      intro i _
      by_cases h : marked i <;> simp [h]
    simp
  constructor
  · have hb : testCount (fun i => ¬ marked i) ≤
        testCount (fun i => V i ≤ x + η ∧ low i) + budget / η := by
      apply test_bound hη hn hs
      intro i h hd
      constructor
      · linarith only [hd,he i h,le_max_right (0 : ℝ) (V i - x)]
      · apply hw i h
        linarith only [hd,le_max_left (0 : ℝ) (V i - x)]
    linarith only [hc,hb]
  · apply test_bound hη hn hs
    intro i h hd
    linarith only [hd,hm i h,le_max_left (0 : ℝ) (V i - x)]

end OracleCount.Penalised.Extreme.Fast.CurveAudit
