import Greedy.TruePath
import Greedy.ObservedSite

/-! # Count interpretation at the comparison sites -/

open MeasureTheory OracleCount OracleCount.GeneralPilot GreedyAffine GreedyLimits
  GreedyDisplacement GreedyRounding
noncomputable section
namespace GreedyEmpirical

variable {n : ℕ} {b : ℝ} {p : Params} {s : (Fin n → ℝ) → Site}

/-- The oscillation may be the maximum over nearby retained knots.
Taking the knot that attains it witnesses the final field. -/
def SiteCounts (b : ℝ) (p : Params) (s : (Fin n → ℝ) → Site) : Prop :=
  ∀ᵐ X ∂sampleLaw (line b) n,
    CountKnot (line b) 1 X ⟨(s X).x,(s X).z⟩ ∧
    CountKnot (line b) 1 X ⟨(s X).s,(s X).y⟩ ∧
    ∃ v, CountKnot (line b) 1 X v ∧ |v.t-(s X).x| ≤ radius p (s X) ∧
      |(s X).osc| ≤ |v.z-(s X).y|

structure Recorded (b : ℝ) (p : Params) (s : (Fin n → ℝ) → Site) : Prop where
  fixed : ∃ x, ∀ X, (s X).x = x
  measE : Measurable (fun X => (s X).e)
  measErr : Measurable (fun X => (s X).err)
  measOsc : Measurable (fun X => (s X).osc)
  counts : SiteCounts b p s

private theorem local_diff {X : Fin n → ℝ} {l r R x d : ℝ} {v w : Knot} (hn : 0 < n)
    (hv : CountKnot (line b) 1 X v) (hw : CountKnot (line b) 1 X w)
    (hc : Counts (line b) X l r R)
    (h : ∀ t, 0 ≤ t → t ≤ scale n → x-d ≤ t → t ≤ x+2*d →
      l ≤ t / scale n ∧ t / scale n ≤ r)
    (h1 : |v.t-x| ≤ d) (h2 : |w.t-x| ≤ d) : |v.z-w.z| ≤ R := by
  have hd := (abs_nonneg _).trans h1
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hv' := h _ hv.1 hv.2.1 (by linarith) (by linarith)
  have hw' := h _ hw.1 hw.2.1 (by linarith) (by linarith)
  rcases le_total v.t w.t with h'|h'
  · simpa using countKnot_diff one_pos hn hv hw hc hv'.1 h' hw'.2
  · rw [abs_sub_comm]
    simpa using countKnot_diff one_pos hn hw hv hc hw'.1 h' hv'.2

/-- The site may depend on the sample in any way. Only its place x is fixed. -/
theorem SiteCounts.windows (hs : SiteCounts b p s) {x : ℝ} (hx : ∀ X, (s X).x = x)
    (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) :
    LocalWindow (line b) p s 12 ∧ LargeWindows (line b) s (6*(2+2/p.η)) := by
  refine ⟨?_,?_⟩
  · obtain ⟨l,r,hw,h⟩ := line_window hb hb' hn x (2*p.r) (by have := p.hr; positivity)
    have he : Window (line b) n 12 p.r l r :=
      ⟨hw.left,hw.ordered,hw.right,hw.width.trans_eq (by ring)⟩
    refine ⟨l,r,he,?_⟩
    filter_upwards [hs] with X hc R _ hR hnear
    exact local_diff hn hc.2.1 hc.1 hR h (by simpa [Site.e,hx] using hnear)
      (by simp only [hx,sub_self,abs_zero]; have := p.hr; positivity)
  · intro u hu
    let D := 2+2/p.η
    have hd : 1 ≤ D := by unfold D; linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.hη.le]
    have hu' : 0 ≤ u := by linarith
    have hu'' := le_mul_of_one_le_left hu' hd
    obtain ⟨l,r,hw,h⟩ := line_window hb hb' hn x (D*u) (hu'.trans hu'')
    have he : Window (line b) n (6*D) u l r :=
      ⟨hw.left,hw.ordered,hw.right,hw.width.trans_eq (by ring)⟩
    refine ⟨l,r,he,?_⟩
    filter_upwards [hs] with X hc R _ hR hnear
    obtain ⟨v,hv,hr,ho⟩ := hc.2.2
    have h1 : |(s X).s-x| ≤ D*u := by simpa [Site.e,hx] using hnear.trans hu''
    have h2 : |v.t-x| ≤ D*u := by
      rw [← hx X]
      exact hr.trans (mul_le_mul_of_nonneg_left hnear (zero_le_one.trans hd))
    exact ⟨local_diff hn hc.2.1 hc.1 hR h h1 (by simpa [hx] using hu'.trans hu''),
      ho.trans (local_diff hn hv hc.2.1 hR h h2 h1)⟩

theorem Recorded.observed (hs : Recorded b p s) (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) :
    ObservedSite (line b) p s 12 (6*(2+2/p.η)) := by
  obtain ⟨x,hx⟩ := hs.fixed
  obtain ⟨h1,h2⟩ := hs.counts.windows hx hb hb' hn
  exact ⟨hs.measE,hs.measErr,hs.measOsc,h1,h2⟩

end GreedyEmpirical
