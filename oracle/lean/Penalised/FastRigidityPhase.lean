module
public import Penalised.FastRigidityTrim
import Mathlib.Tactic

/-! Knot displacement on short segments, with an integer witness for the phase modulo one. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityPhase
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid SurvivalMenu SurvivalWindow RigidityTheorem
open scoped Classical

variable {m k : ℕ} {G : Grid m} {M x y u v J : ℝ} {D : Bins}

theorem cut_piece (hd : legal G D) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hl : IsKnot D x) (hr : IsKnot D y) : piece G x y (insideBins D x y) := by
  refine ⟨⟨?_,fun e he => hd.1.knots _ (Finset.mem_filter.mp he).1,
    fun e he f hf => hd.1.sep _ (Finset.mem_filter.mp he).1 _ (Finset.mem_filter.mp hf).1,?_⟩,
    fun e he => hd.2 _ (Finset.mem_filter.mp he).1⟩
  · intro e he
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp he
    exact ⟨h₁,(hd.1.proper e h).2.1,h₂⟩
  intro t ht
  obtain ⟨e,he,h⟩ := hd.1.covers t ⟨hx.trans ht.1,ht.2.trans_le hy⟩
  exact ⟨e,Finset.mem_filter.mpr ⟨he,le_of_not_gt fun h' =>
    h.2.not_ge ((hl e he h').trans ht.1),hr e he (h.1.trans_lt ht.2)⟩,h⟩

theorem exists_cut (hd : legal G D) (hx : 0 ≤ x) (hy : y ≤ m*G.step) (hl : 2 < y-x) :
    ∃ u ∈ Ioo x y, IsKnot D u := by
  obtain ⟨e,he,h⟩ := hd.1.covers x ⟨hx,by linarith⟩
  refine ⟨e.2,⟨h.2,by linarith [h.1,(hd.2 _ he).2]⟩,?_⟩
  intro a ha h'
  rcases hd.1.sep a ha e he with rfl|hs|hs
  · exact le_rfl
  · exact hs.trans (hd.1.proper _ he).2.1.le
  exact (h'.not_ge hs).elim

theorem single (h : Rigid G D k M) {e} (he : e ∈ D) :
    k * (e.2-e.1-1)^2 ≤ 303000*M^4 := by
  have hc := h.control (x := e.1) (y := e.2) (B := {e}) (Finset.singleton_subset_iff.mpr he)
    (by simp) (by linarith [(h.valid.2 _ he).2,h.large])
  exact hc.bin (Finset.mem_singleton_self _)

theorem displacement (h : Rigid G D k M) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hl : IsKnot D x) (hr : IsKnot D y) (hxy : x < y) (hJ : 1 ≤ J)
    (hs : (y-x)*J ≤ k) : J*(y-x-(insideBins D x y).card)^2 ≤ 606000*M^4 := by
  have hw : y-x ≤ 2*k := by nlinarith [h.large]
  have hc := h.control (B := insideBins D x y) (Finset.filter_subset _ _)
    (fun e he => (Finset.mem_filter.mp he).2) hw
  have hb := cut_piece h.valid hx hy hl hr
  have hn : ((insideBins D x y).card:ℝ) * J ≤ 2*k := by
    linarith [mul_le_mul_of_nonneg_right (RigidityRound.counts hb hxy).1
      (by linarith : 0 ≤ J)]
  apply le_of_mul_le_mul_left _ (by linarith [h.large] : (0:ℝ) < k)
  linarith only [mul_le_mul_of_nonneg_left (hc.phase hb hxy (Finset.Subset.refl _))
    (by linarith : 0 ≤ J),mul_le_mul_of_nonneg_right hn (show 0 ≤ M^4 by positivity)]

theorem arc (h : Rigid G D k M) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hJ : 1 ≤ J) (hs : (y-x)*J ≤ k) (hu : u ∈ Icc x y) (hv : v ∈ Icc x y)
    (hl : IsKnot D u) (hr : IsKnot D v) :
    ∃ a : ℤ, J*(v-u-a)^2 ≤ 606000*M^4 := by
  have hj : 0 ≤ J := by linarith
  rcases lt_trichotomy u v with h'|h'|h'
  · refine ⟨(insideBins D u v).card,?_⟩
    rw [Int.cast_natCast]
    exact displacement h (hx.trans hu.1) (hv.2.trans hy) hl hr h' hJ
      ((mul_le_mul_of_nonneg_right (sub_le_sub hv.2 hu.1) hj).trans hs)
  · exact ⟨0,by rw [h']; simp; positivity⟩
  refine ⟨-((insideBins D v u).card:ℤ),?_⟩
  rw [Int.cast_neg,Int.cast_natCast,show v-u- -((insideBins D v u).card:ℝ) =
    -(u-v-((insideBins D v u).card:ℝ)) by ring,neg_sq]
  exact displacement h (hx.trans hv.1) (hu.2.trans hy) hr hl h' hJ
    ((mul_le_mul_of_nonneg_right (sub_le_sub hu.2 hv.1) hj).trans hs)

end OracleCount.Penalised.Extreme.Fast.RigidityPhase
