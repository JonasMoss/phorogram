module
public import Penalised.FastSlopeSumTerminalPair
import Mathlib.Tactic

/-! Freeze at the neighbour's population average. This choice eliminates its drift and makes the sharp pair cap available for the complete merge. See oracle/notes/response-pressure.md, Terminal comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTerminalCost
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds
  SlopeSumMarked SlopeSumTrial SlopeSumTileBound SlopeSumOffer ShapeResidual ScanPower
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B D S : Bins}
  {a b c u w h L p m U l r x y z α K M T R γ q v s J : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ} {e d : ℝ × ℝ}


theorem single (α p r : ℝ) (Y : Fin n → ℝ) (a b : ℝ) :
    criterion α p Y {(a,b)}/r^α = actual α p r Y a b := by
  rw [← sum_actual, Finset.sum_singleton]

theorem merge (ha : 0 ≤ α) (hp : 0 < r) (hu : r ≤ U) (hab : a < b) (hbc : b < c)
    (h₁ : ShapeMerge.cost α p r Y a b + ShapeMerge.cost α p r Y b c ≤ p + m)
    (h₂ : -1 ≤ ShapeMerge.cost α p r Y a c) (hm : 0 ≤ m) :
    criterion α p Y {(a,b)} + criterion α p Y {(b,c)} - criterion α p Y {(a,c)} ≤
      (m+1)*U^α := by
  have hl : (criterion α p Y {(a,b)} + criterion α p Y {(b,c)} -
      criterion α p Y {(a,c)})/r^α ≤ m + 1 := by
    rw [sub_div,add_div,single,single,single]
    unfold ShapeMerge.cost at h₁ h₂
    linarith only [h₁,h₂,affine_split α p r Y hab.le hbc.le]
  exact ((div_le_iff₀ (rpow_pos_of_pos hp _)).mp hl).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le hu ha) (by positivity))

theorem anchor (hr : ShapeResidual.Ready n w J α l M h L)
    (hf : Dens f g) (hs : Slopes f l U) (hl : 0 < l)
    (hY : ShapeHeight.Heights f Y w l U J) (ha : 0 ≤ α) (hw : 0 < w)
    (hp : p ∈ Icc 0 (2*L)) (hr₀ : l/2 ≤ r)
    (h₁ : 0 ≤ a) (h₂ : b ≤ 1) (he : w ≤ b-a) (hM : 0 ≤ M)
    (hd : |avg f a b-r| ≤ M*h)
    (hZ : score (densLaw f) (Ico a b) Y ^ 2 ≤ 2*L)
    (h : b-a ≤ h/L^6 ∨ avg f a b = r) :
    ShapeMerge.cost α p r Y a b ≤ score (densLaw f) (Ico a b) Y ^ 2 + 6 := by
  rcases h with hh|heq
  · exact ShapeResidual.tiny hr ha hl hw hY hf hs h₁ h₂ he hr₀ hM hd hp hZ hh
  have hpos := (half_pos hl).trans_le hr₀
  have ht := sub_pos.mp (hw.trans_le he)
  have hz := ShapeResidual.score_eq hf hs hl hr.size h₁ ht h₂ Y
  rw [heq,ShapeResidual.increment_eq hr.size ht hpos] at hz
  have hh := mul_right_cancel₀ hpos.ne' hz
  have h₀ := (ShapeResidual.envelope hr ha hl hw hY h₁ h₂ he hr₀ hd hp).2
    (hh.trans_le (hZ.trans (by linarith [hr.level])))
  linarith only [h₀,hh]

theorem pair (hr : ShapeResidual.Ready n w J α l M h L)
    (hf : Dens f g) (hs : Slopes f l U) (hl : 0 < l)
    (hY : ShapeHeight.Heights f Y w l U J) (ha : 0 ≤ α) (hw : 0 < w)
    (hp : p ∈ Icc 0 (2*L)) (h₁ : 0 ≤ a) (h₂ : c ≤ 1)
    (he : w ≤ b-a) (hd : w ≤ c-b) (hM : 0 ≤ M)
    (hnear : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |f x-f y| ≤ M*h)
    (hZ : pairScore (densLaw f) (a,b,c) Y ≤ T) (ht : T ≤ 2*L)
    (hshort : b-a ≤ h/L^6 ∨ c-b ≤ h/L^6) :
    criterion α p Y {(a,b)} + criterion α p Y {(b,c)} - criterion α p Y {(a,c)} ≤
      (max (T-p) 0+13)*U^α := by
  have hab := sub_pos.mp (hw.trans_le he)
  have hbc := sub_pos.mp (hw.trans_le hd)
  have h₃ := h₁.trans hab.le
  have h₄ := hbc.le.trans h₂
  have hex : ∃ r, r ∈ Icc l U ∧
      (b-a ≤ h/L^6 ∨ avg f a b = r) ∧ (c-b ≤ h/L^6 ∨ avg f b c = r) ∧
      ∀ u t, a ≤ u → u < t → t ≤ c → |avg f u t-r| ≤ M*h := by
    have hv (d e : ℝ) (ha : a ≤ d) (hb : d < e) (hc : e ≤ c) :
        avg f d e ∈ Icc l U := by
      have h := hs _ _ (h₁.trans ha) hb.le (hc.trans h₂)
      exact ⟨(le_div_iff₀ (sub_pos.mpr hb)).mpr h.1,(div_le_iff₀ (sub_pos.mpr hb)).mpr h.2⟩
    rcases hshort with h|h
    · exact ⟨_,hv b c hab.le hbc le_rfl,.inl h,.inr rfl,fun _ _ =>
        ShapeTile.averages hf.cont hab.le hbc le_rfl hnear⟩
    exact ⟨_,hv a b le_rfl hab hbc.le,.inr rfl,.inl h,fun _ _ =>
      ShapeTile.averages hf.cont le_rfl hab hbc.le hnear⟩
  obtain ⟨r,hv,hleft,hright,havg⟩ := hex
  have hr₀ := (half_le_self hl.le).trans hv.1
  change score (densLaw f) (Ico a b) Y ^ 2 + score (densLaw f) (Ico b c) Y ^ 2 ≤ T at hZ
  have hx := anchor hr hf hs hl hY ha hw hp hr₀ h₁ h₄ he hM (havg a b le_rfl hab hbc.le)
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (hZ.trans ht)) hleft
  have hy := anchor hr hf hs hl hY ha hw hp hr₀ h₃ h₂ hd hM (havg b c hab.le hbc le_rfl)
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (hZ.trans ht)) hright
  have hz := (ShapeResidual.envelope hr ha hl hw hY h₁ h₂ (by linarith : w ≤ c-a)
    hr₀ (havg a c le_rfl (hab.trans hbc) le_rfl) hp).1
  have hm : 0 ≤ max (T-p) 0 + 12 := by linarith [le_max_right (T-p) 0]
  have hn := merge ha (hl.trans_le hv.1) hv.2 hab hbc
    (by linarith only [hx,hy,hZ,le_max_left (T-p) 0]) hz hm
  linarith only [hn]

end OracleCount.Penalised.Extreme.Fast.SlopeSumTerminalCost
