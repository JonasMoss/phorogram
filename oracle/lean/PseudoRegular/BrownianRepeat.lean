module

public import PseudoRegular.BrownianFirstShift
import Mathlib.Tactic

/-! # A Brownian level set almost surely has no singleton case -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

private def oscillating : Set Path :=
  {x | ∀ q : {q : ℚ // 0 < (q:ℝ)},
    (∃ u : I, 0 < u.val ∧ u.val < (q.val:ℝ) ∧ x u < 0) ∧
    ∃ v : I, 0 < v.val ∧ v.val < (q.val:ℝ) ∧ 0 < x v}

private theorem oscillating_meas : MeasurableSet oscillating := by
  simp only [oscillating,ofPred_forall]
  refine MeasurableSet.iInter fun q => IsOpen.measurableSet ?_
  rw [isOpen_iff_forall_mem_open]
  rintro X ⟨⟨u,hu,hu',hneg⟩,v,hv,hv',hpos⟩
  refine ⟨{Y : Path | Y u < 0 ∧ 0 < Y v},
    fun Y hy => ⟨⟨u,hu,hu',hy.1⟩,v,hv,hv',hy.2⟩,?_,hneg,hpos⟩
  rw [ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))

private theorem initial_oscillating (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, windowMk h 0 1 ω ∈ oscillating := by
  filter_upwards [windowMk_ae h 0 1,brownian_crossing h 0] with ω hw hi q
  have h0 : windowMk h 0 1 ω 0 = 0 := by simp [hw]
  obtain ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩ := hi.2 0 h0 _ q.property
  have h1 : 0 < u.val := u.property.1.lt_of_ne fun he =>
    hu'.ne (by rwa [show u = 0 from Subtype.ext he.symm])
  have h2 : 0 < v.val := v.property.1.lt_of_ne fun he =>
    hv'.ne' (by rwa [show v = 0 from Subtype.ext he.symm])
  exact ⟨⟨u,h1,by simpa [abs_of_pos h1] using hu,hu'⟩,v,h2,by
    simpa [abs_of_pos h2] using hv,hv'⟩

private theorem oscillating_repeat {x : Path} (hx : x ∈ oscillating)
    {ε : ℝ} (hε : 0 < ε) : ∃ u : I, 0 < u.val ∧ u.val < ε ∧ x u = 0 := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
  obtain ⟨⟨u,hu,hu',hneg⟩,v,hv,hv',hpos⟩ := hx ⟨q,hq⟩
  obtain ⟨w,hw,he⟩ := intermediate_value_uIcc (a := u) (b := v) x.continuous.continuousOn
    (show (0:ℝ) ∈ uIcc (x u) (x v) from
      ⟨(min_le_left _ _).trans hneg.le,hpos.le.trans (le_max_right _ _)⟩)
  have hlu : 0 < u := hu
  have hlv : 0 < v := hv
  have hle : w.val ≤ max u.val v.val := hw.2
  exact ⟨w,show (0:I) < w from (lt_min hlu hlv).trans_le hw.1,
    hle.trans_lt ((max_lt hu' hv').trans hq'),he⟩

/-- Every right neighborhood of the first hit inside the interval contains
another hit, almost surely. -/
theorem brownian_repeat_near (h : IsBrownianReal W P) (c : ℝ) :
    ∀ᵐ ω ∂P, let Z := pathZeros (windowMk h 0 1 ω - ContinuousMap.const I c)
      Z.Nonempty → ∀ ε : ℝ, 0 < ε → ∃ t ∈ Z, sInf Z < t ∧ t < sInf Z + ε := by
  have hi := brownian_first_shift h c
  have ho : ∀ᵐ ω ∂P, brownianWindow W (firstAt c (windowMk h 0 1 ω)) 1 ω ∈ oscillating := by
    apply ae_of_ae_map hi.aemeasurable_fst
    rw [hi.map_eq]
    exact (ae_map_iff hi.aemeasurable_snd oscillating_meas).mpr (initial_oscillating h)
  filter_upwards [ho,brownian_final_ne h c,windowMk_ae h 0 1,h.cont] with ω hω h1 hw hc
  intro Z hn ε hε
  have hz : IsCompact Z := pathZeros_isCompact _
  let X := windowMk h 0 1 ω
  obtain ⟨u,hu,he⟩ := hz.sInf_mem hn
  change X u - c = 0 at hu
  have hu' := sub_eq_zero.mp hu
  have ht : u.val < 1 := u.property.2.lt_of_ne fun he =>
    h1 (by rwa [← show u = 1 from Subtype.ext he])
  have htime : firstAt c X = u.val := by
    obtain ⟨hm,hl⟩ := firstAt_least c X
    refine le_antisymm (hl (Or.inr ⟨u,hu',rfl⟩)) ?_
    rcases hm with h'|⟨v,hv,hv'⟩
    · rw [h']; exact ht.le
    rw [he,← hv']
    exact csInf_le hz.bddBelow (show v.val ∈ Z from ⟨v,sub_eq_zero.mpr hv,rfl⟩)
  obtain ⟨w,hw0,hwe,hwz⟩ := oscillating_repeat hω (lt_min hε (sub_pos.mpr ht))
  let v : I := ⟨u.val+w.val,add_nonneg u.property.1 hw0.le,
    by linarith [(lt_min_iff.mp hwe).2]⟩
  have hx : X v - X u = 0 := by
    change brownianWindow W (firstAt c X) 1 ω w = 0 at hwz
    simp only [brownianWindow,hc,dite_eq_left,ContinuousMap.coe_mk,htime,one_mul] at hwz
    have heq (t : I) : X t = W t.val.toNNReal ω - W (0:ℝ).toNNReal ω := by
      simp [X,hw]
    rw [heq,heq,sub_sub_sub_cancel_right]
    exact hwz
  refine ⟨v.val,⟨v,?_,rfl⟩,?_,?_⟩
  · exact sub_eq_zero.mpr ((sub_eq_zero.mp hx).trans hu')
  · rw [← he]
    exact lt_add_of_pos_right _ hw0
  rw [← he]
  exact add_lt_add_right (lt_min_iff.mp hwe).1 _

/-- The compact set of level visits is empty or has distinct extrema. -/
theorem brownian_repeat (h : IsBrownianReal W P) (c : ℝ) :
    ∀ᵐ ω ∂P, let Z := pathZeros (windowMk h 0 1 ω - ContinuousMap.const I c)
      Z = ∅ ∨ sInf Z < sSup Z := by
  filter_upwards [brownian_repeat_near h c] with ω hw
  intro Z
  rcases Z.eq_empty_or_nonempty with hZ|hZ
  · exact Or.inl hZ
  obtain ⟨t,ht,hl,_⟩ := hw hZ 1 zero_lt_one
  exact Or.inr (hl.trans_le (le_csSup (pathZeros_isCompact _).bddAbove ht))

end OracleCount.PseudoRegular
