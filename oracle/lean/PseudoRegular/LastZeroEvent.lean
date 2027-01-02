module

public import PseudoRegular.FirstZeroTime
public import PseudoRegular.ReverseWindow
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

def zeroTimes (f : Path) : Set ℝ := Subtype.val '' {u : I | f u = 0}

def firstSafe (f : Path) : Prop :=
  ∀ z, IsLeast (zeroTimes f) z → ∀ s : ℝ, 0 < s →
    z+s ∈ zeroTimes f → z+2*s ∉ zeroTimes f

private theorem firstSafe_meas_aux (q : ℝ) :
    MeasurableSet {p : ℝ × Path | ∃ t u v : I,
        t.val = p.1 ∧ t.val + q ≤ u.val ∧ v.val = 2*u.val - t.val ∧
        p.2 t = 0 ∧ p.2 u = 0 ∧ p.2 v = 0} := by
  let S := {p : (ℝ × Path) × (I × I × I) |
    p.2.1.val = p.1.1 ∧ p.2.1.val + q ≤ p.2.2.1.val ∧
    p.2.2.2.val = 2*p.2.2.1.val - p.2.1.val ∧ p.1.2 p.2.1 = 0 ∧
    p.1.2 p.2.2.1 = 0 ∧ p.1.2 p.2.2.2 = 0}
  have hc : IsClosed S := by
    unfold S
    simp only [ofPred_and]
    repeat' first
      | apply IsClosed.inter
      | exact isClosed_eq (by fun_prop) (by fun_prop)
      | exact isClosed_le (by fun_prop) (by fun_prop)
  convert (isClosedMap_fst_of_compactSpace S hc).measurableSet using 1
  ext p
  simp [S,image]

private theorem least_firstAt {f : Path} {z : ℝ} (hz : IsLeast (zeroTimes f) z) :
    firstAt 0 f = z := by
  have hf := firstAt_least 0 f
  refine hf.unique ⟨Or.inr hz.1,fun x hx => ?_⟩
  rcases hx with he | hx
  · obtain ⟨u,_,hu⟩ := hz.1
    rw [← hu,he]
    exact u.property.2
  exact hz.2 hx

/-- The absence of an arithmetic triple starting at the first zero is a
measurable condition on continuous paths. -/
theorem firstSafe_meas : MeasurableSet {f : Path | firstSafe f} := by
  let S := fun q : {q : ℚ // 0 < q} =>
    {p : ℝ × Path | ∃ t u v : I,
      t.val = p.1 ∧ t.val + q.val ≤ u.val ∧ v.val = 2*u.val - t.val ∧
      p.2 t = 0 ∧ p.2 u = 0 ∧ p.2 v = 0}
  suffices {f : Path | firstSafe f}ᶜ =
      (fun f => (firstAt 0 f,f)) ⁻¹' ⋃ q, S q by
    rw [← MeasurableSet.compl_iff,this]
    exact ((firstAt_meas 0).prodMk measurable_id)
      (MeasurableSet.iUnion fun q => firstSafe_meas_aux _)
  ext f
  simp only [mem_compl_iff,mem_ofPred_eq,firstSafe,mem_preimage,mem_iUnion]
  constructor
  · intro he
    push Not at he
    obtain ⟨z,hz,s,hs,⟨u,hu,hu'⟩,v,hv,hv'⟩ := he
    obtain ⟨t,ht,ht'⟩ := hz.1
    obtain ⟨q,hq,hqs⟩ := exists_rat_btwn hs
    refine ⟨⟨q,by exact_mod_cast hq⟩,t,u,v,ht'.trans (least_firstAt hz).symm,?_,?_,ht,hu,hv⟩
    · change t.val + (q:ℝ) ≤ u.val
      linarith
    linarith
  · rintro ⟨q,t,u,v,ht,hq,hv,ht0,hu0,hv0⟩ h
    have hz : IsLeast (zeroTimes f) t.val := by
      refine ⟨⟨t,ht0,rfl⟩,fun x hx => ?_⟩
      rw [ht]
      exact (firstAt_least 0 f).2 (Or.inr hx)
    have hq' : 0 < (q.val:ℝ) := by exact_mod_cast q.property
    exact h _ hz (u.val-t.val) (by linarith) ⟨u,hu0,by ring⟩ ⟨v,hv0,by linarith⟩

def addHeight (p : ℝ × Path) : Path :=
  ⟨fun t => p.1 + p.2 t,continuous_const.add p.2.continuous⟩

theorem addHeight_meas : Measurable addHeight := by
  refine dense_window_embedding.measurable_comp_iff.mp (Measurable.of_eval fun n => ?_)
  exact measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)

theorem firstSafe_reverse (h : IsBrownianReal W P) (z : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hf : ∀ b : ℝ, ∀ᵐ ω ∂P,
      let Z := {x ∈ Icc (0:ℝ) 1 | W x.toNNReal ω = b}
      ∀ t, IsLeast Z t → ∀ s : ℝ, 0 < s → t+s ∈ Z → t+2*s ∉ Z) :
    ∀ᵐ ω ∂P, firstSafe (addHeight (reversePair h z δ ω)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let A := {p : ℝ × Path | firstSafe (addHeight p)}
  have hm : MeasurableSet A := addHeight_meas firstSafe_meas
  have hv : ∀ᵐ p ∂((gaussianReal 0 1).prod (P.map (windowMk h 0 (1-δ)))), p ∈ A := by
    refine (Measure.ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall fun a => ?_)
    rw [windowMk_law h le_rfl (sub_pos.mpr hδ1)]
    have hma : MeasurableSet {x | (a,x) ∈ A} := measurable_prodMk_left hm
    have hr : 0 < Real.sqrt (1-δ) := Real.sqrt_pos.mpr (sub_pos.mpr hδ1)
    let T := fun x : Path => Real.sqrt (1-δ) • x
    have ht : Measurable T := by unfold T; fun_prop
    refine (ae_map_iff ht.aemeasurable hma).mpr ?_
    refine (ae_map_iff (brownianWindow_meas h 0 1) (ht hma)).mpr ?_
    filter_upwards [brownianWindow_unit h,hf (-a/Real.sqrt (1-δ))] with ω hw hw'
    change firstSafe (addHeight (a,T (brownianWindow W 0 1 ω)))
    unfold firstSafe
    have he : zeroTimes (addHeight (a,T (brownianWindow W 0 1 ω))) =
        {x ∈ Icc (0:ℝ) 1 | W x.toNNReal ω = -a/Real.sqrt (1-δ)} := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        change a + Real.sqrt (1-δ) * brownianWindow W 0 1 ω u = 0 at hu
        rw [hw] at hu
        exact ⟨u.property,(eq_div_iff hr.ne').mpr (by nlinarith)⟩
      rintro ⟨hx,hx'⟩
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      change a + Real.sqrt (1-δ) * brownianWindow W 0 1 ω ⟨x,hx⟩ = 0
      rw [hw]
      change a + Real.sqrt (1-δ) * W x.toNNReal ω = 0
      nlinarith [(eq_div_iff hr.ne').mp hx']
    rw [he]
    exact hw'
  exact ae_of_ae_map (reversePair_meas h z δ).aemeasurable ((reversePair_ac h z hδ hδ1).ae_le hv)

end OracleCount.PseudoRegular
