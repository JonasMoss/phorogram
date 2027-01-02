module

public import PseudoRegular.WindowGapMap
public import PseudoRegular.SegmentLaw
import Mathlib.Tactic

/-! # Initial oscillation and deterministic interval extrema of Brownian motion -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

private theorem segment_endpoint_law (h : IsBrownianReal W P) {a d b e : ℝ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (he : 0 ≤ e) (hs : a+d ≤ b ∨ b+e ≤ a) :
    P.map (fun ω => (windowMk h a d ω,windowMk h b e ω 1)) =
      (P.map (windowMk h a d)).prod (gaussianReal 0 e.toNNReal) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hi : IndepFun (windowMk h a d) (fun ω => windowMk h b e ω 1) P :=
    (window_gap_indep h (fun _ : Unit => a) (fun _ => d) (fun _ : Unit => b) (fun _ => e)
      (fun _ => hd) (fun _ => he) (by simp) (by simp) (fun _ _ => hs)).comp
      (measurable_pi_apply ()) (measurable_pi_apply ())
  have hg : Measurable (fun ω => windowMk h b e ω 1) :=
    (ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)
  rw [hi.map_prod_eq_prod_map_map (windowMk_meas h _ _).aemeasurable
    hg.aemeasurable,
    window_endpoint h hb he]

private def oneSide (s : ℝ) : Set Path := {x | ∀ u : I, 0 ≤ s * x u}

private theorem oneSide_meas (s : ℝ) : MeasurableSet (oneSide s) := by
  simp only [oneSide,ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).measurableSet

private theorem oneSide_measure (h : IsBrownianReal W P) (s : ℝ) {d : ℝ} (hd : 0 < d) :
    P (windowMk h 0 d ⁻¹' oneSide s) = P.map (brownianWindow W 0 1) (oneSide s) := by
  rw [← Measure.map_apply (windowMk_meas h _ _) (oneSide_meas s),windowMk_law h le_rfl hd,
    Measure.map_apply (show Measurable (fun x : Path => Real.sqrt d • x) by fun_prop) (oneSide_meas s)]
  congr 1
  ext x
  simp only [oneSide,mem_preimage,mem_ofPred_eq,smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm s (Real.sqrt d),mul_nonneg_iff_of_pos_left (Real.sqrt_pos.mpr hd)]

private theorem oneSide_continues (h : IsBrownianReal W P) (s : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂P, windowMk h 0 d ω ∈ oneSide s →
      0 ≤ s * (windowMk h 0 d ω 1 + windowMk h d d ω 1) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hbig : windowMk h 0 (d+d) ⁻¹' oneSide s ≤ᵐ[P] windowMk h 0 d ⁻¹' oneSide s := by
    filter_upwards [windowMk_ae h 0 d,windowMk_ae h 0 (d+d)] with ω hw hw' hx u
    let v : I := ⟨u.val/2, by constructor <;> linarith [u.property.1,u.property.2]⟩
    have hv : (d+d)*v.val = d*u.val := by change (d+d)*(u.val/2) = _; ring
    have hv' := hx v
    rwa [hw' v,hv,← hw u] at hv'
  have heq := ae_eq_of_ae_subset_of_measure_ge hbig
    (le_of_eq ((oneSide_measure h s hd).trans (oneSide_measure h s (add_pos hd hd)).symm))
    (((windowMk_meas h _ _) (oneSide_meas s)).nullMeasurableSet) (measure_ne_top _ _)
  filter_upwards [windowMk_ae h 0 d,windowMk_ae h 0 (d+d),windowMk_ae h d d,heq]
    with ω hw hw' hz he hx
  have hf : windowMk h 0 (d+d) ω ∈ oneSide s := he.mpr hx
  have hg := hf 1
  simp only [hw',show (1:I).val = 1 from rfl,mul_one,zero_add] at hg
  simp only [hw,hz,show (1:I).val = 1 from rfl,mul_one,zero_add]
  rwa [show W d.toNNReal ω - W (0:ℝ).toNNReal ω + (W (d+d).toNNReal ω - W d.toNNReal ω) =
    W (d+d).toNNReal ω - W (0:ℝ).toNNReal ω by ring]

/-- Brownian motion immediately visits either specified open half-line. By
scaling, staying on one side up to time `d` has the same probability as
staying there up to `2*d`. A fresh Gaussian increment can always cross. -/
theorem brownian_initial_sign (h : IsBrownianReal W P) {s d : ℝ} (hs : s ≠ 0) (hd : 0 < d) :
    ∀ᵐ ω ∂P, ∃ u : I, s * windowMk h 0 d ω u < 0 := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let F := windowMk h 0 d
  let G := fun ω => windowMk h d d ω 1
  have hf : Measurable F := windowMk_meas h _ _
  have hg : Measurable G := (ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)
  have ht : MeasurableSet {p : Path × ℝ | p.1 ∈ oneSide s → 0 ≤ s * (p.1 1 + p.2)} := by
    exact MeasurableSet.imp (measurable_fst (oneSide_meas _))
      (isClosed_le continuous_const (by fun_prop)).measurableSet
  have h1 : ∀ᵐ p ∂(P.map F).prod (gaussianReal 0 d.toNNReal),
      p.1 ∈ oneSide s → 0 ≤ s * (p.1 1 + p.2) := by
    rw [← segment_endpoint_law h hd.le hd.le hd.le (Or.inl (by simp))]
    exact (ae_map_iff (hf.prodMk hg).aemeasurable ht).mpr (oneSide_continues h s hd)
  filter_upwards [ae_of_ae_map hf.aemeasurable (Measure.ae_ae_of_ae_prod h1)] with ω hw
  by_contra! hn
  let A := {y : ℝ | ¬ 0 ≤ s * (F ω 1 + y)}
  have ha : IsOpen A := (isClosed_le continuous_const
    (show Continuous (fun y => s * (F ω 1 + y)) by fun_prop)).isOpen_compl
  have hne : A.Nonempty := by
    refine ⟨-s - F ω 1,?_⟩
    change ¬ 0 ≤ s * (F ω 1 + (-s - F ω 1))
    nlinarith [sq_pos_of_ne_zero hs]
  apply (ha.measure_pos volume hne).ne'
  apply gaussianReal_absolutelyContinuous' 0 (Real.toNNReal_pos.mpr hd).ne'
  apply (ae_iff (p := fun y => 0 ≤ s * (F ω 1 + y))).mp
  filter_upwards [hw] with y hy using hy hn

private def touchesFrom (s c : ℝ) : Set (Path × ℝ) :=
  {p | (∀ u : I, 0 ≤ s * (p.1 u + p.2 - c)) ∧ ∃ u : I, p.1 u + p.2 = c}

private theorem touchesFrom_meas (s c : ℝ) : MeasurableSet (touchesFrom s c) := by
  simp only [touchesFrom,ofPred_and,ofPred_forall]
  refine (isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)).measurableSet.inter ?_
  let A := {p : (Path × ℝ) × I | p.1.1 p.2 + p.1.2 = c}
  have ha : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have he : {p : Path × ℝ | ∃ u : I, p.1 u + p.2 = c} = Prod.fst '' A := by
    ext p
    exact ⟨fun ⟨u,hu⟩ => ⟨(p,u),hu,rfl⟩, by rintro ⟨⟨p,u⟩,hp,rfl⟩; exact ⟨u,hp⟩⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace A ha).measurableSet

private theorem touchesFrom_subsingleton {s : ℝ} (hs : s ≠ 0) (c : ℝ) (x : Path) :
    (Prod.mk x ⁻¹' touchesFrom s c).Subsingleton := by
  rintro a ⟨ha,u,hu⟩ b ⟨hb,v,hv⟩
  have h1 := ha v
  have h2 := hb u
  simp only at h1 h2 hu hv
  apply mul_left_cancel₀ hs
  nlinarith [congrArg (s * ·) hu,congrArg (s * ·) hv]

/-- At a fixed positive starting time, no deterministic level is an
extremum of the path over a deterministic interval. Given its increment
path, such contact would specify at most one initial height. -/
theorem brownian_interval_sign (h : IsBrownianReal W P) (c : ℝ) {s a d : ℝ}
    (hs : s ≠ 0) (ha : 0 < a) (hd : 0 < d) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc a (a+d), W t.toNNReal ω = c →
      ∃ v ∈ Icc a (a+d), s * (W v.toNNReal ω - c) < 0 := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let F := windowMk h a d
  let G := fun ω => windowMk h 0 a ω 1
  have hf : Measurable F := windowMk_meas h _ _
  have hg : Measurable G := (ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)
  have hn : P.map (fun ω => (F ω,G ω)) (touchesFrom s c) = 0 := by
    rw [segment_endpoint_law h hd.le le_rfl ha.le (Or.inr (by simp))]
    refine Measure.measure_prod_null_of_ae_null (touchesFrom_meas s c) ?_
    exact Eventually.of_forall fun x => gaussianReal_absolutelyContinuous 0
      (Real.toNNReal_pos.mpr ha).ne' ((touchesFrom_subsingleton hs c x).measure_zero volume)
  rw [Measure.map_apply (hf.prodMk hg) (touchesFrom_meas s c)] at hn
  have hn' : ∀ᵐ ω ∂P, (F ω,G ω) ∉ touchesFrom s c := ae_iff.mpr (by simpa using! hn)
  filter_upwards [hn',windowMk_ae h a d,windowMk_ae h 0 a,h.eval_zero_ae_eq_zero]
    with ω hno hw hg' h0 t ht he
  by_contra! hb
  apply hno
  have heq (u : I) : F ω u + G ω = W (a+d*u.val).toNNReal ω := by
    simp [F,G,hw,hg',h0]
  constructor
  · intro u
    change 0 ≤ s * (F ω u + G ω - c)
    rw [heq]
    exact hb _ ⟨le_add_of_nonneg_right (mul_nonneg hd.le u.property.1),
      add_le_add_right (mul_le_of_le_one_right hd.le u.property.2) _⟩
  · let u : I := ⟨(t-a)/d,div_nonneg (sub_nonneg.mpr ht.1) hd.le,
      (div_le_one hd).mpr (by linarith [ht.2])⟩
    have hx : a+d*u.val = t := by change a+d*((t-a)/d) = t; field_simp; ring
    refine ⟨u,?_⟩
    change F ω u + G ω = c
    rw [heq,hx,he]

end OracleCount.PseudoRegular
