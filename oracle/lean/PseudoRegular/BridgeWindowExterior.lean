module

public import PseudoRegular.BridgeWindow
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Brownian bridges are independent of the exterior of their windows -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


open scoped Real
local notation "Path" => C(unitInterval, ℝ)

private theorem bridge_cov (h : IsPreBrownianReal W P)
    {a d t : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : t ≤ a ∨ a + d ≤ t)
    (u : unitInterval) :
    cov[fun ω => (√d)⁻¹ * (W (a+d*u.val).toNNReal ω - W a.toNNReal ω -
      u.val * (W (a+d).toNNReal ω - W a.toNNReal ω)), W t.toNNReal; P] = 0 := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hm (s) := (h.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hl : a ≤ a+d*u.val := le_add_of_nonneg_right (mul_nonneg hd u.property.1)
  have hr : a+d*u.val ≤ a+d := add_le_add_right
    (mul_le_of_le_one_right hd u.property.2) _
  rw [covariance_const_mul_left,covariance_fun_sub_left, covariance_const_mul_left,
    covariance_fun_sub_left,covariance_fun_sub_left]
  · simp only [h.covariance_eval]
    rcases he with h1|h1
    · simp only [min_eq_right (Real.toNNReal_mono h1),
        min_eq_right (Real.toNNReal_mono (h1.trans hl)),
        min_eq_right (Real.toNNReal_mono ((h1.trans hl).trans hr))]
      ring
    · simp only [min_eq_left (Real.toNNReal_mono h1),
        min_eq_left (Real.toNNReal_mono (hr.trans h1)),
        min_eq_left (Real.toNNReal_mono (hl.trans (hr.trans h1))),
        Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (ha.trans hl),
        Real.coe_toNNReal _ ((ha.trans hl).trans hr)]
      ring
  all_goals first | exact hm _ | exact (hm _).sub (hm _) |
    exact ((hm _).sub (hm _)).const_mul u.val

variable {ι κ : Type*} {a d : ι → ℝ} {t : κ → ℝ}

private theorem bridge_dense_exterior (h : IsBrownianReal W P)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i j, t j ≤ a i ∨ a i + d i ≤ t j) :
    IndepFun (fun ω (p : ι × unitInterval) => (√(d p.1))⁻¹ * (W (a p.1+d p.1*(p.2:unitInterval).val).toNNReal ω -
      W (a p.1).toNNReal ω - p.2.val * (W (a p.1+d p.1).toNNReal ω - W (a p.1).toNNReal ω)))
      (fun ω j => W (t j).toNNReal ω) P := by
  let l := fun i => (a i).toNNReal
  let r := fun i => (a i+d i).toNNReal
  let m := fun i (u : unitInterval) => (a i+d i*u.val).toNNReal
  let X := fun (p : ι × unitInterval) ω =>
    (√(d p.1))⁻¹ * (W (m p.1 p.2) ω - W (l p.1) ω -
      p.2.val * (W (r p.1) ω - W (l p.1) ω))
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := X) (Y := fun j => W (t j).toNNReal) ?_ ?_ ?_ ?_
  · apply h.isGaussianProcess.of_isGaussianProcess
    rintro (⟨i,u⟩|j)
    · refine ⟨{l i,m i u,r i},
        { toFun := fun x => (√(d i))⁻¹ * (x ⟨m i u,by simp⟩ - x ⟨l i,by simp⟩ -
            u.val * (x ⟨r i,by simp⟩ - x ⟨l i,by simp⟩))
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }, ?_⟩
      intro ω
      rfl
    refine ⟨{(t j).toNNReal}, { toFun := fun x => x ⟨(t j).toNNReal,by simp⟩
                                map_add' := by intros; rfl
                                map_smul' := by intros; rfl }, ?_⟩
    intro ω
    rfl
  · intro p
    have h1 := h.aemeasurable
    unfold X
    fun_prop
  · exact fun _ => h.aemeasurable _
  · exact fun p j => bridge_cov h.toIsPreBrownianReal (ha _) (hd _) (he _ j) p.2

/-- Simultaneous independence from all deterministic exterior times, including
both endpoints of every window. The windows need not be mutually disjoint. -/
theorem bridgeWindow_exterior [Countable ι] (h : IsBrownianReal W P)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i j, t j ≤ a i ∨ a i + d i ≤ t j) :
    IndepFun (fun ω i => bridgeWindow h (a i) (d i) ω)
      (fun ω j => W (t j).toNNReal ω) P := by
  let recover := fun (x : ι × unitInterval → ℝ) i =>
    dense_window_embedding.invFun (fun n => x (i,denseSeq unitInterval n))
  have hm : Measurable recover := Measurable.of_eval fun i =>
    dense_window_embedding.measurable_invFun.comp
      (Measurable.of_eval fun n => measurable_pi_apply (i,denseSeq unitInterval n))
  have hi := (bridge_dense_exterior h ha hd he).comp hm measurable_id
  refine hi.congr ?_ EventuallyEq.rfl
  filter_upwards [ae_all_iff.mpr fun i => bridgeWindow_ae h (a i) (d i)] with ω hw
  funext i
  change dense_window_embedding.invFun (fun n => _) = _
  simp only [← hw]
  exact dense_window_embedding.leftInverse_invFun _

theorem bridgeWindow_product [Fintype ι] (h : IsBrownianReal W P)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < d i)
    (hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i) :
    P.map (fun ω i => bridgeWindow h (a i) (d i) ω) =
      Measure.pi (fun _ : ι => (P.map (brownianWindow W 0 1)).map unitBridge) := by
  rw [(bridgeWindow_indep h (fun i => (hd i).le) hs).map_fun_eq_pi_map
    (fun i => (bridgeWindow_meas h (a i) (d i)).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => bridgeWindow_law h (ha i) (hd i))


/-- The law factorization used when revealing all child endpoints before
selecting the active trials. -/
theorem bridgeWindow_joint [Fintype ι] [Countable κ] (h : IsBrownianReal W P)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < d i)
    (hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i)
    (he : ∀ i j, t j ≤ a i ∨ a i + d i ≤ t j) :
    P.map (fun ω => ((fun i => bridgeWindow h (a i) (d i) ω),
      (fun j => W (t j).toNNReal ω))) =
      (Measure.pi (fun _ : ι => (P.map (brownianWindow W 0 1)).map unitBridge)).prod
        (P.map fun ω j => W (t j).toNNReal ω) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hi := bridgeWindow_exterior h ha (fun i => (hd i).le) he
  rw [hi.map_prod_eq_prod_map_map (.of_eval fun _ => (bridgeWindow_meas h _ _).aemeasurable)
    (.of_eval fun _ => h.aemeasurable _),bridgeWindow_product h ha hd hs]

end OracleCount.PseudoRegular
