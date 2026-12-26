module
public import Penalised.ClockLaw
import Mathlib.Tactic

/-! Independent Brownian windows with ordered, disjoint deterministic clocks. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} [LinearOrder ι] {s r : ι → ℝ}

private def window (W : ℝ≥0 → Ω → ℝ) (a b : ℝ) (J : ℕ) (ω : Ω) (t : Icc (0:ℝ) J) :=
  (W (a + b*t.val).toNNReal ω - W a.toNNReal ω) / √b

private def later (W : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) (t : ℝ≥0) :=
  W (a.toNNReal + t) ω - W a.toNNReal ω

private def earlier (W : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) (t : Iic a.toNNReal) :=
  W t.val ω

omit [MeasurableSpace Ω] in
private theorem later_window (W : ℝ≥0 → Ω → ℝ) {a b : ℝ} (J : ℕ)
    (ha : 0 ≤ a) (hb : 0 < b) :
    Measurable[MeasurableSpace.comap (later W a) inferInstance] (window W a b J) := by
  have hm : Measurable[MeasurableSpace.comap (later W a) inferInstance] (later W a) :=
    measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Ω := MeasurableSpace.comap (later W a) inferInstance
  apply measurable_pi_iff.mpr
  intro t
  simp only [window,Real.toNNReal_add ha (mul_nonneg hb.le t.2.1)]
  exact ((measurable_pi_apply (b*t.val).toNNReal).comp hm).div_const _

omit [MeasurableSpace Ω] in
private theorem earlier_window (W : ℝ≥0 → Ω → ℝ) {a b c : ℝ} (J : ℕ)
    (hb : 0 < b) (hac : a+b*J ≤ c) :
    Measurable[MeasurableSpace.comap (earlier W c) inferInstance] (window W a b J) := by
  have hm : Measurable[MeasurableSpace.comap (earlier W c) inferInstance] (earlier W c) :=
    measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Ω := MeasurableSpace.comap (earlier W c) inferInstance
  apply measurable_pi_iff.mpr
  intro t
  let x : Iic c.toNNReal := ⟨a.toNNReal,Real.toNNReal_mono
    ((le_add_of_nonneg_right (by positivity : 0 ≤ b*J)).trans hac)⟩
  let y : Iic c.toNNReal := ⟨(a+b*t.val).toNNReal,Real.toNNReal_mono
    ((add_le_add_right (mul_le_mul_of_nonneg_left t.2.2 hb.le) _).trans hac)⟩
  exact (((measurable_pi_apply y).comp hm).sub ((measurable_pi_apply x).comp hm)).div_const _

private theorem window_independent (h : IsBrownianReal W μ) (J : ℕ)
    (hs : ∀ i, 0 ≤ s i) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i < j → s i + r i * J ≤ s j) :
    iIndepFun (fun i => window W (s i) (r i) J) μ := by
  have := (h.hasLaw_eval 1).isProbabilityMeasure
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S E
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hi ih =>
    intro hm
    have hE (j) (hj : j ∈ S) := hm j (Finset.mem_insert_of_mem hj)
    have hn : i ∉ S := fun h' => (hi i h').false
    rw [Finset.set_biInter_insert,Finset.prod_insert hn,← ih hE]
    have hind : IndepFun (later W (s i)) (earlier W (s i)) μ :=
      h.toIsPreBrownianReal.indepFun_shift _
    refine (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp hind) _ _
      (later_window W J (hs i) (hr i) (hm i (Finset.mem_insert_self ..))) ?_
    exact MeasurableSet.biInter S.countable_toSet fun j hj =>
      earlier_window W J (hr j) (hsep j i (hi j hj)) (hE j hj)

/-- Each scaled window is observed only up to J. Adjacent windows may share
an endpoint, since both paths are centred at their own starting point. -/
theorem scaledPath_independent (h : IsBrownianReal W μ) (J : ℕ)
    (hs : ∀ i, 0 ≤ s i) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i < j → s i + r i * J ≤ s j) :
    iIndepFun (fun i ω (t : Icc (0:ℝ) J) => scaledPath W (s i) (r i) ω t.val) μ := by
  refine (window_independent h J hs hr hsep).congr ?_
  intro i
  filter_upwards [scaledPath_ae h (hs i) (hr i)] with ω hω
  funext t
  exact (hω _ t.2.1).symm

end OracleCount.Penalised.Local
