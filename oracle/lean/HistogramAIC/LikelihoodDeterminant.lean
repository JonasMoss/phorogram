module
public import HistogramAIC.LikelihoodEulerStep
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! A determinant comparison using only first derivatives of the transport.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Determinant

open MeasureTheory Metric
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def value (M : Matrix ι ι ℝ) (t : ℝ) := (1 + t • M).det

def slope (M : Matrix ι ι ℝ) (t : ℝ) := (value M t - 1)/t

def second (M : Matrix ι ι ℝ) (t : ℝ) := (value M t + value M (-t) - 2)/t^2

theorem times (M : Matrix ι ι ℝ) (t : ℝ) :
    value M t * value M (-t) = value (M*M) (-(t^2)) := by
  unfold value
  rw [← Matrix.det_mul,add_mul,mul_add,one_mul,one_mul,mul_add,mul_one,
    smul_mul_assoc,mul_smul_comm,smul_smul,neg_smul,neg_smul]
  rw [show t * -t = -(t^2) by ring,neg_smul]
  abel_nf

theorem split (M : Matrix ι ι ℝ) {t : ℝ} (ht : t ≠ 0) :
    second M t = slope M t * slope M (-t) - slope (M*M) (-(t^2)) := by
  unfold second slope
  rw [← times]
  field_simp
  ring

theorem first (M : Matrix ι ι ℝ) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (hn : ∀ᶠ t in 𝓝[>] 0, f t ≠ 0) :
    Tendsto (fun t => slope M (f t)) (𝓝[>] 0) (𝓝 M.trace) := by
  let P := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det.divX.divX
  have h := tendsto_const_nhds (x:=M.trace) |>.add
    ((P.continuous.continuousAt.tendsto.comp hf).mul hf)
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hn] with t ht
  unfold slope value
  rw [Matrix.det_one_add_smul]
  simp only [Function.comp_apply,P]
  field_simp
  ring

theorem limit (M : Matrix ι ι ℝ) :
    Tendsto (second M) (𝓝[>] 0) (𝓝 (M.trace^2 - (M*M).trace)) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ 0 := (eventually_mem_nhdsWithin).mono fun _ ht => ne_of_gt ht
  rw [sq]
  refine (((first M h hn).mul (first M (f:=fun t => -t) (by simpa using h.neg)
    (hn.mono fun _ ht => neg_ne_zero.mpr ht))).sub
    (first (M*M) (f:=fun t => -(t^2)) (by simpa using (h.pow 2).neg)
      (hn.mono fun _ ht => by simp [ht]))).congr' ?_
  exact hn.mono fun t ht => (split M ht).symm

theorem det_lip : LocallyLipschitz (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  have h : ContDiff ℝ 1 (fun A : ι → ι → ℝ => (Matrix.of A).det) := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    fun_prop
  exact h.locallyLipschitz

theorem slope_bound (R : ℝ) (hr : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : Matrix ι ι ℝ, ‖M‖ ≤ R → ∀ t : ℝ, |t| ≤ 1 →
      ‖slope M t‖ ≤ B := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (1 : Matrix ι ι ℝ) R) det_lip.locallyLipschitzOn
  refine ⟨K*R,by positivity,?_⟩
  intro M hm t ht
  by_cases he : t = 0
  · simp only [slope,he,div_zero,norm_zero]; positivity
  have hd : dist (1 + t • M) 1 = |t| * ‖M‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have h := hK.dist_le_mul (1 + t • M) (mem_closedBall.mpr (hd.trans_le
    ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hm))) 1 (mem_closedBall_self hr)
  rw [hd,Matrix.det_one,dist_eq_norm] at h
  unfold slope value
  rw [norm_div,Real.norm_eq_abs t]
  apply (div_le_iff₀ (abs_pos.mpr he)).mpr
  rw [mul_right_comm,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) K.coe_nonneg)

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {M : α → Matrix ι ι ℝ} {S : Set (Matrix ι ι ℝ)}

theorem bounded (hc : IsCompact S) :
    ∃ B : ℝ, ∀ A ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖second A t‖ ≤ B := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (continuousOn_id)
  obtain ⟨T,hT⟩ := hc.exists_bound_of_continuousOn
    (show Continuous (fun A : Matrix ι ι ℝ => A * A) from continuous_id.mul continuous_id).continuousOn
  obtain ⟨P,hp,hP⟩ := slope_bound (ι:=ι) |R| (abs_nonneg _)
  obtain ⟨Q,_,hQ⟩ := slope_bound (ι:=ι) |T| (abs_nonneg _)
  refine ⟨P*P+Q,fun A ha t ht hu => ?_⟩
  have h := hP A ((hR A ha).trans (le_abs_self _))
  rw [split A ht.ne']
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  refine add_le_add (mul_le_mul (h t (by rwa [abs_of_pos ht]))
    (h (-t) (by rwa [abs_neg,abs_of_pos ht])) (norm_nonneg _) hp)
    (hQ _ ((hT A ha).trans (le_abs_self _)) _ ?_)
  rw [abs_neg,abs_of_nonneg (sq_nonneg t)]
  exact pow_le_one₀ ht.le hu

theorem val_meas (hm : Measurable M) (t : ℝ) :
    Measurable (fun x => value (M x) t) :=
  by
    simp only [value,Matrix.det_apply',Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.measurable_fun_sum
    intro σ _
    apply Measurable.const_mul
    exact Finset.measurable_fun_prod _ (fun j _ => measurable_const.add (hm.eval_matrix.const_mul _))

theorem val_int (hm : Measurable M) (hc : IsCompact S)
    (hs : ∀ᵐ x ∂μ, M x ∈ S) (t : ℝ) : Integrable (fun x => value (M x) t) μ := by
  have hv : Continuous (fun A : Matrix ι ι ℝ => value A t) :=
    det_lip.continuous.comp (continuous_const.add (continuous_id.const_smul t))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
  exact Integrable.of_bound (val_meas hm t).aestronglyMeasurable C (hs.mono fun x hx => hC _ hx)

theorem compare (hm : Measurable M) (hc : IsCompact S)
    (hs : ∀ᵐ x ∂μ, M x ∈ S)
    (cost : ∀ᶠ t : ℝ in 𝓝 0, (∫ x, |value (M x) t| ∂μ) ≤ μ.real univ) :
    (∫ x, (M x).trace^2 - (M x * M x).trace ∂μ) ≤ 0 := by
  obtain ⟨B,hB⟩ := bounded hc
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds zero_lt_one))
  have hd := tendsto_integral_filter_of_dominated_convergence
    (F:=fun t x => second (M x) t) (μ:=μ) (fun _ => B)
    (Eventually.of_forall fun t => ((((val_meas hm t).add (val_meas hm (-t))).sub
      measurable_const).div_const (t^2)).aestronglyMeasurable)
    (hu.mono fun t ht => hs.mono fun x hx => hB _ hx _ ht.1 ht.2)
    (integrable_const _) (ae_of_all _ fun x => limit (M x))
  apply le_of_tendsto hd
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds cost,
    eventually_nhdsWithin_of_eventually_nhds (neg.eventually cost)] with t hp hn
  have hi := val_int hm hc hs
  have le (s : ℝ) := integral_mono (hi s) (hi s).abs (fun x => le_abs_self _)
  unfold second
  rw [integral_div,integral_sub (f:=fun x => value (M x) t + value (M x) (-t)) ((hi t).add (hi (-t))) (integrable_const _),
    integral_add (hi t) (hi (-t)),integral_const,smul_eq_mul]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
  linarith [(le t).trans hp,(le (-t)).trans hn]

theorem square_compare (hm : Measurable M) (hc : IsCompact S) (hs : ∀ᵐ x ∂μ, M x ∈ S)
    (cost : ∀ᶠ t : ℝ in 𝓝 0, (∫ x, |value (M x) t| ∂μ) ≤ μ.real univ) :
    Integrable (fun x => (M x * M x).trace) μ ∧
      (∫ x, (M x).trace^2 ∂μ) ≤ ∫ x, (M x * M x).trace ∂μ := by
  have h (f : Matrix ι ι ℝ → ℝ) (hf : Continuous f)
      (he : Measurable (fun x => f (M x))) : Integrable (fun x => f (M x)) μ := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound he.aestronglyMeasurable C (hs.mono fun x hx => hC _ hx)
  have hi := h (fun A => A.trace^2) (by fun_prop) (by
    apply Measurable.pow_const
    exact Finset.measurable_fun_sum _ (fun j _ => hm.eval_matrix (i:=j) (j:=j)))
  have hj := h (fun A => (A*A).trace) (by fun_prop) (by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    apply Finset.measurable_fun_sum
    intro j _
    apply Finset.measurable_fun_sum
    intro k _
    exact hm.eval_matrix.mul hm.eval_matrix)
  have he := compare hm hc hs cost
  rw [integral_sub hi hj] at he
  exact ⟨hj,sub_nonpos.mp he⟩
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Determinant
