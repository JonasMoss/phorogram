module

public import PseudoRegular.SamplingTest
public import Count.Poisson
public import Count.Splitting
public import Count.Moments
import AlmostSure.RegProb
import Mathlib.Tactic

/-! Moderate deviations of one squared count, including zero-mass intervals. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem tilt_tail (r : ℝ≥0) (u x : ℝ) :
    (poissonMeasure r).real {k | x ≤ u * k - r * (exp u - 1)} ≤ exp (-x) := by
  have h := mul_meas_ge_le_lintegral (μ := poissonMeasure r)
    (f := poissonTilt r u) (measurable_of_countable _) (ENNReal.ofReal (exp x))
  rw [lintegral_poissonTilt] at h
  have bound := ENNReal.toReal_mono ENNReal.one_ne_top h
  simp only [poissonTilt,ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_one, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, exp_le_exp] at bound
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact bound

theorem poisson_square_tail {r : ℝ≥0} {v x : ℝ} (hr : (r:ℝ) ≤ v) (hx : 0 < x) (hv : x ≤ v) :
    (poissonMeasure r).real {k | 4*v*x ≤ ((k:ℝ)-r)^2} ≤ 2 * exp (-x) := by
  have hv' := hx.trans_le hv
  let s := √(x/v)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs1 : s ≤ 1 := sqrt_le_one.mpr ((div_le_one hv').mpr hv)
  have hs2 : s^2 = x/v := sq_sqrt (by positivity)
  let E (u : ℝ) := {k : ℕ | x ≤ u * k - r * (exp u - 1)}
  have key (u : ℝ) (hu : |u| = s) (k : ℕ) (hk : 2*x ≤ u*((k:ℝ)-r)) : k ∈ E u := by
    have he := AlmostSure.exp_le_quad (hu.trans_le hs1)
    have he' := mul_le_mul_of_nonneg_left he r.coe_nonneg
    have hsq : u^2 = x/v := by rw [← sq_abs,hu,hs2]
    have hb : (r:ℝ)*u^2 ≤ x := by
      apply (mul_le_mul_of_nonneg_right hr (sq_nonneg u)).trans
      rw [hsq,mul_div_cancel₀ _ hv'.ne']
    change x ≤ _
    linarith
  rw [two_mul]
  refine (measureReal_mono (s₂ := E s ∪ E (-s)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (tilt_tail r s x) (tilt_tail r (-s) x)))
  intro k hk
  have hsq : (2*x)^2 ≤ (s*((k:ℝ)-r))^2 := by
    rw [mul_pow s,hs2]
    calc
      _ = x/v*(4*v*x) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have h := le_of_sq_le_sq (hsq.trans_eq (sq_abs _).symm) (abs_nonneg (s*((k:ℝ)-r)))
  rcases le_total 0 (s*((k:ℝ)-r)) with hpos | hneg
  · exact Or.inl (key s (abs_of_nonneg hs) k (by rwa [abs_of_nonneg hpos] at h))
  · exact Or.inr (key (-s) (by simp [abs_of_nonneg hs]) k (by
      rw [neg_mul]; rwa [abs_of_nonpos hneg] at h))


/-- Squared residual divided by the deterministic exposure, typically n times width. -/
def squareCount (μ : Measure ℝ) (n : ℕ) (S : Set ℝ) (b : ℝ) (w : Batch) : ℝ :=
  ((countIn S w:ℝ) - n * μ.real S)^2 / b

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} {n : ℕ} {b M x : ℝ}

theorem squareCount_mean (hs : MeasurableSet S) (n : ℕ) (b : ℝ) :
    Integrable (squareCount μ n S b) (poissonSample μ n) ∧
    (∫ w, squareCount μ n S b w ∂poissonSample μ n) = n * μ.real S / b := by
  let r : ℝ≥0 := n * (μ S).toNNReal
  have hr : (r:ℝ) = n * μ.real S := by simp only [r,NNReal.coe_mul,NNReal.coe_natCast]; rfl
  let g (k : ℕ) := ((k:ℝ)-r)^2
  have hm := measurable_countIn hs
  have hi : Integrable g ((poissonSample μ n).map (countIn S)) := by
    rw [countIn_law μ n hs]; exact (poisson_centered r).2.1
  have he : squareCount μ n S b = fun w => g (countIn S w) / b := by
    ext w; simp only [squareCount,g,hr]
  rw [he,integral_div,← integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    countIn_law μ n hs]
  exact ⟨(hi.comp_measurable hm).div_const _,congrArg (· / b) ((poisson_centered r).2.2.2.trans hr)⟩

theorem squareCount_tail (hs : MeasurableSet S) (hb : 0 < b) (hm : n * μ.real S ≤ M*b)
    (hx : 0 < x) (hv : x ≤ M*b) :
    (poissonSample μ n).real {w | 4*M*x ≤ squareCount μ n S b w} ≤ 2 * exp (-x) := by
  let r : ℝ≥0 := n * (μ S).toNNReal
  have hr : (r:ℝ) = n * μ.real S := by simp only [r,NNReal.coe_mul,NNReal.coe_natCast]; rfl
  have h := poisson_square_tail (hr.trans_le hm) hx hv
  change (poissonMeasure ((n:ℝ≥0) * (μ S).toNNReal)).real _ ≤ _ at h
  rw [← countIn_law μ n hs, measureReal_def,Measure.map_apply (measurable_countIn hs)
    (Set.to_countable _).measurableSet] at h
  refine (measureReal_mono ?_).trans h
  intro w hw
  change 4*M*x ≤ _ / b at hw
  change 4*(M*b)*x ≤ ((countIn S w:ℝ)-r)^2
  rw [hr]
  linarith [(le_div_iff₀ hb).mp hw]


open GeneralPilot SharpRisk

theorem sampleGap_centered {f : ℝ → ℝ} (h : H1Density f) (hn : 0 < n)
    (X : Fin n → ℝ) {e : ℝ × ℝ} (hl : 0 ≤ e.1) (hw : e.1 < e.2) (hr : e.2 ≤ 1) :
    let Z := squareCount (densLaw f) n (Ico e.1 e.2) (n * width e)
    scale n * sampleGap f X e = Z (draw n X) - ∫ w, Z w ∂poissonSample (densLaw f) n := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  have hp : prim (ext f) e.2 - prim (ext f) e.1 = cellInt f e := by
    rw [prim_sub h.dens.cont]
    refine intervalIntegral.integral_congr fun x hx => ext_eq ?_
    rw [uIcc_of_le hw.le] at hx
    exact Icc_subset_Icc hl hr hx
  have hm : (densLaw f).real (Ico e.1 e.2) = cellInt f e := by
    rw [← h.law_ext,densLaw_Ico h.dens hl hw.le hr,hp]
  have hc : sampleMass X e.1 e.2 = (countIn (Ico e.1 e.2) (draw n X):ℝ) / n := by
    simp only [sampleMass,countIn,draw,mem_Ico,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rfl
  have hw' : 0 < width e := sub_pos.mpr hw
  have ht := scale_pos hn
  dsimp only
  rw [(squareCount_mean measurableSet_Ico _ _).2,squareCount,hm,sampleGap,noise,massErr,hc,hp,
    mul_sub,← mul_assoc,← pow_succ',scale_cube]
  field_simp

end OracleCount.PseudoRegular
