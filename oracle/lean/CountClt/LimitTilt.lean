module

public import CountClt.LimitDefs
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The tilted optimum and the total number of observations

`tiltUp_const`: the slope of the least cost in the tilt does not change if one constant is added to
all increments. Then every bin gets the same extra slope, so the tubes stay and the least cost
changes by a known amount. `tiltUp_odd`: hence it is uncorrelated with every odd function of the
sum of the increments, also after a cut at M. The proof reflects the increments: their mean changes
sign, and the rest stays. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh

variable {a η δ m : ℝ} {k : ℕ} {W V : ℕ → ℝ}

/-- The slopes sum to the increment of the path. -/
theorem slope_total (hδ : 0 < δ) {π : Finset ℕ} (h0 : 0 ∈ π) (hk : k ∈ π) (W : ℕ → ℝ) :
    ∑ x ∈ Finset.Ico 0 k, δ*Slp δ W π x = W k - W 0 := by
  have h1 : ∑ x ∈ Finset.Ico 0 k, δ*Slp δ W π x =
      ∑ x ∈ Finset.Ico 0 k, (Itp δ W π (x+1) - Itp δ W π x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Itp_succ hδ hk (Finset.mem_Ico.mp hx).2]; ring
  rw [h1, Finset.sum_Ico_sub _ (Nat.zero_le k), Itp_knot δ W hk, Itp_knot δ W h0]

/-- A constant slope m changes the total of a partition by an amount that does not depend on the
partition. -/
theorem tot_drift (hδ : 0 < δ) (hV : ∀ x ≤ k, V x = W x + m*(x*δ)) (a η : ℝ) {π : Finset ℕ}
    (h0 : 0 ∈ π) (hk : k ∈ π) :
    tot (til a δ η V) π 0 k =
      tot (til a δ η W) π 0 k + (2*m*(W k - W 0) + k*(δ*m^2)) := by
  have key : ∀ x ∈ Finset.Ico 0 k, til a δ η V (lo π x) (hi π x) x =
      til a δ η W (lo π x) (hi π x) x + (2*m*(δ*Slp δ W π x) + δ*m^2) := fun x hx => by
    have hx := (Finset.mem_Ico.mp hx).2
    have h1 := lo_le π x
    have h2 := lt_hi hk hx
    have h3 := hi_le hk hx
    have h4 := wid_pos hδ (h1.trans_lt h2)
    have h5 : slp δ V (lo π x) (hi π x) = slp δ W (lo π x) (hi π x) + m := by
      have h6 : V (hi π x) - V (lo π x) =
          W (hi π x) - W (lo π x) + m*wid δ (lo π x) (hi π x) := by
        rw [hV _ h3, hV _ (h1.trans hx.le), wid]; ring
      rw [slp, slp, h6]; field_simp
    have h6 : V x - itp δ V (lo π x) (hi π x) x = W x - itp δ W (lo π x) (hi π x) x := by
      rw [itp, itp, h5, hV _ hx.le, hV _ (h1.trans hx.le)]; unfold wid; ring
    unfold til cst tub Slp
    rw [h5, h6]; ring
  rw [tot, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, slope_total hδ h0 hk]
  simp [tot]

theorem best_drift (hδ : 0 < δ) (hV : ∀ x ≤ k, V x = W x + m*(x*δ)) (a η : ℝ) :
    best (til a δ η V) 0 k = best (til a δ η W) 0 k + (2*m*(W k - W 0) + k*(δ*m^2)) := by
  obtain ⟨π, p1, p2, p3⟩ := exists_best (til a δ η V) (Nat.zero_le k)
  obtain ⟨ρ, r1, r2, r3⟩ := exists_best (til a δ η W) (Nat.zero_le k)
  have h1 := best_le_tot (G := til a δ η W) p1 p2 (Nat.zero_le k)
  have h2 := best_le_tot (G := til a δ η V) r1 r2 (Nat.zero_le k)
  rw [tot_drift hδ hV a η p1 p2] at p3
  rw [tot_drift hδ hV a η r1 r2] at h2
  linarith

theorem til_zero (a δ : ℝ) (W : ℕ → ℝ) : til a δ 0 W = cst δ W := by
  ext i j x; simp [til]

/-- Only the first k increments matter, and a common constant does not. -/
theorem tiltUp_drift (hδ : 0 < δ) {g h : ℕ → ℝ} {c : ℝ} (hg : ∀ i < k, h i = g i + c) :
    tiltUp a η δ k h = tiltUp a η δ k g := by
  have hV : ∀ x ≤ k, path δ h x = path δ g x + (c/√δ)*(x*δ) := fun x hx => by
    have h1 : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
    have h2 := Real.sqrt_pos.mpr hδ
    rw [path, path, Finset.sum_congr rfl fun i hi => hg i ((Finset.mem_range.mp hi).trans_le hx),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    linear_combination (c*x)*h1
  have h1 := best_drift hδ hV a η
  have h2 := best_drift hδ hV a 0
  rw [til_zero, til_zero] at h2
  rw [tiltUp, tiltUp, h1, h2, add_sub_add_right_eq_sub]

theorem tiltUp_const {a η δ : ℝ} (hδ : 0 < δ) (k : ℕ) (g : ℕ → ℝ) (c : ℝ) :
    tiltUp a η δ k (fun i => g i + c) = tiltUp a η δ k g := tiltUp_drift hδ fun _ _ => rfl

theorem tiltUp_congr (hδ : 0 < δ) {g h : ℕ → ℝ} (hg : ∀ i < k, h i = g i) :
    tiltUp a η δ k h = tiltUp a η δ k g :=
  tiltUp_drift (c := 0) hδ fun i hi => by rw [hg i hi, add_zero]

theorem tiltUp_continuous (a η δ : ℝ) (k : ℕ) : Continuous (tiltUp a η δ k) :=
  (((best_til_continuous a δ η 0 k).comp (path_cont δ)).sub
    ((best_cst_continuous δ 0 k).comp (path_cont δ))).div_const η

/-! ### The reflection -/

/-- The vector of the first k increments, continued by zero. -/
def fill (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) (i : ℕ) : ℝ :=
  if h : i < k then y ⟨i, h⟩ else 0

theorem fill_continuous (k : ℕ) : Continuous (fill k) := by
  refine continuous_pi fun i => ?_
  unfold fill
  by_cases h : i < k
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

/-- The mean changes sign, and the deviations from the mean stay. -/
theorem exists_reflect (k : ℕ) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ y i, R y i = y i - 2*((∑ j, y j)/k) := by
  let e : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun _ => 1
  refine ⟨((ℝ ∙ e).reflection).trans (LinearIsometryEquiv.neg ℝ), fun y i => ?_⟩
  have h1 : ‖e‖^2 = k := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e]
  have h2 : inner ℝ e y = ∑ j, y j := by
    rw [PiLp.inner_apply]; simp [e]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
    Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id, h1, h2]
  simp [e]

theorem gaussLaw_vec (k : ℕ) :
    gaussLaw.map (fun g => (WithLp.toLp 2 fun i : Fin k => g i : EuclideanSpace ℝ (Fin k))) =
      stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  rw [← map_pi_eq_stdGaussian, ← gaussLaw_fin,
    Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  rfl

/-- The cut slope is uncorrelated with every odd function ρ of the sum. For the limit of the
covariance ρ is bounded. -/
theorem tiltUp_odd {a η δ M : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hodd : ∀ x, ρ (-x) = -ρ x) :
    ∫ g, min (tiltUp a η δ k g) M * ρ (∑ i ∈ Finset.range k, g i) ∂gaussLaw = 0 := by
  let F (g : ℕ → ℝ) : ℝ := min (tiltUp a η δ k g) M * ρ (∑ i ∈ Finset.range k, g i)
  have hF : Measurable F := by
    have := (tiltUp_continuous a η δ k).measurable
    unfold F; fun_prop
  have hc := (hF.comp (fill_continuous k).measurable).aestronglyMeasurable
    (μ := stdGaussian (EuclideanSpace ℝ (Fin k)))
  have hsum (y : EuclideanSpace ℝ (Fin k)) :
      ∑ i ∈ Finset.range k, fill k y i = ∑ j, y j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [fill]
  have h1 : ∫ g, F g ∂gaussLaw = ∫ y, F (fill k y) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    have h0 : Measurable fun g : ℕ → ℝ =>
        (WithLp.toLp 2 fun i : Fin k => g i : EuclideanSpace ℝ (Fin k)) := by fun_prop
    rw [← gaussLaw_vec] at hc ⊢
    refine Eq.trans ?_ (integral_map h0.aemeasurable hc).symm
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    have h2 : ∀ i < k, fill k (WithLp.toLp 2 fun i : Fin k => g i) i = g i := fun i hi => by
      simp [fill, hi]
    simp only [F, Function.comp]
    rw [tiltUp_congr hδ h2, Finset.sum_congr rfl fun i hi => h2 i (Finset.mem_range.mp hi)]
  obtain ⟨R, hR⟩ := exists_reflect k
  have h2 : ∫ y, F (fill k y) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) =
      ∫ y, F (fill k (R y)) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    rw [← stdGaussian_map R] at hc
    conv_lhs => rw [← stdGaussian_map R]
    exact integral_map R.continuous.aemeasurable hc
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  have h3 (y : EuclideanSpace ℝ (Fin k)) : F (fill k (R y)) = -F (fill k y) := by
    have h4 : ∀ i < k, fill k (R y) i = fill k y i + -(2*((∑ j, y j)/k)) := fun i hi => by
      simp only [fill, hi, dite_true, hR]; ring
    have h5 : ∑ j, R y j = -∑ j, y j := by
      simp only [hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    simp only [F]
    rw [tiltUp_drift hδ h4, hsum, hsum, h5, hodd, mul_neg]
  simp only [h3, integral_neg, ← h1] at h2
  change ∫ g, F g ∂gaussLaw = 0
  linarith

theorem tiltUp_sum {a η δ M : ℝ} (_ha : 0 < a) (_hη : 0 < η) (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    ∫ g, min (tiltUp a η δ k g) M * ∑ i ∈ Finset.range k, g i ∂gaussLaw = 0 :=
  tiltUp_odd (ρ := id) hδ hk measurable_id fun _ => rfl

end OracleCount.CLT
