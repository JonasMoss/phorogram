module

public import TameBins.CriticalUnit
import Mathlib.Tactic

/-!
# Constants for all densities close to a smooth one

For g close to φ in C¹[0,1] the bounds of g and g', the division of [0,1] into intervals on which
g' is nearly constant, and the rate integral depend on φ only.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount.Unif
open GeneralPilot SharpRisk SharpCount
variable {φ g : ℝ → ℝ} {σ σ' : ℝ}

/-- Bounds for g, and monotone with slope at least c. -/
structure Nice (g : ℝ → ℝ) (lo hi c : ℝ) : Prop where
  lower : ∀ x ∈ Icc (0:ℝ) 1, lo ≤ g x
  upper : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ hi
  slope : ∀ x ∈ Ioo (0:ℝ) 1, |deriv g x| ≤ hi
  steep : (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → c*(y-x) ≤ g y - g x) ∨
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → c*(y-x) ≤ g x - g y

theorem near_mono (h : C1Near φ g σ) (hσ : σ ≤ σ') : C1Near φ g σ' := fun x hx =>
  ⟨(h x hx).1.trans hσ, (h x hx).2.trans hσ⟩

theorem deriv_in (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv g x = derivWithin g (Icc 0 1) x :=
  (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm

theorem slope_cont (h : Smooth01 g) : ContinuousOn (derivWithin g (Icc 0 1)) (Icc 0 1) :=
  h.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- A slope of at least c gives increments of at least c(y-x). -/
theorem steep_of {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hd : DifferentiableOn ℝ g (Icc 0 1)) {c : ℝ} (h : ∀ x ∈ Ioo (0:ℝ) 1, c ≤ deriv g x) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → c*(y-x) ≤ g y - g x := by
  refine (convex_Icc 0 1).mul_sub_le_image_sub_of_le_deriv hg ?_ fun x hx => ?_
  · rw [interior_Icc]; exact hd.mono Ioo_subset_Icc_self
  · rw [interior_Icc] at hx; exact h x hx

/-- A derivative without zeros has one sign. -/
theorem one_sign (h : Smooth01 φ) : (∀ x ∈ Icc (0:ℝ) 1, 0 < derivWithin φ (Icc 0 1) x) ∨
    ∀ x ∈ Icc (0:ℝ) 1, derivWithin φ (Icc 0 1) x < 0 := by
  by_contra! hc
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hc
  obtain ⟨z, hz, hz0⟩ := isPreconnected_Icc.intermediate_value hx hy (slope_cont h) ⟨hx0, hy0⟩
  exact h.slope z hz hz0

/-- The constants of φ serve all densities close to φ. The slopes a are those at the
left ends of the m equal intervals. -/
theorem exists_nice (h : Smooth01 φ) : ∃ lo hi c σ : ℝ, 0 < lo ∧ 1 ≤ hi ∧ 0 < c ∧ 0 < σ ∧
    ∃ (m : ℕ) (a : ℝ → ℝ), 0 < m ∧ (∀ j < m, c ≤ |a (j/m)|) ∧
    ∀ g, Smooth01 g → C1Near φ g σ → Nice g lo hi c ∧ ∀ j < m, ∀ z ∈ Ioo (0:ℝ) 1,
      z ∈ Icc ((j:ℝ)/m) ((j+1)/m) → |deriv g z - a (j/m)| ≤ |a (j/m)|/4 := by
  have hne : (Icc (0:ℝ) 1).Nonempty := ⟨0, by simp⟩
  have hφ := h.smooth.continuousOn
  have hφ' := slope_cont h
  set s := derivWithin φ (Icc 0 1) with hs
  obtain ⟨x₀, hx₀, h₀⟩ := isCompact_Icc.exists_isMinOn hne hφ
  obtain ⟨x₁, hx₁, h₁⟩ := isCompact_Icc.exists_isMinOn hne hφ'.abs
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  obtain ⟨A', hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'
  have h₀ : ∀ x ∈ Icc (0:ℝ) 1, φ x₀ ≤ φ x := fun x hx => h₀ hx
  have h₁ : ∀ x ∈ Icc (0:ℝ) 1, |s x₁| ≤ |s x| := fun x hx => h₁ hx
  have p₀ : 0 < φ x₀ := h.pos x₀ hx₀
  have p₁ : 0 < |s x₁| := abs_pos.mpr (h.slope x₁ hx₁)
  set b := |s x₁|
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ') (b/16) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  refine ⟨φ x₀/2, max 1 (max (A+1) (A'+1)), b/2, min 1 (min (φ x₀/2) (b/16)), by positivity,
    le_max_left _ _, by positivity, by positivity, m+1, s, by omega,
    fun j hj => ?_, fun g hg hn => ?_⟩
  · have := h₁ (j/(m+1:ℕ)) ⟨by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast hj.le⟩
    linarith
  have n1 := near_mono hn (min_le_left _ _)
  have n2 := near_mono hn ((min_le_right _ _).trans (min_le_left _ _))
  have n3 := near_mono hn ((min_le_right _ _).trans (min_le_right _ _))
  have hgd := hg.smooth.differentiableOn one_ne_zero
  have m1 := le_max_right (1:ℝ) (max (A+1) (A'+1))
  have m2 := (le_max_left (A+1) (A'+1)).trans m1
  have m3 := (le_max_right (A+1) (A'+1)).trans m1
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩, fun j hj z hz hzj => ?_⟩
  · linarith [(abs_le.mp (n2 x hx).1).1, h₀ x hx]
  · linarith [(abs_le.mp (n1 x hx).1).2, (abs_le.mp (hA x hx)).2]
  · have hx' := Ioo_subset_Icc_self hx
    have k1 := abs_le.mp (n1 x hx').2
    have k2 := abs_le.mp (hA' x hx')
    rw [deriv_in g hx, abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · rcases one_sign h with hp | hp
    · refine .inl (steep_of hg.smooth.continuousOn hgd fun x hx => ?_)
      have hx' := Ioo_subset_Icc_self hx
      have k1 := h₁ x hx'
      rw [abs_of_pos (hp x hx')] at k1
      rw [deriv_in g hx]
      linarith [(abs_le.mp (n3 x hx').2).1]
    · refine .inr fun x hx y hy hxy => ?_
      have := steep_of (c := b/2) hg.smooth.continuousOn.neg hgd.neg (fun x hx => by
        have hx' := Ioo_subset_Icc_self hx
        have k1 := h₁ x hx'
        rw [abs_of_neg (hp x hx')] at k1
        rw [deriv.neg, deriv_in g hx]
        linarith [(abs_le.mp (n3 x hx').2).2]) x hx y hy hxy
      simp only [Pi.neg_apply] at this
      linarith
  · have hz' := Ioo_subset_Icc_self hz
    have hj' : (j:ℝ)/(m+1:ℕ) ∈ Icc (0:ℝ) 1 := ⟨by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast hj.le⟩
    have k1 := hu z hz' _ hj' (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hzj.1])]
      have h2 := hzj.2
      rw [add_div] at h2
      push_cast at h2 hm ⊢
      linarith)
    have k2 := (n3 z hz').2
    have k3 := h₁ _ hj'
    rw [Real.dist_eq] at k1
    rw [deriv_in g hz]
    calc _ ≤ |derivWithin g (Icc 0 1) z - s z| + |s z - s (j/(m+1:ℕ))| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

/-! ### The rate -/

theorem rate_int (h : H1Density g) : IntervalIntegrable (rate g) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (countRate_int h)

theorem rate_nonneg (h : H1Density g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ rate g x :=
  Real.rpow_nonneg (mul_nonneg (h.nonneg x hx) (abs_nonneg _)) _

/-- The rate integrals of close densities are close. -/
theorem rate_close (h : Smooth01 φ) {θ : ℝ} (hθ : 0 < θ) : ∃ σ : ℝ, 0 < σ ∧
    ∀ g, Smooth01 g → C1Near φ g σ →
      |(∫ x in (0:ℝ)..1, rate g x) - ∫ x in (0:ℝ)..1, rate φ x| ≤ θ := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn h.smooth.continuousOn
  obtain ⟨A', hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn (slope_cont h)
  let F : ℝ × ℝ → ℝ := fun p => (p.1*|p.2|)^(1/3:ℝ)
  have hF : Continuous F := (continuous_fst.mul continuous_snd.abs).rpow_const
    fun _ => .inr (by norm_num)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(A+1)) (b := A+1)).prod (isCompact_Icc (a := -(A'+1)) (b := A'+1))
      |>.uniformContinuousOn_of_continuous hF.continuousOn) θ hθ
  refine ⟨min 1 (η/2), by positivity, fun g hg hn => ?_⟩
  rw [← intervalIntegral.integral_sub (rate_int hg.h1) (rate_int h.h1), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := θ) ?_).trans (by simp)
  have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h2] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  have hx0 : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, hx.2.lt_of_ne hx1⟩
  have hx' := Ioo_subset_Icc_self hx0
  have n1 := near_mono hn (min_le_left _ _) x hx'
  have n2 := near_mono hn (min_le_right _ _) x hx'
  have k1 := abs_le.mp n1.1
  have k2 := abs_le.mp n1.2
  have k3 := abs_le.mp (hA x hx')
  have k4 := abs_le.mp (hA' x hx')
  have := hu (g x, derivWithin g (Icc 0 1) x)
    ⟨⟨by linarith [k1.1, k3.1], by linarith [k1.2, k3.2]⟩,
      ⟨by linarith [k2.1, k4.1], by linarith [k2.2, k4.2]⟩⟩ (φ x, derivWithin φ (Icc 0 1) x)
    ⟨⟨by linarith [k3.1], by linarith [k3.2]⟩, ⟨by linarith [k4.1], by linarith [k4.2]⟩⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by linarith [n2.1]) (by linarith [n2.2]))
  rw [Real.dist_eq] at this
  rw [Real.norm_eq_abs, rate, rate, deriv_in g hx0, deriv_in φ hx0]
  exact this.le

/-- Most of the rate integral lies away from the ends. -/
theorem rate_middle (h : Smooth01 φ) {θ : ℝ} (hθ : 0 < θ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧
    (∫ x in (0:ℝ)..1, rate φ x) ≤ (∫ x in (2*d)..(1-2*d), rate φ x) + θ := by
  have hc : ContinuousOn (fun t => ∫ x in (0:ℝ)..t, rate φ x) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' (rate_int h.h1) left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (θ/2) (by positivity)
  let d := min (1/8) (η/4)
  have hd : 0 < d := by positivity
  have hd1 : d ≤ 1/8 := min_le_left _ _
  have hd2 : d ≤ η/4 := min_le_right _ _
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have m2 : 2*d ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : 1-2*d ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have k1 := hu _ m2 _ m0 (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have k2 := hu _ m1 _ m3 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq] at k1 k2
  have hi {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : IntervalIntegrable (rate φ) volume 0 t :=
    (rate_int h.h1).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)
  have k3 := intervalIntegral.integral_interval_sub_left (hi m3) (hi m2)
  refine ⟨d, hd, hd1, ?_⟩
  rw [intervalIntegral.integral_same, sub_zero] at k1
  linarith [(abs_lt.mp k1).2, (abs_lt.mp k2).2]

end OracleCount.LineCount.Unif
