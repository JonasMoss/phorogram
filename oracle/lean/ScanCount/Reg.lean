import CountCurve.Row
import FewKnots.Basic
import Mathlib.Tactic

/-! # Densities with a continuous slope, and the squared bias of short bins -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk

/-- f is a density on [0,1] with slope g. Its least value is at least c > 0, its largest value
is F, and |g| is at most K. -/
structure Reg (f g : ℝ → ℝ) (c F K : ℝ) : Prop where
  dens : Dens f g
  c_pos : 0 < c
  low : ∀ x ∈ Icc (0:ℝ) 1, c ≤ f x
  high : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F
  top : ∃ x ∈ Icc (0:ℝ) 1, f x = F
  K_pos : 0 < K
  slope : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ K
  osc : ContinuousOn g (Icc 0 1)
  moves : ∃ x ∈ Icc (0:ℝ) 1, g x ≠ 0

variable {f g : ℝ → ℝ} {c F K : ℝ}

/-- Every positive C¹ density that is not constant. -/
theorem exists_reg {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ g c F K, Reg (ext f) g c F K := by
  have hc := h.smooth
  have hd : DifferentiableOn ℝ f (Icc 0 1) := hc.differentiableOn (by norm_num)
  have hc' : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let g := (Icc (0:ℝ) 1).indicator (derivWithin f (Icc 0 1))
  have hg0 : ∀ x ∈ Icc (0:ℝ) 1, g x = derivWithin f (Icc 0 1) x := fun x hx => indicator_of_mem hx _
  have hgc : ContinuousOn g (Icc 0 1) := hc'.congr hg0
  have hD := h.h1.dens
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), (Ioc (0:ℝ) 1).indicator (deriv f) x = g x := by
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 ∧ x ≠ 1 :=
      (Measure.ae_ne volume 0).and (Measure.ae_ne volume 1)
    filter_upwards [h0] with x ⟨h0, h1⟩
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
      rw [indicator_of_mem (Ioo_subset_Ioc_self hx'), hg0 x hx,
        derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2)]
    · rw [indicator_of_notMem fun h' => hx (Ioc_subset_Icc_self h')]
      exact (indicator_of_notMem hx _).symm
  have hD' : Dens (ext f) g := by
    refine ⟨hD.cont, hD.nonneg, fun a b => (hD.int a b).congr_ae (ae_restrict_of_ae hae),
      fun a b => (hD.sq a b).congr_ae (ae_restrict_of_ae (hae.mono fun x hx => by simp only [hx])),
      fun a b => ?_, hD.mass⟩
    rw [hD.ftc]
    exact intervalIntegral.integral_congr_ae (hae.mono fun x hx _ => hx)
  obtain ⟨a, ha, ha2⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ (hD.cont.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨b, hb, hb2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ (hD.cont.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  obtain ⟨A, B, s, hm⟩ := CountCurve.exists_moves h hne
  refine ⟨g, ext f a, ext f b, |K|+1, hD', by rw [ext_eq ha]; exact h.pos a ha,
    fun x hx => isMinOn_iff.mp ha2 x hx, fun x hx => isMaxOn_iff.mp hb2 x hx, ⟨b, hb, rfl⟩, by positivity,
    fun x hx => by linarith [hK x hx, le_abs_self K, Real.norm_eq_abs (g x)], hgc, ?_⟩
  by_contra! h0
  have h1 := hD'.ftc A B
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => ?_] at h1
  · have h2 := hm.rate B ⟨hm.lt.le, le_rfl⟩ A ⟨le_rfl, hm.lt.le⟩
    have h3 : 0 < s*|B-A| := mul_pos hm.pos (abs_pos.mpr (by linarith [hm.lt]))
    rw [h1] at h2
    simp at h2
    linarith
  · rw [uIcc_of_le hm.lt.le] at hx
    exact h0 x ⟨hm.left.trans hx.1, hx.2.trans hm.right⟩

theorem Reg.F_pos (h : Reg f g c F K) : 0 < F :=
  h.c_pos.trans_le ((h.low 0 (by simp)).trans (h.high 0 (by simp)))

theorem Reg.unif (h : Reg f g c F K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ ρ → |g x - g y| ≤ ε := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.osc) ε hε
  refine ⟨ρ/2, by positivity, fun x hx y hy hxy => ?_⟩
  have := h1 x hx y hy (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at this; exact this.le

theorem Reg.lip (h : Reg f g c F K) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |f x - f y| ≤ K*|x-y| := by
  rw [h.dens.ftc y x]
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun t ht => ?_
  rw [Real.norm_eq_abs]
  exact h.slope t ((uIcc_subset_Icc hy hx) (uIoc_subset_uIcc ht))

/-- The average of φ on a bin. -/
def avg (φ : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := (prim φ e.2 - prim φ e.1)/(e.2-e.1)

theorem avg_exists {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ} (h : a < b) :
    ∃ y ∈ Icc a b, avg φ (a, b) = φ y := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (prim φ) φ h (prim_cont hφ).continuousOn
    fun y _ => prim_deriv hφ y
  exact ⟨c, Ioo_subset_Icc_self hc, he.symm⟩

/-- The squared bias of a short bin is that of a line. -/
theorem Reg.bias_near (h : Reg f g c F K) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ a b, 0 ≤ a → a < b → b ≤ 1 → b - a ≤ ρ → ∀ x ∈ Icc a b,
      |SharpRisk.bias f a b - g x^2*(b-a)^3/12| ≤ η*(b-a)^3 := by
  have hK := h.K_pos
  obtain ⟨ϑ, h0, h1⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ 4*K*ϑ + 4*ϑ^2 ≤ η := by
    refine ⟨min 1 (η/(4*K+4)), by positivity, ?_⟩
    have h2 := min_le_left 1 (η/(4*K+4))
    have h3 := mul_le_mul_of_nonneg_left (min_le_right 1 (η/(4*K+4)))
      (by positivity : 0 ≤ 4*K+4)
    rw [mul_div_cancel₀ _ (by positivity)] at h3
    have h4 : 0 < min 1 (η/(4*K+4)) := by positivity
    nlinarith
  obtain ⟨ρ, hρ, h2⟩ := h.unif h0
  refine ⟨ρ, hρ, fun a b ha hab hb hw x hx => ?_⟩
  have hw0 := sub_pos.2 hab
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨ha.trans hx.1, hx.2.trans hb⟩
  have h3 : ∀ y ∈ Icc a b, |f y - ((f x - g x*x) + g x*y)| ≤ ϑ*(b-a) := fun y hy => by
    have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨ha.trans hy.1, hy.2.trans hb⟩
    have e : f y - ((f x - g x*x) + g x*y) = ∫ t in x..y, (g t - g x) := by
      rw [intervalIntegral.integral_sub (h.dens.int _ _) intervalIntegrable_const, ← h.dens.ftc]
      simp; ring
    rw [e]
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := ϑ)
      (f := fun t => g t - g x) fun t ht => by
        have ht' : t ∈ Icc a b := (uIcc_subset_Icc hx hy) (uIoc_subset_uIcc ht)
        rw [Real.norm_eq_abs]
        exact h2 t ⟨ha.trans ht'.1, ht'.2.trans hb⟩ x hx1
          ((abs_le.mpr ⟨by linarith [ht'.1, hx.2], by linarith [ht'.2, hx.1]⟩ : |t-x| ≤ b-a).trans hw)
    rw [Real.norm_eq_abs] at h5
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ h0.le)
    exact abs_le.mpr ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
  refine (SharpRisk.bias_near h.dens.cont hab h3).trans ?_
  have h6 := h.slope x hx1
  have h5 : (b-a) * (2*|g x| * (b-a)*(2*(ϑ*(b-a))) + (2*(ϑ*(b-a)))^2) =
      (4*|g x| * ϑ + 4*ϑ^2) * (b-a)^3 := by ring
  rw [h5]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h1) (pow_pos hw0 3).le
  gcongr

end OracleCount.ScanCount
