module

public import TameBins.CriticalWindowCut
import Mathlib.Tactic

/-!
# Block D: bounds on [0,1] that hold for all densities close to `φ` in C¹

`win_of_unit`: a window whose scaled density is `Smooth01` is a `Win`. `unit_bounds`: for densities
close to `φ` in C¹, the rate integral is bounded below, and the energy and the integral of the square
are bounded above. `ends_bound`: such densities are far from the constants near both ends.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.CritD
open OracleCount OracleCount.LineCount

variable {f φ g : ℝ → ℝ} {u w q σ d : ℝ}

theorem unitFun_back (hw : 0 < w) (hq : 0 < q) (y : ℝ) :
    f y = q/w * unitFun f u w q ((y-u)/w) := by
  unfold unitFun
  rw [show u + w*((y-u)/w) = y by field_simp; ring]
  field_simp

/-- A window whose scaled density is smooth. -/
theorem win_of_unit (hf : Density f) (hw : 0 < w) (hq : 0 < q) (hm : (∫ x in u..u+w, f x) = q)
    (hs : Smooth01 (unitFun f u w q)) : Win f u w q := by
  have hle : u ≤ u+w := by linarith
  have hmaps : MapsTo (fun y => (y-u)/w) (Icc u (u+w)) (Icc 0 1) := fun y hy =>
    ⟨div_nonneg (by linarith [hy.1]) hw.le, (div_le_one hw).2 (by linarith [hy.2])⟩
  have hc : ContDiffOn ℝ 1 f (Icc u (u+w)) := by
    have h1 : ContDiffOn ℝ 1 (fun y => q/w * unitFun f u w q ((y-u)/w)) (Icc u (u+w)) :=
      contDiffOn_const.mul (hs.smooth.comp
        ((contDiff_id.sub contDiff_const).div_const w).contDiffOn hmaps)
    exact h1.congr fun y _ => unitFun_back hw hq y
  refine ⟨hw, hq, fun x _ => hf.nonneg x, ?_, ?_, hm⟩
  · exact ContDiffOn.absolutelyContinuousOnInterval (by rw [uIcc_of_le hle]; exact hc)
  · have hd := hc.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
    have h1 : IntervalIntegrable (fun x => derivWithin f (Icc u (u+w)) x ^ 2) volume u (u+w) :=
      (hd.pow 2).intervalIntegrable_of_Icc hle
    refine h1.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have h2 : ∀ᵐ x : ℝ, x ≠ u+w := by simp [ae_iff, measure_singleton]
    filter_upwards [h2] with x hx hx'
    rw [uIoc_of_le hle] at hx'
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 (lt_of_le_of_ne hx'.2 hx))]

theorem deriv_le_within {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |deriv g x| ≤ |derivWithin g (Icc 0 1) x| := by
  by_cases hd : DifferentiableAt ℝ g x
  · rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact abs_nonneg _

theorem smooth_cont_deriv (hφ : Smooth01 φ) : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
  hφ.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- Bounds for `φ` and `φ'` on [0,1]. -/
theorem smooth_bounds (hφ : Smooth01 φ) : ∃ m m' A A' : ℝ, 0 < m ∧ 0 < m' ∧ ∀ x ∈ Icc (0:ℝ) 1,
    m ≤ φ x ∧ φ x ≤ A ∧ m' ≤ |derivWithin φ (Icc 0 1) x| ∧ |derivWithin φ (Icc 0 1) x| ≤ A' := by
  have cφ := hφ.smooth.continuousOn
  have cd := continuous_abs.comp_continuousOn (smooth_cont_deriv hφ)
  have hne : (Icc (0:ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  obtain ⟨x₀, hx₀, h0⟩ := isCompact_Icc.exists_isMinOn hne cφ
  obtain ⟨x₁, hx₁, h1⟩ := isCompact_Icc.exists_isMinOn hne cd
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cφ
  obtain ⟨A', hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn cd
  refine ⟨φ x₀, |derivWithin φ (Icc 0 1) x₁|, A, A', hφ.pos x₀ hx₀,
    abs_pos.2 (hφ.slope x₁ hx₁), fun x hx => ⟨h0 hx, ?_, h1 hx, ?_⟩⟩
  · exact (le_abs_self _).trans (hA x hx)
  · have := hA' x hx
    simp only [Function.comp, Real.norm_eq_abs, abs_abs] at this
    exact this

/-- Bounds for all densities close to `φ` in C¹. -/
theorem unit_bounds (hφ : Smooth01 φ) : ∃ σ₀ c₀ F₀ L : ℝ, 0 < σ₀ ∧ 0 < c₀ ∧ ∀ g σ, Smooth01 g →
    C1Near φ g σ → σ ≤ σ₀ → c₀ ≤ (∫ x in (0:ℝ)..1, rate g x) ∧
      (∫ x in (0:ℝ)..1, g x ^ 2) ≤ F₀ ∧ (∫ x in (0:ℝ)..1, deriv g x ^ 2) ≤ L := by
  obtain ⟨m, m', A, A', hm, hm', hb⟩ := smooth_bounds hφ
  refine ⟨min 1 (min m m'/2), (m/2*(m'/2))^(1/3:ℝ), (A+1)^2, (A'+1)^2, by positivity,
    by positivity, fun g σ hg hσ hσ0 => ?_⟩
  have s1 : σ ≤ 1 := hσ0.trans (min_le_left _ _)
  have s2 : σ ≤ m/2 := hσ0.trans ((min_le_right _ _).trans (by linarith [min_le_left m m']))
  have s3 : σ ≤ m'/2 := hσ0.trans ((min_le_right _ _).trans (by linarith [min_le_right m m']))
  have hpt (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : m/2 ≤ g x ∧ g x ≤ A+1 ∧
      m'/2 ≤ |derivWithin g (Icc 0 1) x| ∧ |derivWithin g (Icc 0 1) x| ≤ A'+1 := by
    obtain ⟨b1, b2, b3, b4⟩ := hb x hx
    obtain ⟨c1, c2⟩ := hσ x hx
    rw [abs_le] at c1
    have c3 := abs_sub_abs_le_abs_sub (derivWithin g (Icc 0 1) x) (derivWithin φ (Icc 0 1) x)
    have c4 := abs_sub_abs_le_abs_sub (derivWithin φ (Icc 0 1) x) (derivWithin g (Icc 0 1) x)
    rw [abs_sub_comm] at c4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have cg := hg.smooth.continuousOn
  have cd := smooth_cont_deriv hg
  refine ⟨?_, ?_, ?_⟩
  · let r : ℝ → ℝ := fun x => (g x * |derivWithin g (Icc 0 1) x|)^(1/3:ℝ)
    have hr : ContinuousOn r (Icc 0 1) :=
      (cg.mul (continuous_abs.comp_continuousOn cd)).rpow_const fun _ _ => Or.inr (by norm_num)
    have e1 : (∫ x in (0:ℝ)..1, rate g x) = ∫ x in (0:ℝ)..1, r x := by
      refine intervalIntegral.integral_congr_ae ?_
      have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [h2] with x hx hx'
      rw [uIoc_of_le zero_le_one] at hx'
      simp only [rate, r]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 (lt_of_le_of_ne hx'.2 hx))]
    rw [e1]
    have h3 := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hr.intervalIntegrable_of_Icc zero_le_one) (μ := volume) (f := fun _ => (m/2*(m'/2))^(1/3:ℝ)) fun x hx => by
        obtain ⟨p1, -, p3, -⟩ := hpt x hx
        exact Real.rpow_le_rpow (by positivity) (mul_le_mul p1 p3 (by positivity)
          (by linarith)) (by norm_num)
    simpa using h3
  · have h3 := intervalIntegral.integral_mono_on zero_le_one
      ((cg.pow 2).intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const
      (μ := volume) (g := fun _ => (A+1)^2) fun x hx => by
        obtain ⟨p1, p2, -, -⟩ := hpt x hx
        exact pow_le_pow_left₀ (by linarith) p2 2
    simpa using h3
  · have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun x => deriv g x ^ 2) (C := (A'+1)^2) fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        obtain ⟨-, -, -, p4⟩ := hpt x (Ioc_subset_Icc_self hx)
        have p5 := deriv_le_within (g := g) (Ioc_subset_Icc_self hx)
        rw [Real.norm_eq_abs, abs_pow, sq_abs]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (p5.trans p4) 2
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h3
    exact (le_abs_self _).trans h3

/-- Densities close to `φ` are far from the constants on [0,d] and on [1-d,1]. -/
theorem ends_bound (hφ : Smooth01 φ) (hd : 0 < d) (hd1 : d ≤ 1) : ∃ ρ σ₁ : ℝ, 0 < ρ ∧ 0 < σ₁ ∧
    ∀ g σ, Smooth01 g → C1Near φ g σ → σ ≤ σ₁ → ∀ c : ℝ,
      ρ ≤ (∫ x in (0:ℝ)..d, (c - ext g x)^2) ∧ ρ ≤ ∫ x in (1-d)..1, (c - ext g x)^2 := by
  have hslope (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : deriv φ x ≠ 0 := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hφ.slope x (Ioo_subset_Icc_self hx)
  have hcφ := hφ.h1.dens.cont
  obtain ⟨ρ₁, hρ₁, h1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, ρ ≤ ∫ x in (0:ℝ)..d, (c - ext φ x)^2 := by
    refine nonconst_pos hcφ hd ?_
    obtain ⟨x, hx, hne⟩ := TameBins.not_const hd
      (fun x hx => hslope x ⟨hx.1, hx.2.trans_le hd1⟩) (φ 0)
    refine ⟨x, hx, 0, ⟨le_rfl, hd.le⟩, ?_⟩
    rw [ext_eq ⟨hx.1, hx.2.trans hd1⟩, ext_eq ⟨le_rfl, zero_le_one⟩]
    exact hne
  obtain ⟨ρ₂, hρ₂, h2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, ρ ≤ ∫ x in (1-d)..1, (c - ext φ x)^2 := by
    refine nonconst_pos hcφ (by linarith) ?_
    obtain ⟨x, hx, hne⟩ := TameBins.not_const (f := φ) (show 1-d < 1 by linarith)
      (fun x hx => hslope x ⟨by linarith [hx.1], hx.2⟩) (φ 1)
    refine ⟨x, hx, 1, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [ext_eq ⟨by linarith [hx.1], hx.2⟩, ext_eq ⟨zero_le_one, le_rfl⟩]
    exact hne
  refine ⟨min ρ₁ ρ₂/4, min 1 (min ρ₁ ρ₂/4), by positivity, by positivity,
    fun g σ hg hσ hσ1 c => ?_⟩
  have s1 : σ^2 ≤ min ρ₁ ρ₂/4 := by
    have s0 : 0 ≤ σ := (abs_nonneg _).trans (hσ 0 ⟨le_rfl, zero_le_one⟩).1
    have t1 : σ ≤ 1 := hσ1.trans (min_le_left _ _)
    have t2 : σ ≤ min ρ₁ ρ₂/4 := hσ1.trans (min_le_right _ _)
    nlinarith
  have hcg := hg.h1.dens.cont
  have hpt (x : ℝ) : (c - ext φ x)^2 ≤ 2*(c - ext g x)^2 + 2*σ^2 := by
    have t1 : |ext g x - ext φ x| ≤ σ := (hσ _ (clip_mem x)).1
    have t2 : (ext g x - ext φ x)^2 ≤ σ^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
    nlinarith [sq_nonneg (c - ext g x - (ext g x - ext φ x))]
  have key {a b : ℝ} (hab : a ≤ b) (hba : b - a = d) :
      (∫ x in a..b, (c - ext φ x)^2) ≤ 2*(∫ x in a..b, (c - ext g x)^2) + 2*σ^2*d := by
    have i1 : IntervalIntegrable (fun x => (c - ext g x)^2) volume a b :=
      ((continuous_const.sub hcg).pow 2).intervalIntegrable _ _
    have t : (∫ x in a..b, (c - ext φ x)^2) ≤ ∫ x in a..b, (2*(c - ext g x)^2 + 2*σ^2) :=
      intervalIntegral.integral_mono_on hab
      (((continuous_const.sub hcφ).pow 2).intervalIntegrable _ _)
      ((i1.const_mul 2).add intervalIntegrable_const) fun x _ => hpt x
    rw [intervalIntegral.integral_add (i1.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hba,
      smul_eq_mul] at t
    linarith
  have k1 := key hd.le (by ring)
  have k2 := key (show 1-d ≤ 1 by linarith) (by ring)
  have m1 := min_le_left ρ₁ ρ₂
  have m2 := min_le_right ρ₁ ρ₂
  have s2 : σ^2*d ≤ σ^2 := mul_le_of_le_one_right (sq_nonneg _) hd1
  constructor <;> nlinarith [h1 c, h2 c]

end TameBins.Profile.Tails.CritD
