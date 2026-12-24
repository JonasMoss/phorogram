module

public import PhiFinite.ConstDensity
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Tactic

/-! # The constant in terms of ζ(1/2)

(1-2·2^(-s)) ζ(s) = Σ ((2j+1)^(-s) - (2j+2)^(-s)) for Re s > 1. The right side is analytic for
Re s > 1/4, so the identity holds at s = 1/2. This gives γ₂ = (1-√2) ζ(1/2)/√(2π). -/

open MeasureTheory Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite

/-- One pair of the alternating series. -/
def etaTerm (j : ℕ) (s : ℂ) : ℂ := ((2*j+1 : ℝ) : ℂ)^(-s) - ((2*j+2 : ℝ) : ℂ)^(-s)

/-- A convex region that contains 1/2 and points with Re s > 1, but not 1. -/
def etaSet : Set ℂ := {s | 1/4 < s.re} ∩ ({s | s.re - 1 < s.im} ∩ Metric.ball 0 4)

theorem etaSet_open : IsOpen etaSet :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (Complex.continuous_re.sub continuous_const) Complex.continuous_im).inter
      Metric.isOpen_ball)

theorem etaSet_convex : Convex ℝ etaSet := by
  refine Convex.inter ?_ (Convex.inter ?_ (convex_ball 0 4))
  · intro z hz w hw a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at *
    have h1 : a = 1 - b := by linarith
    subst h1
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
  · intro z hz w hw a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] at *
    have h1 : a = 1 - b := by linarith
    subst h1
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith

theorem etaTerm_le (j : ℕ) {s : ℂ} (hs : s ∈ etaSet) :
    ‖etaTerm j s‖ ≤ 4 * (2*(j:ℝ)+1)^(-(5/4) : ℝ) := by
  obtain ⟨h1, -, h2⟩ := hs
  rw [mem_ball_zero_iff] at h2
  have h1 : 1/4 < s.re := h1
  have ha : (1:ℝ) ≤ 2*j+1 := by
    have : (0:ℝ) ≤ j := j.cast_nonneg
    linarith
  have hd : ∀ t ∈ Icc (2*(j:ℝ)+1) (2*j+2), HasDerivWithinAt (fun t : ℝ => (t:ℂ)^(-s))
      (-s * (t:ℂ)^(-s-1)) (Icc (2*(j:ℝ)+1) (2*j+2)) t := fun t ht => by
    have h3 : (t:ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 (by linarith [ht.1])
    have h4 := ((hasDerivAt_id (t:ℂ)).cpow_const (c := -s) h3).comp_ofReal
    simpa using h4.hasDerivWithinAt
  have hb : ∀ t ∈ Icc (2*(j:ℝ)+1) (2*j+2), ‖-s * (t:ℂ)^(-s-1)‖ ≤
      4 * (2*(j:ℝ)+1)^(-(5/4) : ℝ) := fun t ht => by
    have h3 : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos h3]
    refine mul_le_mul h2.le ?_ (by positivity) (by norm_num)
    calc t^((-s-1).re) ≤ t^(-(5/4) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by simp; linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by norm_num)
  have h5 := (convex_Icc (2*(j:ℝ)+1) (2*j+2)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (right_mem_Icc.2 (by linarith)) (left_mem_Icc.2 (by linarith))
  rw [etaTerm]
  refine h5.trans (le_of_eq ?_)
  rw [show 2*(j:ℝ)+1 - (2*j+2) = -1 by ring]; simp

theorem etaBound_summable : Summable fun j : ℕ => 4 * (2*(j:ℝ)+1)^(-(5/4) : ℝ) := by
  refine Summable.mul_left _ ?_
  have h1 : Summable fun n : ℕ => (n:ℝ)^(-(5/4) : ℝ) := Real.summable_nat_rpow.2 (by norm_num)
  have h2 := h1.comp_injective (i := fun j : ℕ => 2*j+1) fun a b h => by simpa using h
  refine h2.congr fun j => ?_
  simp

theorem eta_diff : DifferentiableOn ℂ (fun s => ∑' j, etaTerm j s) etaSet := by
  refine Complex.differentiableOn_tsum_of_summable_norm etaBound_summable (fun j => ?_)
    etaSet_open fun j s hs => etaTerm_le j hs
  have h (a : ℝ) (ha : 0 < a) : Differentiable ℂ fun s : ℂ => (a:ℂ)^(-s) :=
    differentiable_neg.const_cpow (.inl (by exact_mod_cast ha.ne'))
  exact ((h _ (by positivity)).sub (h _ (by positivity))).differentiableOn

/-- The identity where the series of ζ converges. -/
theorem eta_right {s : ℂ} (hs : 1 < s.re) :
    ∑' j, etaTerm j s = (1 - 2 * (2:ℂ)^(-s)) * riemannZeta s := by
  have h0 := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  let f : ℕ → ℂ := fun n => ((n + 1 : ℝ) : ℂ)^(-s)
  have e0 : riemannZeta s = ∑' n, f n := by
    rw [h0]; congr 1; ext n; simp [f, Complex.cpow_neg]
  have hf : Summable f := by
    have h1 := (Complex.summable_one_div_nat_cpow.2 hs).comp_injective (add_left_injective 1)
    refine h1.congr fun n => ?_
    simp [f, Complex.cpow_neg]
  have h1 : Summable fun j : ℕ => f (2*j) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have h2 : Summable fun j : ℕ => f (2*j+1) := hf.comp_injective fun a b h => by simpa using h
  have e1 (j : ℕ) : f (2*j+1) = (2:ℂ)^(-s) * f j := by
    have : ((2*j+1 : ℕ) : ℝ) + 1 = 2 * ((j:ℝ)+1) := by push_cast; ring
    simp only [f]
    rw [this, Complex.ofReal_mul, Complex.ofReal_mul_cpow zero_le_two]
    norm_num
  have e2 (j : ℕ) : etaTerm j s = f (2*j) - f (2*j+1) := by
    have : ((2*j+1 : ℕ) : ℝ) + 1 = 2*j+2 := by push_cast; ring
    simp only [f, etaTerm]
    rw [this]; push_cast; rfl
  have e3 := tsum_even_add_odd h1 h2
  have e4 : ∑' j, f (2*j+1) = (2:ℂ)^(-s) * riemannZeta s := by
    simp only [e1]; rw [tsum_mul_left, ← e0]
  simp only [e2]
  rw [h1.tsum_sub h2]
  rw [← e0] at e3
  linear_combination e3 - 2 * e4

/-- The identity at 1/2, by analytic continuation. -/
theorem eta_half : ∑' j, etaTerm j (1/2) = (1 - 2 * (2:ℂ)^(-(1/2) : ℂ)) * riemannZeta (1/2) := by
  have hz : DifferentiableOn ℂ (fun s => (1 - 2 * (2:ℂ)^(-s)) * riemannZeta s) etaSet := by
    refine DifferentiableOn.mul ?_ fun s hs =>
      (differentiableAt_riemannZeta ?_).differentiableWithinAt
    · exact ((differentiable_const _).sub
        ((differentiable_neg.const_cpow (.inl two_ne_zero)).const_mul 2)).differentiableOn
    · rintro rfl
      have : (1:ℂ).re - 1 < (1:ℂ).im := hs.2.1
      norm_num at this
  have hw : (3/2 + Complex.I : ℂ) ∈ etaSet := by
    refine ⟨by norm_num [mem_ofPred_eq], by norm_num [mem_ofPred_eq], ?_⟩
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_I]; norm_num
  have h2 : (1/2 : ℂ) ∈ etaSet := by
    refine ⟨by norm_num [mem_ofPred_eq], by norm_num [mem_ofPred_eq], ?_⟩
    rw [mem_ball_zero_iff]; norm_num
  refine (eta_diff.analyticOnNhd etaSet_open).eqOn_of_preconnected_of_eventuallyEq
    (hz.analyticOnNhd etaSet_open) etaSet_convex.isPreconnected hw ?_ h2
  have h3 : {s : ℂ | 1 < s.re} ∈ 𝓝 (3/2 + Complex.I : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [mem_ofPred_eq])
  filter_upwards [h3] with s hs using eta_right hs

theorem cpow_half {a : ℝ} (ha : 0 < a) : (a:ℂ)^(-(1/2) : ℂ) = ((1/√a : ℝ) : ℂ) := by
  rw [show (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow ha.le,
    Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, one_div]

/-- **γ₂ in terms of ζ(1/2)**. -/
theorem gammaTwo_zeta :
    (gammaTwo : ℂ) = (1 - √2) * riemannZeta (1/2) / √(2 * Real.pi) := by
  have h1 : ((∑' j : ℕ, (1 / √(2*(j:ℝ)+1) - 1 / √(2*(j:ℝ)+2)) : ℝ) : ℂ) =
      ∑' j, etaTerm j (1/2) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    rw [etaTerm, cpow_half (by positivity), cpow_half (by positivity), Complex.ofReal_sub]
  have h2 : (2:ℂ) * (2:ℂ)^(-(1/2) : ℂ) = ((√2 : ℝ) : ℂ) := by
    have := cpow_half (a := 2) two_pos
    rw [Complex.ofReal_ofNat] at this
    rw [this, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    have h5 : √(2:ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have h4 : √(2:ℝ) ≠ 0 := by positivity
    field_simp; linarith
  rw [gammaTwo, Complex.ofReal_div, h1, eta_half, h2]

/-- ζ(1/2) is real. -/
theorem zeta_half_real : riemannZeta (1/2) = ((riemannZeta (1/2)).re : ℂ) := by
  have hp : (√(2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : (1:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : (1 - √2 : ℂ) ≠ 0 := by
    have : (1 - √2 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have h : riemannZeta (1/2) = ((gammaTwo * √(2 * Real.pi) / (1 - √2) : ℝ) : ℂ) := by
    push_cast [gammaTwo_zeta]; field_simp
  rw [h, Complex.ofReal_re]

theorem gammaTwo_eq_zeta :
    gammaTwo = (1 - √2) * (riemannZeta (1/2)).re / √(2 * Real.pi) := by
  have h := gammaTwo_zeta
  rw [zeta_half_real] at h
  exact_mod_cast h

/-- **The constant of the limit law** is 2γβ with γ = -ζ(1/2)/√(2π) and β = `kinkLim`. -/
theorem lawC_eq_zeta :
    lawC = 2 * (-(riemannZeta (1/2)).re / √(2 * Real.pi)) * kinkLim := by
  have h2 : (1:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : √(2:ℝ) - 1 ≠ 0 := by linarith
  have hp : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [lawC_eq, gammaTwo_eq_zeta]
  field_simp
  ring

end OracleCount.PhiFinite
