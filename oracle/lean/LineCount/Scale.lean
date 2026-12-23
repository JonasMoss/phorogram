module

public import LineCount.Fits
public import LineCount.UnitLaw
public import LineUpper.Subsample
import Mathlib.Tactic

/-! # A window of the line as the unit interval

`unitFun f u w q` is the conditional density on [u,u+w], moved to [0,1]. The loss on the line is a
multiple of the loss on [0,1] against the pilot cφ with c = nq/N, for N observations in the
window. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {n N : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ} {D : Bins} {a b u w q : ℝ}

/-- The density on [u,u+w], moved to [0,1] and divided by its mass q. -/
def unitFun (f : ℝ → ℝ) (u w q x : ℝ) : ℝ := w/q*f (u+w*x)

theorem deriv_unitFun (f : ℝ → ℝ) (u w q x : ℝ) :
    deriv (unitFun f u w q) x = w^2/q*deriv f (u+w*x) := by
  have h3 : deriv (fun x => f (u+w*x)) x = w*deriv f (u+w*x) := by
    have h4 := deriv_comp_mul_left w (fun y => f (u+y)) x
    rw [smul_eq_mul, deriv_comp_const_add] at h4
    exact h4
  unfold unitFun
  rw [deriv_const_mul_field, h3]; ring

/-- A window [u,u+w] of positive mass q on which f is an H¹ function. -/
structure Win (f : ℝ → ℝ) (u w q : ℝ) : Prop where
  hw : 0 < w
  hq : 0 < q
  nonneg : ∀ x ∈ Icc u (u+w), 0 ≤ f x
  ac : AbsolutelyContinuousOnInterval f u (u+w)
  sq : IntervalIntegrable (fun x => deriv f x ^ 2) volume u (u+w)
  mass : (∫ x in u..u+w, f x) = q

theorem Win.h1 (h : Win f u w q) : H1Density (unitFun f u w q) := by
  obtain ⟨hw, hq0, hf, hac, hsq, hq⟩ := h
  let ψ := unitFun f u w q
  let g : ℝ → ℝ := fun x => w^2/q*deriv f (u+w*x)
  have hle : u ≤ u+w := by linarith
  have hmem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : u+w*x ∈ Icc u (u+w) := by
    constructor <;> nlinarith [hx.1, hx.2]
  have e0 : u+w*0 = u := by ring
  have e1 : u+w*1 = u+w := by ring
  have hcomp {F : ℝ → ℝ} (hF : IntervalIntegrable F volume u (u+w)) :
      IntervalIntegrable (fun x => F (u+w*x)) volume 0 1 := by
    have h1 := (hF.comp_add_left u).comp_mul_left (c := w)
    simpa [hw.ne'] using h1
  have hgi : IntervalIntegrable g volume 0 1 := (hcomp hac.intervalIntegrable_deriv).const_mul _
  have hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 := by
    simp only [g, mul_pow]; exact (hcomp hsq).const_mul _
  have hftc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ψ x = ψ 0 + ∫ t in (0:ℝ)..x, g t := by
    have h1 := (hac.mono (c := u) (d := u+w*x) (by
      rw [uIcc_of_le (hmem hx).1, uIcc_of_le hle]
      exact Icc_subset_Icc_right (hmem hx).2)).integral_deriv_eq_sub
    have h2 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := x) (deriv f) w u
    rw [e0, h1, smul_eq_mul] at h2
    simp only [g, ψ, unitFun, e0]
    rw [intervalIntegral.integral_const_mul]
    have h3 : (∫ x in (0:ℝ)..x, deriv f (u+w*x)) = (f (u+w*x) - f u)/w := by
      rw [eq_div_iff hw.ne', ← h2]; ring
    rw [h3]; field_simp; ring
  obtain ⟨h1, h2⟩ := h1_iff.mpr ⟨g, hgi, hg2, hftc⟩
  refine ⟨h1, h2, fun x hx => mul_nonneg (by positivity) (hf _ (hmem hx)), ?_⟩
  have h3 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f w u
  rw [e0, e1, hq, smul_eq_mul] at h3
  simp only [unitFun]
  rw [intervalIntegral.integral_const_mul, div_mul_eq_mul_div, h3, div_self hq0.ne']

theorem Win.piece (h : Win f u w q) : OracleCount.Piece f u w q (ext (unitFun f u w q))
    ((Ioc (0:ℝ) 1).indicator (deriv (unitFun f u w q))) :=
  ⟨h.hw, h.hq, h.h1.dens, fun x hx => by
    have := h.hw; have := h.hq
    rw [ext_eq hx]; simp only [unitFun]; field_simp⟩

/-- The integral of the rate over the window. -/
theorem Win.rate (h : Win f u w q) : (∫ x in (0:ℝ)..1, rate (unitFun f u w q) x) =
    q^(-(2/3):ℝ) * ∫ x in u..u+w, rate f x := by
  have hw := h.hw
  have hq := h.hq
  have h1 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (LineCount.rate f) w u
  rw [mul_zero, mul_one, add_zero, smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have h0 : 0 ≤ f (u+w*x) := h.nonneg _ (by constructor <;> nlinarith [hx.1, hx.2])
  unfold LineCount.rate
  rw [deriv_unitFun, unitFun, abs_mul, abs_of_pos (by positivity : 0 < w^2/q),
    show w/q*f (u+w*x)*(w^2/q*|deriv f (u+w*x)|) = w^3*(q^2)⁻¹*(f (u+w*x)*|deriv f (u+w*x)|) by
      field_simp,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have e1 : (w^3)^(1/3:ℝ) = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  have e2 : ((q^2)⁻¹)^(1/3:ℝ) = q^(-(2/3):ℝ) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      ← Real.rpow_neg hq.le]; norm_num
  rw [e1, e2]; ring

/-- The bins D of [0,1] on the line. -/
def onLine (u w : ℝ) (D : Bins) : Bins := D.image fun e => (u+w*e.1, u+w*e.2)

theorem mem_onLine (hw : 0 < w) {e : ℝ × ℝ} :
    (u+w*e.1, u+w*e.2) ∈ onLine u w D ↔ e ∈ D := by
  simp only [onLine, Finset.mem_image]
  exact ⟨fun ⟨d, hd, h⟩ => affine_inj u hw h ▸ hd, fun h => ⟨e, h, rfl⟩⟩

/-- **The loss in both scales.** -/
theorem Win.loss (h : Win f u w q) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hD : Patch (fun _ => True) a b D) :
    w*lossOf f X (onLine u w D) =
      (N/n:ℝ)^2*lossOf (ext fun x => q*n/N*unitFun f u w q x) Y D := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hN' : (N:ℝ) ≠ 0 := by positivity
  unfold lossOf onLine
  rw [Finset.sum_image (affine_inj u h.hw).injOn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨p1, p2, p3⟩ := hD.proper e he
  rw [h.piece.bin hS hn hN (ha.trans p1) p2 (p3.trans hb), binLossOf,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [ext_const_mul]
  field_simp

end OracleCount.LineCount
