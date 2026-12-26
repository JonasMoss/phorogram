module

public import GridH1.GridForce
public import PilotFine.Slope
public import GridPilot.Shift
public import LineUpper.Consec

/-! # Splits of a bin that pay for a pilot

`Err f ψ p` says that the error p - f of the pilot p moves by at most ∫ ψ between any two points. The
split of a bin [l,r] at t gains for the target p if it gains for a line of slope a, the slope of f is
close to a on [l,r], and the mean of ψ over [l,r] is small. Only the whole bin matters, since the
weight of the error in the gain is largest at t. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridH1 PilotFine
variable {f g ψ p : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {P C : Bins} {a l t r v θ : ℝ}

/-- The error of the pilot p moves by at most the integral of ψ. -/
structure Err (f ψ p : ℝ → ℝ) : Prop where
  cont : Continuous p
  slope : SlopeBound ψ (fun x => p x - f x)
  sq : SqInt ψ
  nonneg : ∀ x, 0 ≤ ψ x

theorem Err.mono_int (h : Err f ψ p) {u w : ℝ} (hl : l ≤ u) (huw : u ≤ w) (hr : w ≤ r) :
    ∫ x in u..w, ψ x ≤ ∫ x in l..r, ψ x :=
  intervalIntegral.integral_mono_interval hl huw hr
    (Filter.Eventually.of_forall fun x => h.nonneg x) (h.sq.int _ _)

theorem Err.mono_sq (h : Err f ψ p) {u w : ℝ} (hl : l ≤ u) (huw : u ≤ w) (hr : w ≤ r) :
    ∫ x in u..w, ψ x ^ 2 ≤ ∫ x in l..r, ψ x ^ 2 :=
  intervalIntegral.integral_mono_interval hl huw hr
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (h.sq.sq _ _)

/-- The chord of the pilot is close to the chord of f. -/
theorem Err.chord (h : Err f ψ p) (hf : Continuous f) (h0 : 0 ≤ l) (hlt : l < t) (htr : t < r)
    (hr : r ≤ 1) (hψ : ∫ x in l..r, ψ x ≤ θ*(r-l)) :
    |chordDev p l t r - chordDev f l t r| ≤ θ*((t-l)*(r-t)) := by
  have h1 := sub_pos.mpr hlt
  have h2 := sub_pos.mpr htr
  have h3 := sub_pos.mpr (hlt.trans htr)
  let e (x : ℝ) := p x - f x
  have he : Continuous e := h.cont.sub hf
  have hp (x : ℝ) : prim p x = prim f x + prim e x := by
    unfold prim
    rw [← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (he.intervalIntegrable _ _)]
    congr 1; ext y; simp [e]
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (prim e) e hlt
    (prim_cont he).continuousOn fun z _ => prim_deriv he z
  obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_eq_slope (prim e) e htr
    (prim_cont he).continuousOn fun z _ => prim_deriv he z
  have e1 : chordDev p l t r - chordDev f l t r = (t-l)*(r-t)/(r-l) * (e w - e u) := by
    rw [hu', hw', chordDev, chordDev, hp, hp, hp]; field_simp; ring
  have h4 : |e w - e u| ≤ θ*(r-l) :=
    (h.slope u w (h0.trans hu.1.le) (hu.2.trans hw.1).le (hw.2.le.trans hr)).trans
      ((h.mono_int hu.1.le (hu.2.trans hw.1).le hw.2.le).trans hψ)
  rw [e1, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  field_simp

/-- A small discrepancy in the direction of a gives a profitable split for the pilot. -/
theorem Err.gain_small (h : Err f ψ p) (hD : Dens f g) (hn : NearSlope g a l r)
    (hψ : ∫ x in l..r, ψ x ≤ |a|/32*(r-l)) (h0 : 0 ≤ l) (hlt : l < t) (htr : t < r) (hr : r ≤ 1)
    (hv : 0 < v) (hs : v ≤ |a| * ((t-l)*(r-t))/4)
    (hz : fittedCDF X l r t - leftCDF X t = SignType.sign a * v) :
    0 < binLossOf p X l r - binLossOf p X l t - binLossOf p X t r := by
  have hP : 0 < (t-l)*(r-t) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr htr)
  have hw := sub_pos.mpr (hlt.trans htr)
  rw [bin_gain h.cont hlt htr, hz]
  have h1 := abs_le.mp (hD.chord_slope hn hlt htr)
  have h2 := abs_le.mp (h.chord hD.cont h0 hlt htr hr hψ)
  set K := chordDev p l t r
  set L := chordDev f l t r
  set P := (t-l)*(r-t)
  refine div_pos (mul_pos hw ?_) hP
  rcases lt_trichotomy a 0 with h' | rfl | h'
  · simp only [sign_neg h', abs_of_neg h'] at *
    rw [show ((-1:SignType):ℝ) = -1 by simp]
    have hq : 0 < -a*P := mul_pos (by linarith) hP
    have key : 0 < -(2*K)-v := by linarith [h1.2, h2.2]
    nlinarith [mul_pos hv key]
  · simp only [abs_zero, zero_mul, zero_div] at hs; linarith
  · simp only [sign_pos h', abs_of_pos h'] at *
    rw [show ((1:SignType):ℝ) = 1 by simp]
    have hq : 0 < a*P := mul_pos h' hP
    have key : 0 < 2*K-v := by linarith [h1.1, h2.1]
    nlinarith [mul_pos hv key]

/-- If the empirical chord is close to the chord of f, the split gains for the pilot. -/
theorem Err.gain_large (h : Err f ψ p) (hD : Dens f g) (ha : a ≠ 0) (hn : NearSlope g a l r)
    (hψ : ∫ x in l..r, ψ x ≤ |a|/32*(r-l)) (h0 : 0 ≤ l) (hlt : l < t) (htr : t < r) (hr : r ≤ 1)
    (hz : |fittedCDF X l r t - leftCDF X t - chordDev f l t r| ≤ |a| * ((t-l)*(r-t))/8) :
    0 < binLossOf p X l r - binLossOf p X l t - binLossOf p X t r := by
  have hP : 0 < (t-l)*(r-t) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr htr)
  have hw := sub_pos.mpr (hlt.trans htr)
  rw [bin_gain h.cont hlt htr]
  have h1 := abs_le.mp (hD.chord_slope hn hlt htr)
  have h2 := abs_le.mp (h.chord hD.cont h0 hlt htr hr hψ)
  have h3 := abs_le.mp hz
  set K := chordDev p l t r
  set L := chordDev f l t r
  set P := (t-l)*(r-t)
  set z := fittedCDF X l r t - leftCDF X t
  refine div_pos (mul_pos hw ?_) hP
  rcases lt_or_gt_of_ne ha with h' | h'
  · simp only [abs_of_neg h'] at *
    have hq : 0 < -a*P := mul_pos (by linarith) hP
    have k1 : 0 < -z := by linarith [h1.2, h3.2]
    have k2 : 0 < -(2*K-z) := by linarith [h1.2, h2.2, h3.1]
    nlinarith [mul_pos k1 k2]
  · simp only [abs_of_pos h'] at *
    have hq : 0 < a*P := mul_pos h' hP
    exact mul_pos (by linarith [h1.1, h3.1]) (by linarith [h1.1, h2.1, h3.2])

/-! ### The loss against f between two knots -/

/-- Two targets that are close have close bin costs. -/
theorem bin_transfer {q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q) (hlr : l ≤ r) :
    binLossOf q X l r ≤ 2*binLossOf f X l r + 2*∫ x in l..r, (q x - f x)^2 := by
  have hc {u : ℝ → ℝ} (hu : Continuous u) : IntervalIntegrable u volume l r :=
    hu.intervalIntegrable _ _
  unfold binLossOf
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop))]
  refine intervalIntegral.integral_mono_on hlr (hc (by fun_prop)) (hc (by fun_prop)) fun x _ => ?_
  nlinarith [sq_nonneg ((f x - sampleHeight X l r) - (q x - f x))]

theorem patch_transfer {q : ℝ → ℝ} {allowed : ℝ → Prop} (hf : Continuous f) (hq : Continuous q)
    (hlr : l ≤ r) (hC : Patch allowed l r C) :
    lossOf q X C ≤ 2*lossOf f X C + 2*∫ x in l..r, (q x - f x)^2 := by
  rw [← hC.sum_integral hlr (h := fun x => (q x - f x)^2)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), lossOf, lossOf, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e he => bin_transfer hf hq (hC.proper _ he).2.1.le

/-- **The loss against f of a best fit to the pilot**, between two of its knots l and r, is at most
four times the loss of any grid histogram there, plus a term of order (r-l)² ∫ψ². -/
theorem Err.loss_between (h : Err f ψ p) (hf : Continuous f) (hG : 0 < G) (hP : GridFit p X G P)
    (h0 : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hk : OracleCount.IsKnot P l)
    (hk' : OracleCount.IsKnot P r) (hC : Patch (OnGrid G) l r C) :
    lossOf f X (insideBins P l r) ≤ 4*lossOf f X C + 6*((r-l)^2*∫ x in l..r, ψ x ^ 2) := by
  let c := p l - f l
  let q (x : ℝ) := p x + -c
  have hq : Continuous q := h.cont.add continuous_const
  have hfit : GridFit q X G P := GridPilot.fit_add_const hG h.cont (-c) hP
  have h1 := fit_replace hfit hq h0 hlr hr hk hk' hC
  have h2 := patch_transfer (X := X) hf hq hlr.le hC
  have h3 := patch_transfer (X := X) hq hf hlr.le (hP.1.inside_patch h0 hr hk hk')
  have hw := sub_pos.mpr hlr
  have h4 : ∫ x in l..r, (q x - f x)^2 ≤ (r-l)^2*∫ x in l..r, ψ x ^ 2 := by
    calc _ ≤ ∫ _ in l..r, (r-l)*∫ x in l..r, ψ x ^ 2 := by
          refine intervalIntegral.integral_mono_on hlr.le
            ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
            fun x hx => ?_
          have h5 := h.slope.osc h.sq h0 le_rfl hx.1 hx.2 hr
          calc (q x - f x)^2 = (p x - f x - (p l - f l))^2 := by simp only [q, c]; ring
            _ ≤ _ := h5
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h5 : ∫ x in l..r, (f x - q x)^2 = ∫ x in l..r, (q x - f x)^2 := by
    congr 1; ext x; ring
  rw [h5] at h3
  linarith

end OracleCount.PilotLower
