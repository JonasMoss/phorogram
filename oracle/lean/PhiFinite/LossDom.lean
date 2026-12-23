module

public import PhiFinite.LossEnd
import Mathlib.Tactic

/-! # The first steps of a bridge and of a walk with drift

Given the sum of the first p steps, these steps are a bridge, for the walk with drift and for a
bridge of n steps (`free_window`, `bridge_window`). So two such laws differ only by the normal
density of this sum. For at most two thirds of the steps the law of the bridge is at most twice the
one of the walk with drift x/n (`bridge_dom`). The drift is changed in the same way (`drift_dom`).
This is Girsanov's formula on events with a sum of one sign. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {F : (ℕ → ℝ) → ℝ≥0∞} {p n : ℕ}

/-- The mean of F for a bridge with the end z. -/
def endMean (F : (ℕ → ℝ) → ℝ≥0∞) (p : ℕ) (z : ℝ) : ℝ≥0∞ := ∫⁻ h, F (bridge p z h) ∂gaussLaw

theorem bridge_joint (p : ℕ) : Measurable fun q : ℝ × (ℕ → ℝ) => bridge p q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × (ℕ → ℝ) => psum q.2 p :=
    (MeshExcess.psum_measurable p).comp measurable_snd
  refine measurable_pi_iff.2 fun l => ?_
  unfold bridge
  exact ((measurable_pi_apply l).comp measurable_snd).add ((measurable_fst.sub h1).div_const _)

theorem endMean_measurable (hF : Measurable F) (p : ℕ) : Measurable (endMean F p) :=
  (hF.comp (bridge_joint p)).lintegral_prod_right'

/-- F depends on the first p steps only. -/
def Upto (p : ℕ) (F : (ℕ → ℝ) → ℝ≥0∞) : Prop := ∀ s s' : ℕ → ℝ, (∀ l < p, s l = s' l) → F s = F s'

/-- The mean over the path is the mean over the path with a new inside of the window [0, p). -/
theorem fresh_mean (hF : Measurable F) (p : ℕ) : ∫⁻ g, F g ∂gaussLaw =
    ∫⁻ g, ∫⁻ h, F (bend 0 p g h) ∂gaussLaw ∂gaussLaw := by
  rw [← (window_fresh 0 p).lintegral_comp hF]
  exact lintegral_prod _ (hF.comp (bend_measurable 0 p)).aemeasurable

theorem bridge_window (hF : Measurable F) (hp : Upto p F) (h : p ≤ n) (x : ℝ) :
    ∫⁻ g, F (bridge n x g) ∂gaussLaw =
      ∫⁻ g, endMean F p (psum (bridge n x g) p) ∂gaussLaw := by
  refine (fresh_mean (hF.comp (bridge_measurable n x)) p).trans ?_
  refine lintegral_congr fun g => lintegral_congr fun h' => hp _ _ fun l hl => ?_
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : bend 0 p g h' l = bridge p (psum g (0+p) - psum g 0) h' (l-0) :=
    ite_eq_left (by omega)
  rw [bridge, bend_out 0 p g h' (.inr (by omega)), h1, bridge, bridge, bridge_psum, zero_add,
    MeshExcess.psum_zero, Nat.sub_zero]
  field_simp; ring

theorem free_window (hF : Measurable F) (hp : Upto p F) (μ : ℝ) :
    ∫⁻ g, F (fun l => μ + g l) ∂gaussLaw = ∫⁻ g, endMean F p (μ*p + psum g p) ∂gaussLaw := by
  refine (fresh_mean (hF.comp (free_measurable μ)) p).trans ?_
  refine lintegral_congr fun g => lintegral_congr fun h' => hp _ _ fun l hl => ?_
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : bend 0 p g h' l = bridge p (psum g (0+p) - psum g 0) h' (l-0) :=
    ite_eq_left (by omega)
  dsimp only
  rw [h1, bridge, bridge, zero_add, MeshExcess.psum_zero, Nat.sub_zero]
  field_simp; ring

/-- Two normal laws, compared where H is not zero. -/
theorem gauss_dom {H : ℝ → ℝ≥0∞} (hH : Measurable H) {m₁ m₂ c : ℝ} {v₁ v₂ : ℝ≥0} (h1 : v₁ ≠ 0)
    (h2 : v₂ ≠ 0) (hc : 0 ≤ c)
    (h : ∀ y, H y ≠ 0 → gaussianPDFReal m₁ v₁ y ≤ c*gaussianPDFReal m₂ v₂ y) :
    ∫⁻ y, H y ∂gaussianReal m₁ v₁ ≤ ENNReal.ofReal c * ∫⁻ y, H y ∂gaussianReal m₂ v₂ := by
  rw [gaussianReal_of_var_ne_zero _ h1, gaussianReal_of_var_ne_zero _ h2,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hH,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hH,
    ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hH)]
  refine lintegral_mono fun y => ?_
  simp only [Pi.mul_apply]
  by_cases hy : H y = 0
  · simp [hy]
  · rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h y hy)

theorem psum_law (p : ℕ) : gaussLaw.map (fun g => psum g p) = gaussianReal 0 (p : ℝ≥0) := by
  have h := (gaussLaw_sum (Finset.range p)).map_eq
  rwa [Finset.card_range] at h

/-- **A bridge is at most twice a walk with drift**, for at most two thirds of the steps. -/
theorem bridge_dom (hF : Measurable F) (hp : Upto p F) (h0 : 0 < p) (h : 3*p ≤ 2*n+1) (hn : 2 ≤ n)
    (x : ℝ) : ∫⁻ g, F (bridge n x g) ∂gaussLaw ≤
      2 * ∫⁻ g, F (fun l => x/n + g l) ∂gaussLaw := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast h0
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h4 : 4*(p:ℝ) ≤ 3*n := by exact_mod_cast (by omega : 4*p ≤ 3*n)
  have h5 : p ≤ n := by omega
  let H (y : ℝ) : ℝ≥0∞ := endMean F p (x/n*p + y)
  have hH : Measurable H := (endMean_measurable hF p).comp (measurable_const.add measurable_id)
  let w : ℝ := p - 2*((p:ℝ)/n)*p + ((p:ℝ)/n)^2*n
  have hw : w = p*(1 - p/n) := by simp only [w]; field_simp; ring
  have hw1 : p/4 ≤ w := by
    have : (p:ℝ)/n ≤ 3/4 := by rw [div_le_iff₀ hn0]; linarith
    rw [hw]; nlinarith
  have hw2 : w ≤ p := by
    have : 0 ≤ (p:ℝ)/n := by positivity
    rw [hw]; nlinarith
  have hw0 : 0 < w := by linarith
  have m1 : Measurable fun g => psum g p - (p:ℝ)/n*psum g n :=
    (MeshExcess.psum_measurable p).sub ((MeshExcess.psum_measurable n).const_mul _)
  rw [bridge_window hF hp h5, free_window hF hp]
  have e1 : ∫⁻ g, endMean F p (psum (bridge n x g) p) ∂gaussLaw =
      ∫⁻ y, H y ∂gaussianReal 0 w.toNNReal := by
    rw [← line_law h5, lintegral_map hH m1]
    refine lintegral_congr fun g => congrArg (endMean F p) ?_
    rw [bridge_psum]; ring
  have e2 : ∫⁻ g, endMean F p (x/n*p + psum g p) ∂gaussLaw =
      ∫⁻ y, H y ∂gaussianReal 0 (p : ℝ≥0) := by
    rw [← psum_law, lintegral_map hH (MeshExcess.psum_measurable p)]
  rw [e1, e2, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine gauss_dom hH (by simpa using hw0) (by exact_mod_cast h0.ne') two_pos.le fun y _ => ?_
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hw0.le, NNReal.coe_natCast, sub_zero]
  have h6 : (√(2*Real.pi*w))⁻¹ ≤ 2*(√(2*Real.pi*p))⁻¹ := by
    have h7 : √(2*Real.pi*p) ≤ 2*√(2*Real.pi*w) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [Real.pi_pos]
    have h8 : 0 < √(2*Real.pi*p) := Real.sqrt_pos.mpr (by positivity)
    have h9 : 0 < √(2*Real.pi*w) := Real.sqrt_pos.mpr (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ h8, inv_mul_le_iff₀ h9]
    linarith
  have h7 : Real.exp (-y^2/(2*w)) ≤ Real.exp (-y^2/(2*p)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr
  rw [← mul_assoc]
  exact mul_le_mul h6 h7 (Real.exp_pos _).le (by positivity)

/-- **The change of the drift.** For μ ≤ 0 and events with a sum ≥ 0 the walk with the drift μ has
the density at most exp(-μ²p/2). -/
theorem drift_dom (hF : Measurable F) (hp : Upto p F) (h0 : 0 < p)
    (hs : ∀ s, psum s p < 0 → F s = 0) {μ : ℝ} (hμ : μ ≤ 0) : ∫⁻ g, F (fun l => μ + g l) ∂gaussLaw ≤
      ENNReal.ofReal (Real.exp (-(μ^2*p/2))) * ∫⁻ g, F g ∂gaussLaw := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast h0
  have hH := endMean_measurable hF p
  have e1 : ∫⁻ g, F g ∂gaussLaw = ∫⁻ y, endMean F p y ∂gaussianReal 0 (p : ℝ≥0) := by
    have := free_window hF hp 0
    simp only [zero_add, zero_mul] at this
    rw [← psum_law, lintegral_map hH (MeshExcess.psum_measurable p)]
    exact this
  have e2 : ∫⁻ g, F (fun l => μ + g l) ∂gaussLaw =
      ∫⁻ y, endMean F p y ∂gaussianReal (μ*p) (p : ℝ≥0) := by
    have h1 := gaussianReal_map_const_add (μ := 0) (v := (p : ℝ≥0)) (μ*p)
    rw [zero_add] at h1
    have h2 : Measurable fun x => endMean F p (μ*p + x) :=
      hH.comp (measurable_const.add measurable_id)
    rw [free_window hF hp, ← h1, ← psum_law, lintegral_map hH (by fun_prop),
      lintegral_map h2 (MeshExcess.psum_measurable p)]
  rw [e1, e2]
  have hv : (p : ℝ≥0) ≠ 0 := by exact_mod_cast h0.ne'
  refine gauss_dom hH hv hv (Real.exp_pos _).le fun y hy => ?_
  have hy0 : 0 ≤ y := by
    by_contra! h1
    refine hy ((lintegral_congr fun h => ?_).trans lintegral_zero)
    exact hs _ (by rwa [bridge_end h0])
  simp only [gaussianPDFReal, NNReal.coe_natCast, sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 : -(y - μ*p)^2/(2*p) = -(μ^2*p/2) + -y^2/(2*p) + μ*y := by field_simp; ring
  rw [h1]
  linarith [mul_nonpos_of_nonpos_of_nonneg hμ hy0]

end OracleCount.PhiFinite
