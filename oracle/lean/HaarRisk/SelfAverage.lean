module

public import HaarRisk.RecursiveModel
import Mathlib.Tactic

/-! # Concentration of recursive optima along a limiting profile

Forcing one split bounds the optimum pointwise from above. Nonnegativity
therefore also bounds its second moment, without any higher moment argument.
Uncorrelated siblings give a strict contraction of the variance up to a
vanishing error in the means. Only one available split is needed. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
namespace OracleCount.HaarRisk.SplitField

private theorem contraction {V e : ℝ → ℝ} {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a+b < 1) (hn : ∀ x, 0 ≤ V x)
    (hM : ∃ M : ℝ, ∀ᶠ x in atTop, V x ≤ M)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ x, V x ≤ a*V (x+u) + b*V (x+v) + e x) :
    Tendsto V atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hM
  have hu := isBoundedUnder_of_eventually_le hM
  have hl := (isBoundedUnder_of_eventually_ge (f:=atTop) (Eventually.of_forall hn)).isCoboundedUnder_le
  let L := limsup V atTop
  have hL : L ≤ 0 := by
    by_contra! hL
    let δ := (1-(a+b))*L/4
    have hd : 0 < δ := div_pos (mul_pos (sub_pos.mpr hc) hL) (by norm_num)
    have hhi := eventually_lt_of_limsup_lt (show L < L+δ by linarith) hu
    have hlo := frequently_lt_of_lt_limsup hl (show L-δ < L by linarith)
    apply hlo
    filter_upwards [he.eventually_lt_const hd,
      (tendsto_atTop_add_const_right atTop u tendsto_id).eventually hhi,
      (tendsto_atTop_add_const_right atTop v tendsto_id).eventually hhi] with x hx h₁ h₂
    have hδ : 4*δ = (1-(a+b))*L := by unfold δ;ring
    have h₃ := mul_le_mul_of_nonneg_left h₁.le ha
    have h₄ := mul_le_mul_of_nonneg_left h₂.le hb
    simp only [id_eq] at h₃ h₄
    exact not_lt.mpr (by linarith only [h x,hδ,hx,h₃,h₄,mul_lt_mul_of_pos_right hc hd,hd])
  exact tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun x => h.trans_le (hn x),
    fun _ h => eventually_lt_of_limsup_lt (hL.trans_lt h) hu⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Finset ℝ} (F : SplitField μ S) [IsProbabilityMeasure μ]

private theorem mad_sq {Y : Ω → ℝ} (hy : MemLp Y 2 μ) :
    (∫ ω, |Y ω - ∫ v, Y v ∂μ| ∂μ)^2 ≤ variance Y μ := by
  let Z := fun ω => |Y ω - ∫ v, Y v ∂μ|
  have hz : MemLp Z 2 μ := (hy.sub (memLp_const _)).abs
  have h := variance_nonneg Z μ
  rw [variance_eq_sub hz] at h
  rw [variance_eq_integral hy.aemeasurable]
  simpa only [Pi.pow_apply,Z,sq_abs] using sub_nonneg.mp h

omit [IsProbabilityMeasure μ] in
private theorem child_sq (hi : ∀ x, Integrable (fun ω => F.best x ω ^ 2) μ)
    (x : ℝ) {φ : Ω → Ω} (hp : MeasurePreserving φ μ μ) :
    MemLp (F.best x ∘ φ) 2 μ ∧
    (∫ ω, F.best x (φ ω)^2 ∂μ) = ∫ ω, F.best x ω^2 ∂μ := by
  have h : MemLp (F.best x) 2 μ :=
    (memLp_two_iff_integrable_sq (F.best_meas x).aestronglyMeasurable).mpr (hi x)
  refine ⟨h.comp_measurePreserving hp,?_⟩
  have hm : AEStronglyMeasurable (fun ω => F.best x ω^2) (μ.map φ) :=
    ((F.best_meas x).pow_const 2).aestronglyMeasurable
  exact (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])

private theorem forced (p : S) (hi : ∀ x, Integrable (fun ω => F.best x ω ^ 2) μ)
    (hc : ∀ x, (∫ ω, F.best (x+log p.val) (F.left p ω) *
      F.best (x+log (1-p.val)) (F.right p ω) ∂μ) =
        F.risk (x+log p.val) * F.risk (x+log (1-p.val))) (x : ℝ) :
    variance (F.best x) μ ≤ p.val^2 * variance (F.best (x+log p.val)) μ +
      (1-p.val)^2 * variance (F.best (x+log (1-p.val))) μ +
      ((p.val*F.risk (x+log p.val) + (1-p.val)*F.risk (x+log (1-p.val)))^2 - F.risk x^2) := by
  let u := x + log p.val
  let v := x + log (1-p.val)
  let L := F.best u ∘ F.left p
  let R := F.best v ∘ F.right p
  obtain ⟨hL,eL⟩ := F.child_sq hi u (F.leftLaw p)
  obtain ⟨hR,eR⟩ := F.child_sq hi v (F.rightLaw p)
  have h₁ : Integrable (fun ω => L ω^2) μ := hL.integrable_sq
  have h₂ : Integrable (fun ω => R ω^2) μ := hR.integrable_sq
  have h₃ : Integrable (fun ω => L ω * R ω) μ := hL.integrable_mul hR
  have h := integral_mono (hi x) (((h₁.const_mul (p.val^2)).add
    (h₂.const_mul ((1-p.val)^2))).add (h₃.const_mul (2*p.val*(1-p.val)))) (fun ω => by
      refine (pow_le_pow_left₀ (F.best_nonneg x ω) (F.best_split x p ω) 2).trans_eq ?_
      change (p.val * L ω + (1-p.val)*R ω)^2 = p.val^2 * L ω^2 +
        (1-p.val)^2 * R ω^2 + 2*p.val*(1-p.val)*(L ω * R ω)
      ring)
  rw [integral_add' ((h₁.const_mul _).add (h₂.const_mul _)) (h₃.const_mul _),
    integral_add' (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  simp only [L,R,Function.comp_apply] at h
  rw [eL,eR] at h
  unfold u v at h
  rw [hc] at h
  have hm (t) : MemLp (F.best t) 2 μ :=
    (memLp_two_iff_integrable_sq (F.best_meas t).aestronglyMeasurable).mpr (hi t)
  simp only [variance_eq_sub (hm _),Pi.pow_apply,risk] at h ⊢
  linarith only [h]

/-- A single split with uncorrelated sibling optima suffices.
The two mean differences can vanish along a nonconstant periodic profile. -/
public theorem self_average (p : S)
    (hi : ∀ x, Integrable (fun ω => F.best x ω ^ 2) μ)
    (hb : ∃ M : ℝ, ∀ᶠ x in atTop, (∫ ω, F.best x ω ^ 2 ∂μ) ≤ M)
    (hc : ∀ x, (∫ ω, F.best (x+log p.val) (F.left p ω) *
      F.best (x+log (1-p.val)) (F.right p ω) ∂μ) =
        F.risk (x+log p.val) * F.risk (x+log (1-p.val)))
    (hl : Tendsto (fun x => F.risk (x+log p.val)-F.risk x) atTop (𝓝 0))
    (hr : Tendsto (fun x => F.risk (x+log (1-p.val))-F.risk x) atTop (𝓝 0)) :
    Tendsto (fun x => ∫ ω, |F.best x ω - F.risk x| ∂μ) atTop (𝓝 0) := by
  have hm (t) : MemLp (F.best t) 2 μ :=
    (memLp_two_iff_integrable_sq (F.best_meas t).aestronglyMeasurable).mpr (hi t)
  have hvar (t) : variance (F.best t) μ = (∫ ω, F.best t ω^2 ∂μ) - F.risk t^2 :=
    variance_eq_sub (hm t)
  obtain ⟨M,hM⟩ := hb
  have hu : IsBoundedUnder (· ≤ ·) atTop ((fun y => ‖y‖) ∘ F.risk) := by
    apply isBoundedUnder_of_eventually_le (a:=√M)
    filter_upwards [hM] with x hx
    rw [Function.comp_apply,Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (sub_nonneg.mp ((variance_nonneg _ μ).trans_eq (hvar x))).trans hx
  let d := fun x => p.val*F.risk (x+log p.val)+(1-p.val)*F.risk (x+log (1-p.val))-F.risk x
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := (hl.const_mul p.val).add (hr.const_mul (1-p.val))
    simp only [mul_zero,add_zero] at h
    exact h.congr fun x => by unfold d;ring
  have he : Tendsto (fun x =>
      (p.val*F.risk (x+log p.val)+(1-p.val)*F.risk (x+log (1-p.val)))^2-F.risk x^2)
      atTop (𝓝 0) := by
    have h := (hd.pow 2).add ((hd.zero_mul_isBoundedUnder_le hu).const_mul 2)
    norm_num at h
    exact h.congr fun x => by unfold d;ring
  have hcon : p.val^2+(1-p.val)^2 < 1 := by
    nlinarith [mul_pos (F.interior p).1 (sub_pos.mpr (F.interior p).2)]
  have hv : Tendsto (fun x => variance (F.best x) μ) atTop (𝓝 0) := by
    refine contraction (sq_nonneg _) (sq_nonneg _) hcon (fun _ => variance_nonneg _ _)
      ⟨M,?_⟩ he (F.forced p hi hc)
    filter_upwards [hM] with x hx
    rw [hvar]
    exact (sub_le_self _ (sq_nonneg _)).trans hx
  have hv' := hv.sqrt
  rw [Real.sqrt_zero] at hv'
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun x => Real.le_sqrt_of_sq_le (mad_sq (hm x))) hv'

end OracleCount.HaarRisk.SplitField
