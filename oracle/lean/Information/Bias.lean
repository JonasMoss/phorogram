module

public import SharpRisk.BlockBias
public import SharpRisk.Squares

/-! # Local deterministic lower bounds for the mean bin bias

These estimates hold even if the reference point is an endpoint. For a long
interval, either the left or the right half of a small neighborhood fits inside.
-/

open Filter
open scoped Topology
noncomputable section
public section
namespace OracleCount.Information

variable {f : ℝ → ℝ} {x a : ℝ}


private theorem sub_bias (hf : Continuous f) {l p q r : ℝ}
    (h1 : l ≤ p) (h2 : p ≤ q) (h3 : q ≤ r) :
    SharpRisk.bias f p q ≤ SharpRisk.bias f l r := by
  let c := (prim f r - prim f l)/(r-l)
  apply (SharpRisk.bias_le hf h2 c).trans
  have ht : SharpRisk.bias f l r = ∫ x in l..r, (c-f x)^2 := by
    rw [SharpRisk.bias]; congr 1; ext x; unfold c; ring
  rw [ht]
  exact intervalIntegral.integral_mono_interval h1 h2 h3
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((continuous_const.sub hf).pow 2).intervalIntegrable _ _)

/-- Two-sided version of the small-cell estimate in FewKnots.Basic, using
only the affine comparison in SharpRisk.BlockBias. -/
theorem bias_ratio_near (hf : Continuous f) (hd : HasDerivAt f a x) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ l r, l ≤ x → x ≤ r → l < r → r - l ≤ ρ →
      |SharpRisk.bias f l r / (r-l)^3 - a^2/12| ≤ η := by
  obtain ⟨θ,hθ,ht⟩ : ∃ θ : ℝ, 0 < θ ∧ 4*|a| *θ + 4*θ^2 ≤ η := by
    have hc : Continuous (fun t : ℝ => 4*|a| *t + 4*t^2) := by fun_prop
    have he := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hη :
      (fun t : ℝ => 4*|a| *t + 4*t^2) 0 < η))
    obtain ⟨t,ht,h⟩ := (Eventually.and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)
      (he.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,ht,le_of_lt h⟩
  obtain ⟨ρ, hρ, he⟩ := Metric.eventually_nhds_iff.mp
    (hasDerivAt_iff_isLittleO.mp hd |>.def hθ)
  refine ⟨ρ/2, by positivity, fun l r hl hr hlr hw => ?_⟩
  have hw0 := sub_pos.mpr hlr
  have hb : ∀ y ∈ Set.Icc l r, |f y - ((f x - a*x) + a*y)| ≤ θ * (r-l) := by
    intro y hy
    have hdist : |y-x| ≤ r-l := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h := he (y := y) (hdist.trans_lt (by linarith))
    simp only [Real.norm_eq_abs, smul_eq_mul] at h
    rw [show f y - ((f x - a*x) + a*y) = f y - f x - (y - x)*a by ring]
    exact h.trans (mul_le_mul_of_nonneg_left hdist hθ.le)
  have hm := mul_le_mul_of_nonneg_right ht (pow_pos hw0 3).le
  have h := abs_le.mp (SharpRisk.bias_near hf hlr hb)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos hw0 3)]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (pow_pos hw0 3)]
    linarith

/-- Cubic bias lower estimate uniform over the location of x within a shrinking bin. -/
theorem bias_small_ratio (hf : Continuous f) (hd : HasDerivAt f a x) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ l r, l ≤ x → x ≤ r → l < r → r - l ≤ ρ →
      a^2/12 - η ≤ SharpRisk.bias f l r / (r-l)^3 := by
  obtain ⟨ρ, hρ, h⟩ := bias_ratio_near hf hd hη
  refine ⟨ρ, hρ, fun l r hl hr hlr hw => ?_⟩
  linarith [(abs_le.mp (h l r hl hr hlr hw)).1]

/-- A fixed positive lower bound on mean bias of any macroscopic cell through
a nonzero-slope point. No compactness argument or choice of endpoints needed. -/
theorem bias_large_ratio (hf : Continuous f) (hd : HasDerivAt f a x) (ha : a ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ > 0, ∀ l r : ℝ, 0 ≤ l → l ≤ x → x ≤ r → r ≤ 1 → δ ≤ r-l →
      κ ≤ SharpRisk.bias f l r / (r-l) := by
  have hp : 0 < a^2/24 := by positivity
  obtain ⟨ρ, hρ, hs0⟩ := bias_small_ratio hf hd hp
  have hs (l r : ℝ) (hl : l ≤ x) (hr : x ≤ r) (hlr : l < r) (hw : r-l ≤ ρ) :=
    (le_div_iff₀ (pow_pos (sub_pos.mpr hlr) 3)).mp (hs0 l r hl hr hlr hw)
  let u := min ρ (δ/2)
  have hu : 0 < u := by unfold u; positivity
  have huρ : u ≤ ρ := min_le_left _ _
  have huδ : u ≤ δ/2 := min_le_right _ _
  let κ := a^2/24 * u^3
  have hκ : 0 < κ := mul_pos hp (pow_pos hu 3)
  refine ⟨κ, hκ, fun l r hl hlx hxr hr hw => ?_⟩
  rw [le_div_iff₀ (hδ.trans_le hw)]
  refine (mul_le_of_le_one_right hκ.le (show r-l ≤ 1 by linarith)).trans ?_
  have eq : a^2/12 - a^2/24 = a^2/24 := by ring
  rcases le_total (l+u) x with hx|hx
  · have ht := hs (x-u) x (by linarith) le_rfl (by linarith) (by linarith)
    rw [eq, sub_sub_cancel] at ht
    exact ht.trans (sub_bias hf (by linarith) (by linarith) hxr)
  · have ht := hs x (x+u) le_rfl (by linarith) (by linarith) (by linarith)
    rw [eq, add_sub_cancel_left] at ht
    exact ht.trans (sub_bias hf hlx (by linarith) (by linarith))

/-- Uniform local lower bounds on both binomial mean and variance per unit width. -/
theorem mass_small_ratio (hf : Continuous f) (hx : 0 < f x) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ l r, l ≤ x → x ≤ r → l < r → r-l ≤ ρ →
      let p := prim f r - prim f l
      p ≤ 1/2 ∧ f x/2 ≤ p/(r-l) ∧ f x-η ≤ p*(1-p)/(r-l) := by
  let ε := min 1 (min (f x/2) (η/2))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) ε hε
  let b := min (1/2) (η/(2*(f x+1)))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min (δ/2) (b/(f x+1)), by positivity, fun l r hl hr hlr hw => ?_⟩
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (prim f) f hlr (prim_cont hf).continuousOn
    fun z _ => prim_deriv hf z
  have hw0 := sub_pos.mpr hlr
  have hdist : dist y x < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, (le_min_iff.mp hw).1]
  have hh := h hdist
  rw [Real.dist_eq, abs_lt] at hh
  have h1 : f y ≤ f x + 1 := by linarith [hh.2, show ε ≤ 1 from min_le_left _ _]
  have h2 : f x/2 ≤ f y := by
    linarith [hh.1, show ε ≤ f x/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have h3 : f x - η/2 ≤ f y := by
    linarith [hh.1, show ε ≤ η/2 from (min_le_right _ _).trans (min_le_right _ _)]
  have hp : prim f r - prim f l ≤ b := by
    rw [← (eq_div_iff hw0.ne').mp he, mul_comm]
    exact (mul_le_mul_of_nonneg_left h1 hw0.le).trans
      ((le_div_iff₀ (by positivity : 0 < f x + 1)).mp (le_min_iff.mp hw).2)
  have hh' : f y * (prim f r - prim f l) ≤ η/2 := by
    refine (mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ f y)).trans ?_
    refine (mul_le_mul_of_nonneg_right h1 hb.le).trans ?_
    have := (le_div_iff₀ (by positivity : 0 < 2*(f x+1))).mp
      (show b ≤ η/(2*(f x+1)) from min_le_right _ _)
    linarith
  exact ⟨hp.trans (min_le_left _ _), he ▸ h2, by
    rw [mul_div_right_comm, ← he]
    linarith⟩

end OracleCount.Information
