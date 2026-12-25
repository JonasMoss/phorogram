module

public import TameBins.NormalPlainMoment
public import TameBins.NamedMain
public import TameBins.SparseEndsChart
import Mathlib.Tactic

/-!
# The normal limit for named densities

The constant `limitVar` is the same for all densities. For the normal, Cauchy, exponential, gamma and
beta densities (without the uniform one), the least and the greatest count, centred at their means
and divided by `√n`, both converge to `N(0, limitVar)` (`ClassicLimit`). For the uniform densities
the least count has the limit 0 and the greatest count the limit `R - √(π/2)`, where `R` has the
Rayleigh law. For the density with the heights 1/2 on [0,1) and 1/4 on [1,3] there are two such
terms. `D` is any closed interval that contains the support.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ} {D : Set ℝ}

/-- The variance in the normal limit. -/
def limitVar : ℝ≥0 := normalLimit_plain.choose

theorem limitVar_pos : 0 < limitVar := normalLimit_plain.choose_spec.1

theorem hasNormalLimit (hf : Shape f) (hD : IsDomain f D) (hc : NoCritical f) :
    HasNormalLimit limitVar f D := normalLimit_plain.choose_spec.2 f D hf hD hc

theorem classicLimit (hf : Shape f) (hD : IsDomain f D) (hc : NoCritical f)
    (h0 : Flats f fun k : Fin 0 => k.elim0) : ClassicLimit limitVar f D :=
  (hasNormalLimit hf hD hc).classic hf h0

/-- **The normal limit under two moment conditions**, with one constant for all densities. -/
theorem normalLimit_of_moments {q r : ℝ} (hf : Shape f) (hD : IsDomain f D) (hq : 0 < q)
    (h1 : Integrable fun x => |x| ^ q * f x) (hr : 0 < r) (h2 : Integrable fun x => f x ^ (1 + r)) :
    HasNormalLimit limitVar f D := hasNormalLimit hf hD (noCritical_of_moments hf hq h1 hr h2)

/-! ## Normal and Cauchy densities -/

/-- No critical end and no flat interval. -/
theorem normal_plain (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NoCritical (gaussianPDFReal μ v) ∧ Flats (gaussianPDFReal μ v) fun k : Fin 0 => k.elim0 := by
  have hf := (normal_inClass μ hv).1
  have hb : ∀ x, gaussianPDFReal μ v x ≤ (√(2 * Real.pi * v))⁻¹ := fun x => by
    rw [gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  refine ⟨noCritical_of_bounded hf hb one_pos ?_, normal_flats μ hv _⟩
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal μ v) := by
    simpa using (memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable_norm_rpow'
  rw [gaussianReal_of_var_ne_zero μ hv, integrable_withDensity_iff (measurable_gaussianPDF μ v)
    (.of_forall fun x => gaussianPDF_lt_top)] at h1
  simpa [toReal_gaussianPDF] using h1

/-- **The normal densities.** -/
theorem normal_classicLimit (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hD : IsDomain (gaussianPDFReal μ v) D) :
    ClassicLimit limitVar (gaussianPDFReal μ v) D :=
  classicLimit (normal_inClass μ hv).1 hD (normal_plain μ hv).1 (normal_plain μ hv).2

/-- No critical end and no flat interval. -/
theorem cauchy_plain (a : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    NoCritical (cauchyPDFReal a γ) ∧ Flats (cauchyPDFReal a γ) fun k : Fin 0 => k.elim0 := by
  have hf := (cauchy_inClass a hγ).1
  have hγ' : (0 : ℝ) < γ := by positivity
  set K := 2 + 2 * (1 + |a|) ^ 2 / (γ : ℝ) ^ 2 with hK
  have key (x : ℝ) : ((x - a) ^ 2 + (γ : ℝ) ^ 2)⁻¹ ≤ K * ((1 + |x|) ^ 2)⁻¹ := by
    have h1 : (1 + |x|) ^ 2 ≤ K * ((x - a) ^ 2 + (γ : ℝ) ^ 2) := by
      have h2 : |x| ≤ |x - a| + |a| := by simpa using abs_add_le (x - a) a
      have h3 : (1 + |x|) ^ 2 ≤ ((1 + |a|) + |x - a|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h4 : K * ((x - a) ^ 2 + (γ : ℝ) ^ 2) = 2 * (x - a) ^ 2 + 2 * (γ : ℝ) ^ 2 +
          2 * (1 + |a|) ^ 2 / (γ : ℝ) ^ 2 * (x - a) ^ 2 + 2 * (1 + |a|) ^ 2 := by
        rw [hK]; field_simp; ring
      have h5 : 0 ≤ 2 * (1 + |a|) ^ 2 / (γ : ℝ) ^ 2 * (x - a) ^ 2 := by positivity
      rw [h4]
      nlinarith [sq_abs (x - a), sq_nonneg ((1 + |a|) - |x - a|)]
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨noCritical_of_bounded (B := Real.pi⁻¹ * γ * (K * 1)) hf (fun x => ?_)
    one_half_pos ?_, flats_of_slope {a} (fun x hx => .inl ?_) _⟩
  · rw [cauchyPDFReal]
    gcongr
    refine (key x).trans ?_
    gcongr
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg x]))
  · have h1 := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
      (by simp; norm_num)).const_mul (Real.pi⁻¹ * γ * K)
    have hm := hf.density.meas
    refine h1.mono' (by fun_prop) (.of_forall fun x => ?_)
    have h0 := hf.density.nonneg x
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, cauchyPDFReal]
    calc |x| ^ (1 / 2 : ℝ) * (Real.pi⁻¹ * γ * ((x - a) ^ 2 + (γ : ℝ) ^ 2)⁻¹)
        ≤ (1 + |x|) ^ (1 / 2 : ℝ) * (Real.pi⁻¹ * γ * (K * ((1 + |x|) ^ 2)⁻¹)) := by
          gcongr
          · linarith
          · exact key x
      _ = Real.pi⁻¹ * γ * K * ((1 + |x|) ^ (1 / 2 : ℝ) * ((1 + |x|) ^ 2)⁻¹) := by ring
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
          norm_num
  · rw [(cauchy_deriv hγ x).deriv]
    have h2 := sub_ne_zero.2 (Finset.mem_singleton.not.1 hx)
    exact mul_ne_zero (by positivity) (div_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity))

/-- **The Cauchy densities.** They have no mean. -/
theorem cauchy_classicLimit (a : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (hD : IsDomain (cauchyPDFReal a γ) D) :
    ClassicLimit limitVar (cauchyPDFReal a γ) D :=
  classicLimit (cauchy_inClass a hγ).1 hD (cauchy_plain a hγ).1 (cauchy_plain a hγ).2

/-! ## Gamma and beta densities -/

/-- No critical end and no flat interval. -/
theorem gamma_plain {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    NoCritical (gammaPDFReal a r) ∧ Flats (gammaPDFReal a r) fun k : Fin 0 => k.elim0 := by
  have hf := (gamma_inClass ha hr).1
  have G {a : ℝ} (ha : 0 < a) : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have cases {P : ℝ → Prop} (h0 : ∀ x < 0, P x) (h1 : ∀ x, 0 < x → P x) : ∀ᵐ x, P x := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
    exacts [h0 x h, h1 x h]
  refine ⟨noCritical_of_moments hf one_pos ?_ ha ?_,
    flats_of_slope {0, (a - 1) / r} (fun x hx => ?_) _⟩
  · refine ((gamma_density (show 0 < a + 1 by linarith) hr).integrable.const_mul
      (r ^ a / Real.Gamma a * (Real.Gamma (a + 1) / r ^ (a + 1)))).congr
        (cases (fun x hx => ?_) fun x hx => ?_)
    · simp [gamma_of_neg hx]
    · have h1 : x ^ (a + 1 - 1) = x * x ^ (a - 1) := by
        rw [show a + 1 - 1 = 1 + (a - 1) by ring, Real.rpow_add hx, Real.rpow_one]
      have h2 := G (show 0 < a + 1 by linarith)
      beta_reduce
      rw [gamma_eqOn _ _ hx, gamma_eqOn _ _ hx, gammaTail, gammaTail, h1, Real.rpow_one,
        abs_of_pos hx]
      field_simp
  · have ha2 : 0 < a ^ 2 := by positivity
    have hr2 : 0 < r * (1 + a) := by positivity
    refine ((gamma_density ha2 hr2).integrable.const_mul ((r ^ a / Real.Gamma a) ^ (1 + a) *
      (Real.Gamma (a ^ 2) / (r * (1 + a)) ^ (a ^ 2)))).congr (cases (fun x hx => ?_) fun x hx => ?_)
    · simp [gamma_of_neg hx, Real.zero_rpow (show 1 + a ≠ 0 by positivity)]
    · have h2 := G ha2
      have h3 := Real.Gamma_pos_of_pos ha
      have h4 : (r * (1 + a)) ^ (a ^ 2) ≠ 0 := by positivity
      have h5 : (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) ^ (1 + a) =
          (r ^ a / Real.Gamma a) ^ (1 + a) * x ^ (a ^ 2 - 1) * Real.exp (-(r * (1 + a) * x)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le, ← Real.exp_mul,
          show (a - 1) * (1 + a) = a ^ 2 - 1 by ring,
          show -(r * x) * (1 + a) = -(r * (1 + a) * x) by ring]
      beta_reduce
      rw [gamma_eqOn _ _ hx, gamma_eqOn _ _ hx, gammaTail, gammaTail, h5]
      field_simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h | h
    · exact .inr (gamma_of_neg h)
    · refine .inl ?_
      rw [gamma_deriv a r h]
      refine mul_ne_zero (gamma_eqOn a r h ▸ gammaTail_pos ha hr h).ne' fun h1 => hx.2 ?_
      rw [sub_eq_zero, div_eq_iff h.ne'] at h1
      rw [h1]; field_simp

/-- **The gamma densities**, for all shapes and rates. -/
theorem gamma_classicLimit {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hD : IsDomain (gammaPDFReal a r) D) :
    ClassicLimit limitVar (gammaPDFReal a r) D :=
  classicLimit (gamma_inClass ha hr).1 hD (gamma_plain ha hr).1 (gamma_plain ha hr).2

/-- **The exponential densities.** -/
theorem exponential_classicLimit {r : ℝ} (hr : 0 < r) (hD : IsDomain (exponentialPDFReal r) D) :
    ClassicLimit limitVar (exponentialPDFReal r) D := gamma_classicLimit one_pos hr hD

/-- No critical end and no flat interval. -/
theorem beta_plain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α ≠ 1 ∨ β ≠ 1) :
    NoCritical (betaPDFReal α β) ∧ Flats (betaPDFReal α β) fun k : Fin 0 => k.elim0 := by
  have hf := (beta_inClass hα hβ).1
  have hd := hf.density
  have hm := hd.meas
  set q := min α β
  have hq : 0 < q := lt_min hα hβ
  have exp_pos {s : ℝ} (hs : 0 < s) (h : q ≤ s) : 0 < (s - 1) * (1 + q) + 1 := by
    rcases le_or_gt 1 s with h1 | h1
    · have := mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 1 + q)
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left h (sub_pos.2 h1).le, mul_pos hs hs]
  have hα' := exp_pos hα (min_le_left _ _)
  have hβ' := exp_pos hβ (min_le_right _ _)
  refine ⟨noCritical_of_moments hf one_pos ?_ hq ?_,
    flats_of_slope {0, 1, (α - 1) / (α - 1 + (β - 1))} (fun x hx => ?_) _⟩
  · refine hd.integrable.mono' (by fun_prop) (.of_forall fun x => ?_)
    have h0 := hd.nonneg x
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_one]
    by_cases hx : x ≤ 0 ∨ 1 ≤ x
    · simp [beta_out hx]
    · push Not at hx
      exact mul_le_of_le_one_left h0 (by rw [abs_of_pos hx.1]; exact hx.2.le)
  · refine ((beta_density hα' hβ').integrable.const_mul ((1 / beta α β) ^ (1 + q) *
      beta ((α - 1) * (1 + q) + 1) ((β - 1) * (1 + q) + 1))).congr (.of_forall fun x => ?_)
    simp only
    by_cases hx : x ≤ 0 ∨ 1 ≤ x
    · simp [beta_out hx, Real.zero_rpow (show 1 + q ≠ 0 by positivity)]
    · push Not at hx
      have h1 : 0 < 1 - x := sub_pos.2 hx.2
      have h2 := beta_pos hα hβ
      have h3 := (beta_pos hα' hβ').ne'
      rw [beta_eqOn _ _ hx, beta_eqOn _ _ hx, betaBody, betaBody,
        Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _))
          (Real.rpow_nonneg h1.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le,
        ← Real.rpow_mul h1.le, add_sub_cancel_right, add_sub_cancel_right]
      generalize beta ((α - 1) * (1 + q) + 1) ((β - 1) * (1 + q) + 1) = B at h3 ⊢
      field_simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    by_cases h0 : x ≤ 0 ∨ 1 ≤ x
    · exact .inr (beta_out h0)
    · push Not at h0
      refine .inl ?_
      rw [beta_deriv α β h0]
      refine mul_ne_zero (betaPDFReal_pos h0.1 h0.2 hα hβ).ne' fun h1 => ?_
      have h2 : 1 - x ≠ 0 := (sub_pos.2 h0.2).ne'
      have h3 := h0.1.ne'
      field_simp at h1
      have h4 : α - 1 = x * (α - 1 + (β - 1)) := by linarith
      by_cases h5 : α - 1 + (β - 1) = 0
      · rw [h5, mul_zero] at h4
        rcases h with h | h
        · exact h (by linarith)
        · exact h (by linarith)
      · exact hx.2.2 ((eq_div_iff h5).2 h4.symm)

/-- **The beta densities**, for all parameters but (1,1). -/
theorem beta_classicLimit {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α ≠ 1 ∨ β ≠ 1)
    (hD : IsDomain (betaPDFReal α β) D) : ClassicLimit limitVar (betaPDFReal α β) D :=
  classicLimit (beta_inClass hα hβ).1 hD (beta_plain hα hβ h).1
    (beta_plain hα hβ h).2

/-! ## Step functions -/

/-- A density in the class that is locally constant off a finite set is a step function. -/
theorem isStep_of_local (hf : Shape f) (Z : Finset ℝ) (h : ∀ x ∉ Z, ∃ c, ∀ᶠ y in 𝓝 x, f y = c) :
    IsStep f := by
  obtain ⟨Z', hZ⟩ := hf.pieces
  refine ⟨Z', fun a b hab hb => ?_⟩
  rcases hZ a b hab hb with h1 | h1 | h1
  · exact .inl h1
  · exact .inr h1
  · obtain ⟨x, hx, hx'⟩ := ((Ioo_infinite hab).sdiff Z.finite_toSet).nonempty
    obtain ⟨c, hc⟩ := h x hx'
    exact (h1.slope x hx ((hasDerivAt_const x c).congr_of_eventuallyEq hc).deriv).elim

theorem IsStep.noCritical (hs : IsStep f) : NoCritical f := fun e he => by
  obtain ⟨U, hU, -, -, hn, -⟩ := Zone.Calc.nice_near he
  have := (Zone.Calc.isEnd e).side.neBot
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hU
  exact (hn.slope x hx (hs.deriv_eq_zero x)).elim

/-- **The step functions**: only the flat intervals count. -/
theorem step_limit (hf : Shape f) (hD : IsDomain f D) (hs : IsStep f) {K : ℕ} {J : Fin K → Set ℝ}
    (hJ : Flats f J) : ConvergesTo f (centred (least f D) f) (Measure.dirac 0) ∧
    ConvergesTo f (centred (greatest f D) f) ((Measure.pi fun _ : Fin K => rayleigh).map fun z =>
      ∑ k, √((law f).real (J k)) * (z k - √(Real.pi / 2))) :=
  (hasNormalLimit hf hD hs.noCritical).of_flat (slopeMass_eq_zero hs.deriv_eq_zero) hJ

/-- The two limits for a uniform density. -/
def UniformLimit (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ConvergesTo f (centred (least f D) f) (Measure.dirac 0) ∧
    ConvergesTo f (centred (greatest f D) f) (rayleigh.map fun z => z - √(Real.pi / 2))

/-- A uniform density is a step function with one flat interval, which has all of the mass. -/
theorem uniform_facts {a b c : ℝ} (hf : Density f) (hab : a < b) (h1 : ∀ x ∈ Ioo a b, f x = c)
    (h0 : ∀ x ∉ Icc a b, f x = 0) :
    Shape f ∧ IsStep f ∧ Flats f ![Ioo a b] ∧ (law f).real (Ioo a b) = 1 := by
  have := hf.prob
  have hloc : ∀ x ∉ ({a, b} : Finset ℝ), ∃ c, ∀ᶠ y in 𝓝 x, f y = c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h | h
    · exact ⟨0, (eventually_lt_nhds h).mono fun y hy => h0 y fun h => hy.not_ge h.1⟩
    rcases lt_or_gt_of_ne hx.2 with h' | h'
    · exact ⟨c, eventually_of_mem (Ioo_mem_nhds h h') h1⟩
    · exact ⟨0, (eventually_gt_nhds h').mono fun y hy => h0 y fun h => hy.not_ge h.2⟩
  have hS := (inClass_of_step hf {a, b} hloc).1
  -- all of the probability is in the interval
  have hm : (law f).real (Ioo a b) = 1 := by
    have h2 : ∀ᵐ x ∂law f, x ∈ Ioo a b := by
      rw [law, ae_withDensity_iff hf.meas.ennreal_ofReal]
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton a),
        compl_mem_ae_iff.2 (measure_singleton b)] with x ha hb h2
      have h3 : x ∈ Icc a b := by_contra fun h3 => h2 (by simp [h0 x h3])
      exact ⟨lt_of_le_of_ne h3.1 (Ne.symm ha), lt_of_le_of_ne h3.2 hb⟩
    exact (measureReal_congr (eventuallyEqSet_univ.2 h2)).trans probReal_univ
  have hc : 0 < c := by
    have h2 : 0 ≤ c := h1 _ (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Ioo a b) ▸ hf.nonneg _
    refine lt_of_le_of_ne h2 fun h3 => ?_
    rw [Sparse.Ends.law_real hf measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo h1,
      ← h3] at hm
    simp at hm
  refine ⟨hS, isStep_of_local hS _ hloc, ?_, hm⟩
  refine ⟨fun k => by simpa using isFlat_Ioo hab hc h1,
    fun S hS => ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨d, hd, h⟩ := hS.sides
  intro x hx
  constructor
  · by_contra h2
    refine hd.ne' (eq_of_near (h x hx).1 ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    exact h0 y fun h' => h2 (h'.1.trans_lt hy)
  · by_contra h2
    refine hd.ne' (eq_of_near (h x hx).2 ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    exact h0 y fun h' => h2 (hy.trans_le h'.2)

/-- **The uniform densities.** The values at the ends of the interval do not matter. -/
theorem uniform_limit {a b c : ℝ} (hf : Density f) (hab : a < b) (h1 : ∀ x ∈ Ioo a b, f x = c)
    (h0 : ∀ x ∉ Icc a b, f x = 0) (hD : IsDomain f D) : UniformLimit f D := by
  obtain ⟨hS, hs, hJ, hm⟩ := uniform_facts hf hab h1 h0
  obtain ⟨g1, g2⟩ := step_limit hS hD hs hJ
  refine ⟨g1, ?_⟩
  have e : (Measure.pi fun _ : Fin 1 => rayleigh).map (fun z => z 0) = rayleigh :=
    (measurePreserving_eval (fun _ : Fin 1 => rayleigh) 0).map_eq
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, hm] using g2

/-- The uniform density on `[a,b]`. -/
def uniformOn (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator fun _ => (b - a)⁻¹

theorem uniformOn_density {a b : ℝ} (hab : a < b) : Density (uniformOn a b) := by
  have h0 := sub_pos.2 hab
  refine ⟨measurable_const.indicator measurableSet_Icc,
    indicator_nonneg fun _ _ => (inv_pos.2 h0).le,
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)), ?_⟩
  rw [uniformOn, integral_indicator measurableSet_Icc]
  simp [hab.le, h0.ne']

theorem uniformOn_limit {a b : ℝ} (hab : a < b) (hD : IsDomain (uniformOn a b) D) :
    UniformLimit (uniformOn a b) D := uniform_limit (uniformOn_density hab) hab
  (fun _ hx => indicator_of_mem (Ioo_subset_Icc_self hx) _) (fun _ hx => indicator_of_notMem hx _) hD

/-- The beta density with the parameters (1,1) is uniform. -/
theorem beta_one_limit (hD : IsDomain (betaPDFReal 1 1) D) : UniformLimit (betaPDFReal 1 1) D := by
  refine uniform_limit (c := 1) (beta_density one_pos one_pos) one_pos (fun x hx => ?_)
    (fun x hx => beta_out ?_) hD
  · rw [beta_eqOn _ _ hx, betaBody]
    simp [beta, show (1 : ℝ) + 1 = 2 by norm_num]
  · by_contra! h
    exact hx ⟨h.1.le, h.2.le⟩

/-- Both intervals have the probability 1/2. -/
theorem twoStep_mass : (law twoStep).real (Ioo 0 1) = 1 / 2 ∧
    (law twoStep).real (Ioo 1 3) = 1 / 2 := by
  have hd := twoStep_inClass.1.density
  constructor
  · rw [Sparse.Ends.law_real hd measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo
      fun x hx => twoStep_left (Ioo_subset_Ico_self hx)]
    simp
  · rw [Sparse.Ends.law_real hd measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo
      fun x hx => twoStep_right (Ioo_subset_Icc_self hx)]
    simp; norm_num

/-- **Two steps**: the heights 1/2 on [0,1) and 1/4 on [1,3]. Both intervals have the probability
1/2, and the limit of the greatest count has two independent Rayleigh terms. -/
theorem twoStep_limit (hD : IsDomain twoStep D) :
    ConvergesTo twoStep (centred (least twoStep D) twoStep) (Measure.dirac 0) ∧
    ConvergesTo twoStep (centred (greatest twoStep D) twoStep)
      ((rayleigh.prod rayleigh).map fun z => √(1 / 2) * (z.1 - √(Real.pi / 2)) +
        √(1 / 2) * (z.2 - √(Real.pi / 2))) := by
  have hS := twoStep_inClass.1
  obtain ⟨g1, g2⟩ := step_limit hS hD
    (isStep_of_local hS {0, 1, 3} fun x hx => twoStep_local hx) twoStep_flats
  refine ⟨g1, ?_⟩
  obtain ⟨m1, m2⟩ := twoStep_mass
  have e : (Measure.pi fun _ : Fin 2 => rayleigh).map (fun z => (z 0, z 1)) =
      rayleigh.prod rayleigh := (measurePreserving_finTwoArrow rayleigh).map_eq
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, Fin.sum_univ_two, m1, m2] using g2

/-! ## What is not covered -/

/-- The tail `1/(x log² x)` is critical, so the theorem says nothing on it. -/
theorem logSq_critical : ¬ NoCritical logSq := by
  intro h
  obtain ⟨h1, -, -, -, h3⟩ := logSq_inClass
  have hu := Real.tendsto_log_atTop.comp tendsto_abs_atTop_atTop
  have ho : Tendsto (order logSq fun x => |x|) atTop (𝓝 1) := by
    have h4 := h3.mul (tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop.comp hu))
    rw [mul_zero] at h4
    have h5 : Tendsto (fun x => order logSq (fun x => |x|) x - 1) atTop (𝓝 0) := by
      refine h4.congr' ?_
      filter_upwards [hu.eventually_gt_atTop 0] with x hx
      have : |Real.log (|x|)| ≠ 0 := abs_ne_zero.2 (ne_of_gt hx)
      simp only [Function.comp_apply]
      field_simp
    simpa using h5.add_const 1
  refine (end_kind h1 .top).elim (fun ⟨c, hc⟩ => ?_) fun he => h _ he ⟨ho, trivial⟩
  have h6 : ∀ᶠ x in atTop, order logSq (fun x => |x|) x = 0 := by
    filter_upwards [spread_line (.inl rfl) hc] with x hx
    have h7 : logSq =ᶠ[𝓝 x] fun _ => c := hx
    simp [order, h7.deriv_eq]
  exact one_ne_zero (tendsto_nhds_unique ho (tendsto_const_nhds.congr' (h6.mono fun x hx => hx.symm)))

/-! ## All in one statement -/

/-- **The normal limit for named densities**, with one variance `v` for all of them. -/
theorem named_normalLimit : ∃ v : ℝ≥0, 0 < v ∧
    (∀ (μ : ℝ) (s : ℝ≥0), s ≠ 0 → ClassicLimit v (gaussianPDFReal μ s) univ) ∧
    (∀ (a : ℝ) (γ : ℝ≥0), γ ≠ 0 → ClassicLimit v (cauchyPDFReal a γ) univ) ∧
    (∀ r : ℝ, 0 < r → ClassicLimit v (exponentialPDFReal r) (Ici 0)) ∧
    (∀ a r : ℝ, 0 < a → 0 < r → ClassicLimit v (gammaPDFReal a r) (Ici 0)) ∧
    (∀ α β : ℝ, 0 < α → 0 < β → (α ≠ 1 ∨ β ≠ 1) → ClassicLimit v (betaPDFReal α β) (Icc 0 1)) ∧
    (∀ a b : ℝ, a < b → UniformLimit (uniformOn a b) (Icc a b)) :=
  ⟨limitVar, limitVar_pos, fun μ _ hs => normal_classicLimit μ hs (isDomain_univ _),
    fun a _ hγ => cauchy_classicLimit a hγ (isDomain_univ _),
    fun _ hr => exponential_classicLimit hr (gamma_inClass one_pos hr).2.2.2,
    fun _ _ ha hr => gamma_classicLimit ha hr (gamma_inClass ha hr).2.2.2,
    fun _ _ hα hβ h => beta_classicLimit hα hβ h (beta_inClass hα hβ).2.2.2,
    fun _ _ hab => uniformOn_limit hab
      (isDomain_indicator isClosed_Icc ordConnected_Icc le_rfl)⟩

end TameBins
