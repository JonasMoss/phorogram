module

public import TameBins.ExampleEnds
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Cauchy

/-!
# The normal and Cauchy densities are in the class
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ} {l : Filter ℝ} {x : ℝ}

/-! ## Checking a piece from a formula -/

theorem deriv_eq_of_eqOn {g g₁ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : EqOn f g U)
    (h1 : ∀ y ∈ U, HasDerivAt g (g₁ y) y) : EqOn (deriv f) g₁ U := fun y hy => by
  rw [(hf.eventuallyEq_of_mem (hU.mem_nhds hy)).deriv_eq, (h1 y hy).deriv]

/-- A point near which `f` is given by a formula `g` with known derivatives. -/
theorem Bent.of_eqOn {g g₁ g₂ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U) (hf : EqOn f g U)
    (h1 : ∀ y ∈ U, HasDerivAt g (g₁ y) y) (h2 : ∀ y ∈ U, HasDerivAt g₁ (g₂ y) y)
    (hs : ContDiffAt ℝ 2 g x) (h0 : 0 < g x) (h : g₁ x ≠ 0) (h' : g₂ x ≠ 0) : Bent f x := by
  have hd := deriv_eq_of_eqOn hU hf h1
  have hd2 := deriv_eq_of_eqOn hU hd h2
  exact ⟨by rwa [hf hx], hs.congr_of_eventuallyEq (hf.eventuallyEq_of_mem (hU.mem_nhds hx)),
    by rwa [hd hx], Or.inl (by rwa [hd2 hx])⟩

theorem tendsto_abs_line (hl : l = atTop ∨ l = atBot) : Tendsto (fun x : ℝ => |x|) l atTop := by
  rcases hl with rfl | rfl
  exacts [tendsto_abs_atTop_atTop, tendsto_abs_atBot_atTop]

/-- Far out `|x - a| ≥ |x| / 2`. -/
theorem half_le_abs_sub (hl : l = atTop ∨ l = atBot) (a : ℝ) :
    ∀ᶠ x in l, 1 ≤ |x| ∧ |x| / 2 ≤ |x - a| := by
  filter_upwards [(tendsto_abs_line hl).eventually_ge_atTop 1,
    (tendsto_abs_line hl).eventually_ge_atTop (2 * |a|)] with x h1 h2
  exact ⟨h1, by linarith [abs_sub_abs_le_abs_sub x a]⟩

theorem inv_cube_le {a : ℝ} (h1 : 1 ≤ |x|) (h2 : |x| / 2 ≤ |x - a|) :
    (|x - a| ^ 3)⁻¹ ≤ 8 * |x| ^ (-3 : ℝ) := by
  have h0 : 0 < |x| := one_pos.trans_le h1
  have e : |x| ^ (-3 : ℝ) = (|x| ^ 3)⁻¹ := by
    rw [Real.rpow_neg h0.le]; norm_cast
  calc (|x - a| ^ 3)⁻¹ ≤ ((|x| / 2) ^ 3)⁻¹ := by gcongr
    _ = _ := by rw [e]; field_simp; norm_num

/-! ## The normal density -/

section Normal
variable {μ : ℝ} {v : ℝ≥0}

theorem normal_deriv (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) (-((x - μ) / v) * gaussianPDFReal μ v x) x := by
  rw [gaussianPDFReal_def]
  have h1 : HasDerivAt (fun x : ℝ => -(x - μ) ^ 2 / (2 * v)) (-((x - μ) / v)) x := by
    have := ((((hasDerivAt_id x).sub_const μ).pow 2).neg).div_const (2 * (v : ℝ))
    refine this.congr_deriv ?_
    simp only [id]
    push_cast
    ring_nf
  refine (h1.exp.const_mul _).congr_deriv ?_
  ring

theorem normal_deriv2 (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (fun x => -((x - μ) / v) * gaussianPDFReal μ v x)
      ((((x - μ) / v) ^ 2 - 1 / v) * gaussianPDFReal μ v x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -((x - μ) / v)) (-(1 / v)) x :=
    (((hasDerivAt_id x).sub_const μ).div_const (v : ℝ)).neg
  exact (h1.mul (normal_deriv μ v x)).congr_deriv (by ring)

theorem normal_end (hv : v ≠ 0) (hl : l = atTop ∨ l = atBot) :
    GoodEnd (gaussianPDFReal μ v) l fun x => |x| := by
  have hv' : (0 : ℝ) < v := by positivity
  have hd : deriv (gaussianPDFReal μ v) = fun x => -((x - μ) / v) * gaussianPDFReal μ v x :=
    funext fun x => (normal_deriv μ v x).deriv
  have habs : ∀ x, |deriv (gaussianPDFReal μ v) x| = |x - μ| / v * gaussianPDFReal μ v x := by
    intro x
    rw [hd, abs_mul, abs_neg, abs_div, abs_of_pos hv', abs_of_pos (gaussianPDFReal_pos μ v x hv)]
  refine .of_top (Or.inl ⟨hl, rfl⟩) ?_ ?_
  · refine tendsto_atTop_mono' l ?_ ((tendsto_abs_line hl).atTop_div_const
      (by positivity : (0 : ℝ) < 2 * v))
    filter_upwards [half_le_abs_sub hl μ] with x ⟨h1, h2⟩
    have h3 := gaussianPDFReal_pos μ v x hv
    have : order (gaussianPDFReal μ v) (fun x => |x|) x = |x| * |x - μ| / v := by
      simp only [order, habs]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) hv']
    have : |x| ≤ |x| * |x - μ| * 2 := by nlinarith [abs_nonneg x]
    nlinarith
  · refine integrableAt_of_decay (C := (√(2 * Real.pi * v))⁻¹ * (8 * v) * 8) hl ?_
    filter_upwards [half_le_abs_sub hl μ] with x ⟨h1, h2⟩
    have hy : 0 < |x - μ| := by linarith
    have h3 : Real.exp (-(x - μ) ^ 2 / (2 * v)) ≤ 8 * v ^ 2 / |x - μ| ^ 4 := by
      have h4 := Real.pow_div_factorial_le_exp ((x - μ) ^ 2 / (2 * v)) (by positivity) 2
      rw [neg_div, Real.exp_neg, ← inv_div (|x - μ| ^ 4) (8 * (v : ℝ) ^ 2)]
      refine inv_anti₀ (by positivity) (le_trans (le_of_eq ?_) h4)
      rw [show |x - μ| ^ 4 = (x - μ) ^ 4 from Even.pow_abs ⟨2, rfl⟩ _]
      norm_num [Nat.factorial]
      field_simp
      norm_num
    rw [habs, gaussianPDFReal]
    calc |x - μ| / v * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v)))
        ≤ |x - μ| / v * ((√(2 * Real.pi * v))⁻¹ * (8 * v ^ 2 / |x - μ| ^ 4)) := by gcongr
      _ = (√(2 * Real.pi * v))⁻¹ * (8 * v) * (|x - μ| ^ 3)⁻¹ := by field_simp
      _ ≤ (√(2 * Real.pi * v))⁻¹ * (8 * v) * (8 * |x| ^ (-3 : ℝ)) := by
          gcongr; exact inv_cube_le h1 h2
      _ = _ := by ring

/-- **Example 2.** Every normal density is in the class. -/
theorem normal_inClass (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Shape (gaussianPDFReal μ v) ∧ LogShape (gaussianPDFReal μ v) ∧ GapEnds (gaussianPDFReal μ v) ∧
      IsDomain (gaussianPDFReal μ v) univ := by
  have hv' : (0 : ℝ) < v := by positivity
  have hs : ContDiff ℝ 2 (gaussianPDFReal μ v) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hf : Density (gaussianPDFReal μ v) := ⟨measurable_gaussianPDFReal μ v,
    gaussianPDFReal_nonneg μ v, integrable_gaussianPDFReal μ v,
    integral_gaussianPDFReal_eq_one μ hv⟩
  have hb : ∀ x ∉ ({μ, μ + √v, μ - √v} : Finset ℝ), Bent (gaussianPDFReal μ v) x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine Bent.of_eqOn isOpen_univ (mem_univ x) (fun _ _ => rfl) (fun y _ => normal_deriv μ v y)
      (fun y _ => normal_deriv2 μ v y) hs.contDiffAt (gaussianPDFReal_pos μ v x hv)
      (mul_ne_zero (neg_ne_zero.2 (div_ne_zero (sub_ne_zero.2 hx.1) hv'.ne'))
        (gaussianPDFReal_pos μ v x hv).ne')
      (mul_ne_zero (fun h => ?_) (gaussianPDFReal_pos μ v x hv).ne')
    have h4 : (x - μ) ^ 2 = √v ^ 2 := by
      rw [Real.sq_sqrt hv'.le]
      field_simp at h
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact hx.2.1 (by linarith)
    · exact hx.2.2 (by linarith)
  obtain ⟨h1, h2, h3⟩ := inClass hf _ (fun x hx => Or.inr (hb x hx))
    (normal_end hv (Or.inl rfl)) (normal_end hv (Or.inr rfl)) fun z _ =>
      ⟨.of_smooth (Or.inl rfl) (hs.contDiffAt.of_le (by norm_num)) (gaussianPDFReal_pos μ v z hv),
        .of_smooth (Or.inr rfl) (hs.contDiffAt.of_le (by norm_num)) (gaussianPDFReal_pos μ v z hv)⟩
  exact ⟨h1, h2, h3, isDomain_univ _⟩

end Normal

/-! ## The Cauchy density -/

section Cauchy
variable {a : ℝ} {γ : ℝ≥0}

theorem cauchy_deriv (hγ : γ ≠ 0) (x : ℝ) : HasDerivAt (cauchyPDFReal a γ)
    (Real.pi⁻¹ * γ * (-(2 * (x - a)) / ((x - a) ^ 2 + γ ^ 2) ^ 2)) x := by
  have h0 : (x - a) ^ 2 + (γ : ℝ) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => (x - a) ^ 2 + (γ : ℝ) ^ 2) (2 * (x - a)) x := by
    simpa using (((hasDerivAt_id x).sub_const a).pow 2).add_const ((γ : ℝ) ^ 2)
  exact (h1.inv h0).const_mul _

theorem cauchy_deriv2 (hγ : γ ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => Real.pi⁻¹ * γ * (-(2 * (x - a)) / ((x - a) ^ 2 + (γ : ℝ) ^ 2) ^ 2))
      (Real.pi⁻¹ * γ * ((6 * (x - a) ^ 2 - 2 * (γ : ℝ) ^ 2) /
        ((x - a) ^ 2 + (γ : ℝ) ^ 2) ^ 3)) x := by
  have h0 : (x - a) ^ 2 + (γ : ℝ) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => (x - a) ^ 2 + (γ : ℝ) ^ 2) (2 * (x - a)) x := by
    simpa using (((hasDerivAt_id x).sub_const a).pow 2).add_const ((γ : ℝ) ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => -(2 * (x - a))) (-(2 * 1)) x :=
    (((hasDerivAt_id x).sub_const a).const_mul 2).neg
  refine ((h2.div (h1.pow 2) (pow_ne_zero 2 h0)).const_mul _).congr_deriv ?_
  push_cast
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem cauchy_end (hγ : γ ≠ 0) (hl : l = atTop ∨ l = atBot) :
    GoodEnd (cauchyPDFReal a γ) l fun x => |x| := by
  have hγ' : (0 : ℝ) < γ := by positivity
  have habs : ∀ x, |deriv (cauchyPDFReal a γ) x| =
      Real.pi⁻¹ * γ * (2 * |x - a| / ((x - a) ^ 2 + (γ : ℝ) ^ 2) ^ 2) := fun x => by
    rw [(cauchy_deriv hγ x).deriv, abs_mul (Real.pi⁻¹ * γ), abs_div, abs_neg, abs_mul 2,
      abs_of_pos (by positivity : 0 < Real.pi⁻¹ * γ), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < ((x - a) ^ 2 + (γ : ℝ) ^ 2) ^ 2)]
  refine .of_order (L := 2) (Or.inl ⟨hl, rfl⟩) (by norm_num) ?_ ?_
  · have hw : Tendsto (fun x => (x - a)⁻¹) l (𝓝 0) := by
      rcases hl with rfl | rfl
      · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
      · exact tendsto_inv_atBot_zero.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id)
    have hc : Tendsto (fun w : ℝ => 2 * |1 + a * w| / (1 + (γ : ℝ) ^ 2 * w ^ 2)) (𝓝 0) (𝓝 2) := by
      have : ContinuousAt (fun w : ℝ => 2 * |1 + a * w| / (1 + (γ : ℝ) ^ 2 * w ^ 2)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa [ContinuousAt] using this
    refine (hc.comp hw).congr' ?_
    filter_upwards [half_le_abs_sub hl a] with x ⟨h1, h2⟩
    have hy : x - a ≠ 0 := abs_pos.1 (by linarith)
    have e1 : 1 + a * (x - a)⁻¹ = x * (x - a)⁻¹ := by field_simp; ring
    simp only [order, habs, Function.comp, cauchyPDFReal]
    rw [e1, abs_mul, abs_inv, ← sq_abs (x - a), inv_pow, ← sq_abs (x - a)]
    have hy' : |x - a| ≠ 0 := abs_ne_zero.2 hy
    field_simp
  · refine integrableAt_of_decay (C := Real.pi⁻¹ * γ * 2 * 8) hl ?_
    filter_upwards [half_le_abs_sub hl a] with x ⟨h1, h2⟩
    have hy : 0 < |x - a| := by linarith
    rw [habs]
    calc Real.pi⁻¹ * γ * (2 * |x - a| / ((x - a) ^ 2 + (γ : ℝ) ^ 2) ^ 2)
        ≤ Real.pi⁻¹ * γ * (2 * |x - a| / (|x - a| ^ 2) ^ 2) := by
          gcongr; rw [sq_abs]; nlinarith
      _ = Real.pi⁻¹ * γ * 2 * (|x - a| ^ 3)⁻¹ := by field_simp
      _ ≤ Real.pi⁻¹ * γ * 2 * (8 * |x| ^ (-3 : ℝ)) := by gcongr; exact inv_cube_le h1 h2
      _ = _ := by ring

/-- **Example 4.** Every Cauchy density is in the class. -/
theorem cauchy_inClass (a : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    Shape (cauchyPDFReal a γ) ∧ LogShape (cauchyPDFReal a γ) ∧ GapEnds (cauchyPDFReal a γ) ∧
      IsDomain (cauchyPDFReal a γ) univ := by
  have hγ' : (0 : ℝ) < γ := by positivity
  have hs : ∀ x, ContDiffAt ℝ 2 (cauchyPDFReal a γ) x := fun x => by
    have h0 : (x - a) ^ 2 + (γ : ℝ) ^ 2 ≠ 0 := by positivity
    exact contDiffAt_const.mul (ContDiffAt.inv (by fun_prop) h0)
  have hf : Density (cauchyPDFReal a γ) := ⟨measurable_cauchyPDFReal a γ,
    fun x => (cauchyPDF_pos a hγ x).le, integrable_cauchyPDFReal a,
    integral_cauchyPDFReal_eq_one a hγ⟩
  have hb : ∀ x ∉ ({a, a + γ / √3, a - γ / √3} : Finset ℝ), Bent (cauchyPDFReal a γ) x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h0 : 0 < (x - a) ^ 2 + (γ : ℝ) ^ 2 := by positivity
    refine Bent.of_eqOn isOpen_univ (mem_univ x) (fun _ _ => rfl) (fun y _ => cauchy_deriv hγ y)
      (fun y _ => cauchy_deriv2 hγ y) (hs x) (cauchyPDF_pos a hγ x)
      (mul_ne_zero (by positivity) (div_ne_zero (neg_ne_zero.2
        (mul_ne_zero two_ne_zero (sub_ne_zero.2 hx.1))) (by positivity)))
      (mul_ne_zero (by positivity) (div_ne_zero (fun h => ?_) (by positivity)))
    have h4 : (x - a) ^ 2 = (γ / √3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact hx.2.1 (by linarith)
    · exact hx.2.2 (by linarith)
  obtain ⟨h1, h2, h3⟩ := inClass hf _ (fun x hx => Or.inr (hb x hx))
    (cauchy_end hγ (Or.inl rfl)) (cauchy_end hγ (Or.inr rfl)) fun z _ =>
      ⟨.of_smooth (Or.inl rfl) ((hs z).of_le (by norm_num)) (cauchyPDF_pos a hγ z),
        .of_smooth (Or.inr rfl) ((hs z).of_le (by norm_num)) (cauchyPDF_pos a hγ z)⟩
  exact ⟨h1, h2, h3, isDomain_univ _⟩

end Cauchy

end TameBins
