import PricedTree.GridLaw
import Mathlib.Analysis.Convex.Deriv

/-! Lower bounds for the law of Z², one short interval at a time. The density
p(y) = exp(-y/2)/√(2πy) lies above its tangents, so the mass of an interval is at least its
length times the density in the middle. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace OracleCount.PricedTree.Grid

/-- The density of Z². -/
def dens (y : ℝ) : ℝ := exp (-(y/2)) / √(2*π*y)

theorem dens_nonneg (y : ℝ) : 0 ≤ dens y := by unfold dens; positivity

theorem dens_cont : ContinuousOn dens (Ioi 0) := by
  unfold dens
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
  have : 0 < y := hy
  positivity

theorem dens_point (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (2 * x^((2:ℝ)-1)) • (g (x^(2:ℝ)) * dens (x^(2:ℝ))) = 2*(gaussianPDFReal 0 1 x * g (x^2)) := by
  have h2 : √(2*π*x^2) = √(2*π)*x := by rw [sqrt_mul (by positivity), sqrt_sq hx.le]
  rw [show (2:ℝ)-1 = 1 by norm_num, rpow_one, rpow_two, dens, h2, gaussianPDFReal]
  have : √(2*π) ≠ 0 := by positivity
  simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [show -x^2/2 = -(x^2/2) by ring]
  field_simp

theorem even_pdf (g : ℝ → ℝ) (x : ℝ) :
    gaussianPDFReal 0 1 |x| * g (|x|^2) = gaussianPDFReal 0 1 x * g (x^2) := by
  simp [gaussianPDFReal]

theorem square_law (g : ℝ → ℝ) : ∫ x, g (x^2) ∂gaussianReal 0 1 = ∫ y in Ioi 0, g y * dens y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun y => g y * dens y) (show (0:ℝ) < 2 by norm_num)]
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx => dens_point g hx, integral_const_mul,
    ← integral_comp_abs (f := fun x => gaussianPDFReal 0 1 x * g (x^2))]
  exact integral_congr_ae (ae_of_all _ fun x => (even_pdf g x).symm)

theorem square_int {g : ℝ → ℝ} (hg : Integrable (fun x => g (x^2)) (gaussianReal 0 1)) :
    IntegrableOn (fun y => g y * dens y) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (show (2:ℝ) ≠ 0 by norm_num), abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [integrableOn_congr_fun (fun x hx => dens_point g hx) measurableSet_Ioi]
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF _ _).aemeasurable
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hg
  simp only [toReal_gaussianPDF, smul_eq_mul] at hg
  exact (hg.const_mul 2).integrableOn

/-- The density lies above its tangent at c, near c. -/
theorem dens_tangent {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (h2 : x - c ≤ 2*c) :
    dens c * (1 - (1+1/c)/2*(x-c)) ≤ dens x := by
  have he : 1 - (x-c)/2 ≤ exp (-((x-c)/2)) := by linarith [add_one_le_exp (-((x-c)/2))]
  have hs : 1 - (x-c)/(2*c) ≤ √(c/x) := by
    refine le_sqrt_of_sq_le ?_
    set u := (x-c)/c with hu
    have hxu : x = c*(1+u) := by rw [hu]; field_simp; ring
    have u1 : 0 < 1+u := by by_contra! h; nlinarith
    have u2 : u ≤ 2 := by rw [hu, div_le_iff₀ hc]; linarith
    rw [show (x-c)/(2*c) = u/2 by rw [hu]; field_simp, hxu, le_div_iff₀ (by positivity)]
    have : (1-u/2)^2*(1+u) ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 3-u by linarith)]
    nlinarith
  have e : dens x = dens c * (exp (-((x-c)/2)) * √(c/x)) := by
    unfold dens
    rw [show -(x/2) = -(c/2) + -((x-c)/2) by ring, exp_add,
      sqrt_mul (show 0 ≤ 2*π by positivity) x, sqrt_mul (show 0 ≤ 2*π by positivity) c, sqrt_div hc.le]
    have : 0 < √(2*π) := by positivity
    have := sqrt_pos.mpr hc
    have := sqrt_pos.mpr hx
    field_simp
  have h3 : 0 ≤ 1 - (x-c)/(2*c) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact h2
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (dens_nonneg c)
  refine le_trans ?_ (mul_le_mul he hs h3 (exp_pos _).le)
  have : 0 ≤ (x-c)/2*((x-c)/(2*c)) := by
    rw [show (x-c)/2*((x-c)/(2*c)) = (x-c)^2/(4*c) by field_simp; ring]; positivity
  have e2 : (1+1/c)/2*(x-c) = (x-c)/2 + (x-c)/(2*c) := by field_simp
  rw [e2]; nlinarith

theorem quad_int (a b k y α β : ℝ) : ∫ x in (y-α)..(y+β), (a + b*(x-y)) * (1 - k*(x-y)) =
    a*(α+β) + (b-a*k)*(β^2-α^2)/2 - b*k*(β^3+α^3)/3 := by
  have h (x : ℝ) : HasDerivAt (fun x => a*(x-y) + (b-a*k)*(x-y)^2/2 - b*k*(x-y)^3/3)
      ((a + b*(x-y)) * (1 - k*(x-y))) x := by
    have h1 : HasDerivAt (fun x => x - y) 1 x := (hasDerivAt_id x).sub_const y
    have := (((h1.const_mul a).add (((h1.pow 2).const_mul (b-a*k)).div_const 2))).sub
      (((h1.pow 3).const_mul (b*k)).div_const 3)
    convert this using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- One interval around y. The function g is nonnegative and lies above the line a + b(x-y). -/
theorem cell_below {g : ℝ → ℝ} {a b y α β : ℝ} (hy : 0 < y) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαy : α < y)
    (hβ1 : (1+1/y)/2*β ≤ 1) (hg : ∀ x ∈ Icc (y-α) (y+β), 0 ≤ g x ∧ a + b*(x-y) ≤ g x)
    (hi : IntegrableOn (fun x => g x * dens x) (Ioi 0)) :
    dens y * (a*(α+β) + (b-a*((1+1/y)/2))*(β^2-α^2)/2 - b*((1+1/y)/2)*(β^3+α^3)/3) ≤
      ∫ x in (y-α)..(y+β), g x * dens x := by
  rw [← quad_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hi.mono_set fun x hx => ?_)) fun x hx => ?_
  · have := hx.1; exact mem_Ioi.mpr (by linarith)
  have hx0 : 0 < x := by have := hx.1; linarith
  have hk : (1+1/y)/2*(x-y) ≤ 1 := by
    refine le_trans ?_ hβ1
    have := hx.2
    have h0 : 0 < 1/y := by positivity
    gcongr; linarith
  have hb2 : β ≤ 2*y := by
    have h0 : β/y ≤ 2 := by
      have : (1+1/y)/2*β = β/2 + β/y/2 := by ring
      linarith
    rwa [div_le_iff₀ hy] at h0
  have h := dens_tangent hy hx0 (by linarith [hx.2])
  obtain ⟨g0, g1⟩ := hg x hx
  calc _ = (a + b*(x-y)) * (dens y * (1 - (1+1/y)/2*(x-y))) := by ring
    _ ≤ g x * (dens y * (1 - (1+1/y)/2*(x-y))) :=
        mul_le_mul_of_nonneg_right g1 (mul_nonneg (dens_nonneg y) (by linarith))
    _ ≤ _ := mul_le_mul_of_nonneg_left h g0

/-- Upper cells: a nondecreasing function on [y-δ, y+δ] is at least its value at the left end. -/
theorem cell_mono {g : ℝ → ℝ} (hg : Monotone g) (h0 : ∀ x, 0 ≤ x → 0 ≤ g x) {y δ : ℝ} (hδ : 0 ≤ δ)
    (hy : δ < y) (h1 : (1+1/y)/2*δ ≤ 1) (hi : IntegrableOn (fun x => g x * dens x) (Ioi 0)) :
    dens y * (2*δ) * g (y-δ) ≤ ∫ x in (y-δ)..(y+δ), g x * dens x := by
  have := cell_below (g := g) (a := g (y-δ)) (b := 0) (hδ.trans_lt hy) hδ hδ hy h1
    (fun x hx => ⟨h0 x (by linarith [hx.1]), by simpa using hg hx.1⟩) hi
  refine le_of_eq_of_le ?_ this
  ring

/-- Lower cells: for a convex function the interval may be centred at y, up to a small shift. -/
theorem cell_convex {g : ℝ → ℝ} (hg : Monotone g) (hc : ConvexOn ℝ univ g) (h0 : ∀ x, 0 ≤ x → 0 ≤ g x)
    {y α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαy : α < y) (hβ1 : (1+1/y)/2*β ≤ 1)
    (hs : (1+1/y)/2*(β^3+α^3)/3 ≤ (β^2-α^2)/2) (hi : IntegrableOn (fun x => g x * dens x) (Ioi 0)) :
    dens y * (α+β - (1+1/y)/2*(β^2-α^2)/2) * g y ≤ ∫ x in (y-α)..(y+β), g x * dens x := by
  obtain ⟨s, s0, hs1⟩ : ∃ s, 0 ≤ s ∧ ∀ x, g y + s*(x-y) ≤ g x := by
    have hin : y ∈ interior (univ : Set ℝ) := by simp
    refine ⟨derivWithin g (Ioi y) y, ?_, fun x => ?_⟩
    · refine le_trans ?_ ((hc.slope_le_leftDeriv_of_mem_interior (mem_univ (y-1)) hin (by linarith)).trans
        (hc.leftDeriv_le_rightDeriv_of_mem_interior hin))
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hg (by linarith))) (by linarith)
    · rcases lt_trichotomy x y with h | h | h
      · have h1 := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ x) hin h).trans
          (hc.leftDeriv_le_rightDeriv_of_mem_interior hin)
        rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
        linarith
      · simp [h]
      · have h1 := hc.rightDeriv_le_slope_of_mem_interior hin (mem_univ x) h
        rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
        linarith
  have := cell_below (g := g) (a := g y) (b := s) (hα.trans_lt hαy) hα hβ hαy hβ1
    (fun x hx => ⟨h0 x (by linarith [hx.1]), hs1 x⟩) hi
  refine le_trans ?_ this
  have h2 := mul_nonneg (dens_nonneg y) (mul_nonneg s0 (sub_nonneg.mpr hs))
  nlinarith

end OracleCount.PricedTree.Grid
