import GeneralPilot.Spline
import Mathlib.Tactic

/-! # When the best density tuning loses after histogram fitting

The density is x + 1/2. The empirical contrast is the mean of 20
independent signs. There are two possible histograms on the grid.
The CV experiments are separate from this exact risk calculation. -/

open OracleCount OracleCount.GeneralPilot MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace LinearStudy.PilotChoice

def f (x : ℝ) := x + 1/2
def side (x : ℝ) : ℝ := if x ≤ 1/2 then -1 else 1
def radius (x : ℝ) := |2*x-1|
def shape (x : ℝ) := side x * (4 * radius x * (1-radius x))
def pilot (t d x : ℝ) := 1 + t*d*shape x
def step (a x : ℝ) := 1 + a*side x

theorem int_f (a b : ℝ) : ∫ x in a..b, f x = (b^2-a^2)/2 + (b-a)/2 := by
  unfold f
  have hi : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem density : H1Density f := by
  have h : AbsolutelyContinuousOnInterval f 0 1 ∧
      IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1 := by
    refine h1_iff.mpr ⟨fun _ => 1, intervalIntegrable_const, intervalIntegrable_const,
      fun x _ => ?_⟩
    simp [f,add_comm]
  exact ⟨h.1, h.2, fun x hx => by unfold f; linarith [hx.1], by rw [int_f]; norm_num⟩

theorem side_mean : ∫ x, side x ∂densLaw f = 1/4 := by
  have h : Measurable f := by unfold f; fun_prop
  have eq : ∫ x, side x ∂densLaw f = ∫ x in (0:ℝ)..1, f x * side x := by
    rw [densLaw, integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), unit_int]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with x hx
    simp [ENNReal.toReal_ofReal (density.nonneg x (Ioc_subset_Icc_self hx)), smul_eq_mul]
  have split : ∀ a b c : ℝ, a ≤ b → (∀ x ∈ Ioc a b, side x = c) →
      IntervalIntegrable (fun x => f x * side x) volume a b ∧
      (∫ x in a..b, f x * side x) = ((b^2-a^2)/2+(b-a)/2)*c := by
    intro a b c hab he
    have hi : IntervalIntegrable (fun x => f x*c) volume a b :=
      (by unfold f; fun_prop : Continuous (fun x => f x*c)).intervalIntegrable _ _
    constructor
    · refine hi.congr_ae ?_
      rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [he x hx]
    · rw [← int_f, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hab]
      exact Eventually.of_forall fun x hx => by rw [he x hx]
  obtain ⟨hl,hL⟩ := split 0 (1/2) (-1) (by norm_num) fun x hx => ite_eq_left hx.2
  obtain ⟨hr,hR⟩ := split (1/2) 1 1 (by norm_num) fun x hx => ite_eq_right hx.1.not_ge
  rw [eq, ← intervalIntegral.integral_add_adjacent_intervals hl hr, hL, hR]
  norm_num

abbrev Sample := Fin 20 → ℝ
abbrev μ := sampleLaw f 20
def D (X : Sample) : ℝ := (∑ i, side (X i)) / (20:ℝ)

theorem moments :
    Integrable D μ ∧ Integrable (fun X => D X ^ 2) μ ∧
    (∫ X, D X ∂μ) = 1/4 ∧ (∫ X, D X ^ 2 ∂μ) = 7/64 := by
  have := density.prob
  have hs : MemLp side 2 (densLaw f) := by
    have hm : Measurable side := Measurable.ite measurableSet_Iic measurable_const measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    unfold side
    split <;> simp
  let S := ∑ i : Fin 20, fun X : Sample => side (X i)
  have hi : MemLp S 2 μ := memLp_finsetSum' _ fun i _ =>
    hs.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 20 => densLaw f) i)
  have hE : ∫ X, S X ∂μ = 5 := by
    simp only [S, Finset.sum_apply, μ, sampleLaw, iidLaw]
    rw [integral_finsetSum _ fun i _ => coord_integrable (hs.integrable one_le_two) i]
    simp [coord_integral (hs.integrable one_le_two), side_mean]
    norm_num
  have hv := variance_sum_pi (μ := fun _ : Fin 20 => densLaw f) (X := fun _ => side) fun _ => hs
  change Var[S; μ] = _ at hv
  rw [variance_eq_sub hi] at hv
  have hv1 : Var[side; densLaw f] = 15/16 := by
    rw [variance_eq_sub hs, side_mean]
    have he (x : ℝ) : side x ^ 2 = 1 := by unfold side; split <;> norm_num
    simp only [Pi.pow_apply, he]
    norm_num
  simp only [hv1, Pi.pow_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hv
  have eq : D = fun X => S X / 20 := by funext X; simp [S,D]
  rw [eq]
  simp only [div_pow]
  refine ⟨(hi.integrable one_le_two).div_const _, hi.integrable_sq.div_const _, ?_, ?_⟩
  · rw [integral_div,hE]; norm_num
  · rw [integral_div]
    change (∫ X, S X ^ 2 ∂μ) - (∫ X, S X ∂μ)^2 = _ at hv
    rw [hE] at hv
    norm_num at hv ⊢
    linarith

theorem poly (a b c : ℝ) :
    (∫ x in (0:ℝ)..1, (a+b*x+c*x^2)^2) =
      a^2 + a*b + (b^2+2*a*c)/3 + b*c/2 + c^2/5 := by
  let P (x : ℝ) := a^2*x + a*b*x^2 + (b^2+2*a*c)/3*x^3 + b*c/2*x^4 + c^2/5*x^5
  have hp (x : ℝ) : HasDerivAt P ((a+b*x+c*x^2)^2) x := by
    have h := hasDerivAt_id' x
    unfold P
    convert ((((h.const_mul (a^2)).add ((h.pow 2).const_mul (a*b))).add
      ((h.pow 3).const_mul ((b^2+2*a*c)/3))).add
      ((h.pow 4).const_mul (b*c/2))).add ((h.pow 5).const_mul (c^2/5)) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    ((by fun_prop : Continuous (fun x : ℝ => (a+b*x+c*x^2)^2)).intervalIntegrable _ _)]
  simp [P]

theorem radial (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, g (radius x)) = ∫ x in (0:ℝ)..1, g x := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x => g (radius x)) volume a b :=
    (by unfold radius; fun_prop : Continuous (fun x => g (radius x))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi _ 1)]
  have l : (∫ x in (0:ℝ)..1/2, g (radius x)) = ∫ x in (0:ℝ)..1/2, g (1-2*x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    rw [radius, abs_of_nonpos (by linarith [hx.2]), neg_sub]
  have r : (∫ x in (1/2:ℝ)..1, g (radius x)) = ∫ x in (1/2:ℝ)..1, g (2*x-1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    rw [radius, abs_of_nonneg (by linarith [hx.1])]
  rw [l, r, intervalIntegral.integral_comp_sub_mul g (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_sub g (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  ring

theorem shape_eq (x : ℝ) : side x * radius x = 2*x-1 := by
  unfold radius side
  split
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

theorem loss (a b c : ℝ) :
    (∫ x in (0:ℝ)..1, (side x * (a+b*radius x+c*radius x^2))^2) =
      a^2 + a*b + (b^2+2*a*c)/3 + b*c/2 + c^2/5 := by
  have he (x : ℝ) : side x ^ 2 = 1 := by unfold side; split <;> norm_num
  simp only [mul_pow, he, one_mul]
  exact (radial (fun x => (a+b*x+c*x^2)^2) (by fun_prop)).trans (poly a b c)

theorem pilot_loss (t d : ℝ) :
    sqDist (pilot t d) f = 1/12 - (t/3)*d + (8*t^2/15)*d^2 := by
  have e (x : ℝ) : pilot t d x - f x =
      side x * (0+(4*t*d-1/2)*radius x+(-4*t*d)*radius x^2) := by
    unfold pilot shape f
    linear_combination 1/2 * shape_eq x
  simp only [sqDist,e]
  rw [loss]
  ring

theorem step_loss (a : ℝ) :
    sqDist (step a) f = 1/12 - a/2 + a^2 := by
  have e (x : ℝ) : step a x - f x =
      side x * (a+(-1/2)*radius x+0*radius x^2) := by
    unfold step f
    linear_combination 1/2 * shape_eq x
  simp only [sqDist,e]
  rw [loss]
  ring

theorem fitting_loss (a t d : ℝ) :
    sqDist (step a) (pilot t d) = (a-2*t*d/3)^2 + 4*(t*d)^2/45 := by
  have e (x : ℝ) : step a x - pilot t d x =
      side x * (a+(-4*t*d)*radius x+(4*t*d)*radius x^2) := by
    unfold step pilot shape
    ring
  simp only [sqDist,e]
  rw [loss]
  ring

/-- The only feasible step heights are 1 ± d or the constant one.
Take the unsplit option in a tie. -/
def fitted (t d : ℝ) : ℝ → ℝ := if t ≤ 3/4 then step 0 else step d

theorem best_fit (t d : ℝ) :
    sqDist (fitted t d) (pilot t d) ≤ sqDist (step 0) (pilot t d) ∧
    sqDist (fitted t d) (pilot t d) ≤ sqDist (step d) (pilot t d) := by
  have he : sqDist (step d) (pilot t d) - sqDist (step 0) (pilot t d) =
      (1-4*t/3)*d^2 := by rw [fitting_loss, fitting_loss]; ring
  unfold fitted
  split
  · exact ⟨le_rfl, sub_nonneg.mp (he.symm ▸ mul_nonneg (by linarith) (sq_nonneg _))⟩
  · exact ⟨sub_nonpos.mp (he.symm ▸ mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (sq_nonneg _)), le_rfl⟩

theorem quadratic (a b c : ℝ) :
    Integrable (fun X => a+b*D X+c*D X^2) μ ∧
    (∫ X, a+b*D X+c*D X^2 ∂μ) = a+b/4+c*(7/64) := by
  have := density.prob
  obtain ⟨hi,hj,he,he'⟩ := moments
  have h₁ : Integrable (fun X => a+b*D X) μ := (integrable_const a).add (hi.const_mul b)
  refine ⟨h₁.add (hj.const_mul c), ?_⟩
  rw [integral_add h₁ (hj.const_mul c), integral_add (integrable_const a) (hi.const_mul b),
    integral_const_mul, integral_const_mul, he, he']
  simp only [integral_const,probReal_univ, one_smul]
  ring

def risk (q : Sample → ℝ → ℝ) := ∫ X, sqDist (q X) f ∂μ

theorem pilot_risk (t : ℝ) : risk (fun X => pilot t (D X)) =
    3/56 + (7/120)*(t-5/7)^2 := by
  unfold risk
  simp_rw [pilot_loss, sub_eq_add_neg, ← neg_mul]
  rw [(quadratic _ _ _).2]
  ring

theorem step_risk (u : ℝ) : risk (fun X => step (u * D X)) =
    1/12 - u/8 + (7/64)*u^2 := by
  have e (X : Sample) : sqDist (step (u*D X)) f =
      1/12+(-u/2)*D X+u^2*(D X)^2 := by rw [step_loss]; ring
  unfold risk
  simp_rw [e]
  rw [(quadratic _ _ _).2]
  ring

/-- Risk of the pilot with each half replaced by its mean. -/
theorem averaged_risk (t : ℝ) : risk (fun X => step (2*t/3 * D X)) =
    1/21 + (7/144)*(t-6/7)^2 := by
  rw [step_risk]
  ring

theorem fitted_risk (t : ℝ) : risk (fun X => fitted t (D X)) =
    if t ≤ 3/4 then 1/12 else 13/192 := by
  split
  · rename_i h
    simpa only [fitted, ite_eq_left h, zero_mul, zero_pow (by decide : 2 ≠ 0),
      zero_div, mul_zero, sub_zero, add_zero] using step_risk 0
  · rename_i h
    simp only [fitted, ite_eq_right h]
    have hx := step_risk 1
    simp only [one_mul] at hx
    rw [hx]
    norm_num

/-- The unique best pilot tuning is strictly worse as a histogram
than the unique best tuning for the cell averages. -/
theorem reversal :
    (∀ t : ℝ, t ≠ 5/7 → risk (fun X => pilot (5/7) (D X)) < risk (fun X => pilot t (D X))) ∧
    (∀ t : ℝ, t ≠ 6/7 → risk (fun X => step (2*(6/7)/3 * D X)) <
      risk (fun X => step (2*t/3 * D X))) ∧
    (∀ t : ℝ, risk (fun X => fitted (6/7) (D X)) ≤ risk (fun X => fitted t (D X))) ∧
    risk (fun X => fitted (5/7) (D X)) = (16/13) * risk (fun X => fitted (6/7) (D X)) := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun t => ?_,?_⟩
  · rw [pilot_risk,pilot_risk]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht)]
  · rw [averaged_risk,averaged_risk]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht)]
  · rw [fitted_risk,fitted_risk]
    split_ifs <;> norm_num at *
  · rw [fitted_risk,fitted_risk]
    norm_num

theorem equal_and_near :
    risk (fun X => pilot (4/7) (D X)) = risk (fun X => pilot (6/7) (D X)) ∧
    risk (fun X => pilot (6/7) (D X)) = (46/45) * risk (fun X => pilot (5/7) (D X)) := by
  simp only [pilot_risk]
  norm_num

theorem D_bounds (X : Sample) : |D X| ≤ 1 := by
  have hs : ∀ x, |side x| = 1 := fun x => by unfold side; split <;> norm_num
  rw [D,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 20)]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  simp [hs]

theorem D_count (X : Sample) : D X =
    2 * ((Finset.univ.filter fun i => 1/2 < X i).card:ℝ) / 20 - 1 := by
  have e (x : ℝ) : side x = 2*(if 1/2 < x then (1:ℝ) else 0)-1 := by
    unfold side
    split_ifs <;> linarith
  simp only [D, e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem shape_cont : Continuous shape := by
  have e : shape = fun x : ℝ => 4*(2*x-1)*(1-|2*x-1|) := by
    funext x
    change side x * (4*radius x*(1-radius x)) = 4*(2*x-1)*(1-radius x)
    rw [← shape_eq x]
    ring
  rw [e]
  fun_prop

theorem pilot_nonnegative {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X : Sample)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ pilot t (D X) x := by
  have hb : radius x ≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hn : 0 ≤ radius x := abs_nonneg _
  have h₁ : |shape x| ≤ 1 := by
    have he : |side x| = 1 := by unfold side; split <;> norm_num
    rw [shape,abs_mul,he,one_mul,abs_of_nonneg
      (mul_nonneg (by positivity) (by linarith))]
    nlinarith [sq_nonneg (2*radius x-1)]
  have h₂ : |t*D X*shape x| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1]
    have hu : t * |D X| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (D_bounds X)
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h₁
  unfold pilot
  linarith [(abs_le.mp h₂).1]

theorem pilot_masses (t d : ℝ) :
    (∫ x in (0:ℝ)..1/2, pilot t d x) = (1-2*t*d/3)/2 ∧
    (∫ x in (1/2:ℝ)..1, pilot t d x) = (1+2*t*d/3)/2 := by
  let g (v z : ℝ) := 1+v*(4*z*(1-z))
  have hi (v : ℝ) : (∫ z in (0:ℝ)..1, g v z) = 1+2*v/3 := by
    let F (z : ℝ) := z+2*v*z^2-4*v/3*z^3
    have hd (z : ℝ) : HasDerivAt F (g v z) z := by
      have h := hasDerivAt_id' z
      unfold F g
      convert (h.add ((h.pow 2).const_mul (2*v))).sub ((h.pow 3).const_mul (4*v/3)) using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      ((by unfold g; fun_prop : Continuous (g v)).intervalIntegrable _ _)]
    simp [F]
    ring
  constructor
  · have eq : (∫ x in (0:ℝ)..1/2, pilot t d x) =
        ∫ x in (0:ℝ)..1/2, g (-t*d) (1-2*x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
      rw [pilot, shape, side, ite_eq_left hx.2, radius, abs_of_nonpos (by linarith [hx.2])]
      unfold g
      ring
    rw [eq,intervalIntegral.integral_comp_sub_mul _ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num [hi]
    ring
  · have eq : (∫ x in (1/2:ℝ)..1, pilot t d x) =
        ∫ x in (1/2:ℝ)..1, g (t*d) (2*x-1) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
      refine Eventually.of_forall fun x hx => ?_
      rw [pilot, shape, side, ite_eq_right hx.1.not_ge, radius, abs_of_nonneg (by linarith [hx.1])]
      unfold g
      ring
    rw [eq,intervalIntegral.integral_comp_mul_sub _ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num [hi]
    ring

end LinearStudy.PilotChoice
