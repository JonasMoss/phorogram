import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Some facts on one normal variable

(Z-s)² is stochastically larger than Z². The median of Z² lies between 0.4549 and 0.455. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
variable {s t r a b : ℝ}

/-- The standard normal law. -/
abbrev nor : Measure ℝ := gaussianReal 0 1
abbrev dens : ℝ → ℝ := gaussianPDFReal 0 1

theorem dens_eq (x : ℝ) : dens x = (√(2*Real.pi))⁻¹ * Real.exp (-(x^2/2)) := by
  simp [dens, gaussianPDFReal, neg_div]

theorem dens_cont : Continuous dens := by
  rw [show dens = fun x => (√(2*Real.pi))⁻¹ * Real.exp (-(x^2/2)) from funext dens_eq]; fun_prop

theorem dens_le (x : ℝ) : dens x ≤ 2/5 := by
  have h : 5/2 ≤ √(2*Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d4])
  have h1 : (√(2*Real.pi))⁻¹ ≤ 2/5 := by
    rw [show (2/5:ℝ) = (5/2)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) h
  have h2 : Real.exp (-(x^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith)
  rw [dens_eq]
  nlinarith [Real.exp_pos (-(x^2/2)), inv_nonneg.mpr (Real.sqrt_nonneg (2*Real.pi))]

theorem dens_anti (h : |a| ≤ |b|) : dens b ≤ dens a := by
  have := sq_le_sq.mpr h
  rw [dens_eq, dens_eq]
  gcongr

theorem nor_Icc (h : a ≤ b) : nor.real (Icc a b) = ∫ x in a..b, dens x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

theorem nor_Icc_le (h : a ≤ b) : nor.real (Icc a b) ≤ 2/5*(b-a) := by
  have := intervalIntegral.integral_mono_on h (dens_cont.intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume) (c := (2/5:ℝ))) fun x _ => dens_le x
  rw [nor_Icc h]
  refine this.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The interval of radius r with the most mass is centred at 0. -/
theorem nor_shift (hs : 0 ≤ s) (hr : 0 ≤ r) : nor.real (Icc (s-r) (s+r)) ≤ nor.real (Icc (-r) r) := by
  have ii (a b : ℝ) := dens_cont.intervalIntegrable (μ := volume) a b
  rw [nor_Icc (by linarith), nor_Icc (by linarith)]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ii (-r) (s-r)) (ii (s-r) (s+r))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (ii (-r) r) (ii r (s+r))
  have h3 : ∫ x in (0:ℝ)..s, dens (x+r) ≤ ∫ x in (0:ℝ)..s, dens (x-r) :=
    intervalIntegral.integral_mono_on hs ((dens_cont.comp (by fun_prop)).intervalIntegrable _ _)
      ((dens_cont.comp (by fun_prop)).intervalIntegrable _ _) fun x hx =>
      dens_anti (sq_le_sq.mp (by nlinarith [mul_nonneg hx.1 hr]))
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right, zero_add, zero_sub] at h3
  linarith

/-- (Z-s)² is stochastically larger than Z². -/
theorem nor_upper {U : Set ℝ} (hU : IsUpperSet U) (hs : 0 ≤ s) :
    nor {z | z^2 ∈ U} ≤ nor {z | (z-s)^2 ∈ U} := by
  by_cases h0 : (0:ℝ) ∈ U
  · have (x : ℝ) : (z : ℝ) → (z-x)^2 ∈ U := fun z => hU (sq_nonneg _) h0
    rw [show {z : ℝ | (z-s)^2 ∈ U} = univ from eq_univ_of_forall (this s)]
    exact measure_mono (subset_univ _)
  -- the complement of the set of z with z² in U is an interval
  have bd : ∀ x ∈ U, 0 < x := fun x hx => not_le.mp fun h => h0 (hU h hx)
  rcases U.eq_empty_or_nonempty with rfl | hn
  · simp
  set m := sInf U
  have hb : BddBelow U := ⟨0, fun x hx => (bd x hx).le⟩
  have m0 : 0 ≤ m := le_csInf hn fun x hx => (bd x hx).le
  have hm (x : ℝ) (hx : m < x) : x ∈ U := by
    obtain ⟨y, hy, h⟩ := exists_lt_of_csInf_lt hn hx
    exact hU h.le hy
  have key : nor.real {z | m < z^2} ≤ nor.real {z | m < (z-s)^2} := by
    have e (x : ℝ) : {z : ℝ | m < (z-x)^2} = (Icc (x-√m) (x+√m))ᶜ := by
      ext z
      simp only [mem_ofPred_eq, mem_compl_iff, mem_Icc, not_and_or, not_le]
      rw [← not_le, ← Real.sq_sqrt m0, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg m), Real.sq_sqrt m0, abs_le,
        not_and_or, not_le, not_le]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    have e0 := e 0
    simp only [sub_zero, zero_sub, zero_add] at e0
    rw [e0, e s, probReal_compl_eq_one_sub measurableSet_Icc, probReal_compl_eq_one_sub measurableSet_Icc]
    linarith [nor_shift hs (Real.sqrt_nonneg m)]
  have key' := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp key
  -- one value of z² has no mass
  have null : nor {z : ℝ | z^2 = m} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    refine Set.Finite.measure_zero ?_ _
    refine (Set.toFinite {√m, -√m}).subset fun z hz => ?_
    have : z^2 = (√m)^2 := by rw [Real.sq_sqrt m0]; exact hz
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  calc nor {z | z^2 ∈ U} ≤ nor ({z | m < z^2} ∪ {z | z^2 = m}) := measure_mono fun z hz =>
        (csInf_le hb hz).lt_or_eq.imp id Eq.symm
    _ ≤ nor {z | m < z^2} := (measure_union_le _ _).trans (by rw [null, add_zero])
    _ ≤ nor {z | m < (z-s)^2} := key'
    _ ≤ nor {z | (z-s)^2 ∈ U} := measure_mono (by intro z hz; exact hm _ hz)

/-- The same for the mean of an increasing function. -/
theorem nor_mono {h : ℝ → ℝ} (hh : Monotone h) (h0 : ∀ x, 0 ≤ h x) (hs : 0 ≤ s) :
    ∫⁻ z, ENNReal.ofReal (h (z^2)) ∂nor ≤ ∫⁻ z, ENNReal.ofReal (h ((z-s)^2)) ∂nor := by
  have hm := hh.measurable
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun z => h0 _) (by fun_prop),
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun z => h0 _) (by fun_prop)]
  exact lintegral_mono fun x => nor_upper (U := {y | x < h y}) (fun _ _ hy h => lt_of_lt_of_le h (hh hy)) hs

/-- The chance of a cut in a bin where the bias would fall by s². -/
def chance (t s : ℝ) : ℝ := nor.real {z | t < (z-s)^2}

theorem chance_ge (hs : 0 ≤ s) : chance t 0 ≤ chance t s := by
  have h := nor_upper (U := Ioi t) (IsUpperSet.Ioi t) hs
  unfold chance
  simp only [sub_zero]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

theorem chance_near (hs : 0 ≤ s) (ht : 0 ≤ t) : chance t s ≤ chance t 0 + s := by
  have h : {z : ℝ | t < (z-s)^2} ⊆ {z | t < (z-0)^2} ∪ Icc (-√t) (s-√t) := by
    intro z hz
    by_cases h : t < (z-0)^2
    · exact Or.inl h
    right
    simp only [mem_ofPred_eq, sub_zero, not_lt] at hz h
    have h1 := abs_le.mp (Real.abs_le_sqrt h)
    refine ⟨h1.1, ?_⟩
    by_contra h2
    exact absurd hz (not_lt.mpr ((sq_le_sq.mpr (by
      rw [abs_of_nonneg (Real.sqrt_nonneg t)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)).trans_eq (Real.sq_sqrt ht)))
  have h1 := (measureReal_mono (μ := nor) h).trans (measureReal_union_le _ _)
  have h2 := nor_Icc_le (a := -√t) (b := s-√t) (by linarith)
  unfold chance
  linarith

/-- A cut with chance at least 1/2 adds at least 1/40 to the noise in the mean. -/
theorem noise_low (h : 1/2 ≤ chance t s) :
    ENNReal.ofReal (1/40) ≤ ∫⁻ z in {z | t < (z-s)^2}, ENNReal.ofReal (z^2) ∂nor := by
  set A := {z : ℝ | t < (z-s)^2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hB : 1/10 ≤ nor.real (A \ Icc (-(1/2)) (1/2)) := by
    have h1 := nor_Icc_le (a := -(1/2)) (b := 1/2) (by norm_num)
    have h2 : nor.real A - nor.real (Icc (-(1/2)) (1/2)) ≤ nor.real (A \ Icc (-(1/2)) (1/2)) :=
      le_measureReal_sdiff
    have h3 : 1/2 ≤ nor.real A := h
    linarith
  calc _ ≤ ENNReal.ofReal (1/4) * nor (A \ Icc (-(1/2)) (1/2)) := by
        rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ _ in A \ Icc (-(1/2)) (1/2), ENNReal.ofReal (1/4) ∂nor := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in A \ Icc (-(1/2)) (1/2), ENNReal.ofReal (z^2) ∂nor := by
        refine setLIntegral_mono (by fun_prop) fun z hz => ENNReal.ofReal_le_ofReal ?_
        by_contra hc
        refine hz.2 (abs_le.mp (abs_le_of_sq_le_sq ?_ (by norm_num)))
        norm_num at hc ⊢; linarith
    _ ≤ _ := lintegral_mono_set sdiff_subset

/-! ### The median of Z² -/

theorem exp_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |Real.exp (-y) - (1 - y + y^2/2 - y^3/6 + y^4/24)| ≤ y^5/100 := by
  have h := Real.exp_bound (x := -y) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 5) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show 1 - y + y^2/2 - y^3/6 + y^4/24 = 1 + -y + y^2/2 + (-y)^3/6 + y^4/24 by ring]
  exact h.trans_eq (by ring)

theorem mass_poly (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    |(∫ x in (0:ℝ)..r, Real.exp (-(x^2/2))) - (r - r^3/6 + r^5/40 - r^7/336 + r^9/3456)| ≤ r^11/35200 := by
  have e : ∫ x in (0:ℝ)..r, (1 - x^2/2 + (x^2/2)^2/2 - (x^2/2)^3/6 + (x^2/2)^4/24) =
      r - r^3/6 + r^5/40 - r^7/336 + r^9/3456 := by
    have hd : ∀ x ∈ uIcc 0 r, HasDerivAt (fun x : ℝ => x - x^3/6 + x^5/40 - x^7/336 + x^9/3456)
        (1 - x^2/2 + (x^2/2)^2/2 - (x^2/2)^3/6 + (x^2/2)^4/24) x := fun x _ => by
      have := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add
          ((hasDerivAt_pow 9 x).div_const 3456)
      refine (this.congr_deriv ?_)
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have e2 : ∫ x in (0:ℝ)..r, (x^2/2)^5/100 = r^11/35200 := by
    rw [show (fun x : ℝ => (x^2/2)^5/100) = fun x => x^10*(1/3200) by ext x; ring,
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num; ring
  rw [← e, ← e2, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le h0 (ae_of_all _ fun x hx => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have : x^2 ≤ 1 := pow_le_one₀ hx.1.le (hx.2.trans h1)
  exact exp_poly (by positivity) (by linarith)

theorem mass_eq (h0 : 0 ≤ r) :
    nor.real (Icc (-r) r) = 2*(√(2*Real.pi))⁻¹ * ∫ x in (0:ℝ)..r, Real.exp (-(x^2/2)) := by
  have ii (a b : ℝ) := dens_cont.intervalIntegrable (μ := volume) a b
  have h1 : ∫ x in (-r)..0, dens x = ∫ x in (0:ℝ)..r, dens x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := r) dens
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [dens_eq, neg_sq]
  rw [nor_Icc (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ 0) (ii _ _), h1]
  simp only [dens_eq]
  rw [intervalIntegral.integral_const_mul]; ring

theorem chance_zero (ht : 0 ≤ t) : chance t 0 = 1 - nor.real (Icc (-√t) (√t)) := by
  rw [← probReal_compl_eq_one_sub measurableSet_Icc, chance]
  congr 1
  ext z
  simp only [sub_zero, mem_ofPred_eq, mem_compl_iff]
  rw [mem_Icc, ← not_le, ← abs_le]
  exact not_congr ⟨Real.abs_le_sqrt, fun h => by
    rw [← Real.sq_sqrt ht, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg t)]; exact h⟩

theorem root_pi : 2.506628 < √(2*Real.pi) ∧ √(2*Real.pi) < 2.506629 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith [Real.pi_gt_d6])
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [Real.pi_lt_d6])

theorem chance_mono {t' : ℝ} (h : t ≤ t') : chance t' s ≤ chance t s :=
  measureReal_mono fun _ hz => lt_of_le_of_lt h hz

/-- Above 0.455 a cut in pure noise has a chance below 1/2. -/
theorem chance_lt (ht : 0.455 ≤ t) : chance t 0 < 1/2 := by
  refine (chance_mono ht).trans_lt ?_
  have hr : (0.6745:ℝ) ≤ √0.455 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : nor.real (Icc (-0.6745) 0.6745) ≤ nor.real (Icc (-√0.455) (√0.455)) :=
    measureReal_mono (Icc_subset_Icc (by linarith) hr)
  have h2 := (abs_le.mp (mass_poly (r := 0.6745) (by norm_num) (by norm_num))).1
  rw [chance_zero (by norm_num)]
  have h3 : 1/2 < nor.real (Icc (-0.6745) 0.6745) := by
    rw [mass_eq (by norm_num)]
    have hp := root_pi
    have h0 : 0 < √(2*Real.pi) := by linarith
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, lt_div_iff₀ h0]
    generalize √(2*Real.pi) = q at *
    norm_num at h2 hp ⊢; linarith [hp.1, hp.2]
  linarith

/-- Up to 0.4549 it has a chance of at least 1/2. -/
theorem chance_half (ht : t ≤ 0.4549) : 1/2 ≤ chance t 0 := by
  refine le_trans ?_ (chance_mono ht)
  have hr : √0.4549 ≤ (0.67447:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h1 : nor.real (Icc (-√0.4549) (√0.4549)) ≤ nor.real (Icc (-0.67447) 0.67447) :=
    measureReal_mono (Icc_subset_Icc (by linarith) hr)
  have h2 := (abs_le.mp (mass_poly (r := 0.67447) (by norm_num) (by norm_num))).2
  rw [chance_zero (by norm_num)]
  have h3 : nor.real (Icc (-0.67447) 0.67447) ≤ 1/2 := by
    rw [mass_eq (by norm_num)]
    have hp := root_pi
    have h0 : 0 < √(2*Real.pi) := by linarith
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ h0]
    generalize √(2*Real.pi) = q at *
    norm_num at h2 hp ⊢; linarith [hp.1, hp.2]
  linarith

end OracleCount.RandomCuts
