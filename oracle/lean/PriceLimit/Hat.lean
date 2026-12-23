module

public import PriceLimit.Defs
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The function h(x) = E (|g| - |x|)₊

`hat_le_sq` and `gauss_tail` come from one shift of the Gaussian density. `hat_lip` bounds the
change of h, `hat_integral` says that h has integral 1, and `hat_eq` is the form E|x+g| - |x|.
`count_le` and `exp_sum_le` count the blocks in which a curve is close to the path. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

/-- The standard normal law. -/
local notation "γ" => gaussianReal 0 1

/-! ### Integrals over the normal law -/

theorem abs_integrable : Integrable (fun z : ℝ => |z|) γ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact h.abs

theorem gsq_integrable : Integrable (fun z : ℝ => z^2) γ :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

theorem gsq_integral : ∫ z, z^2 ∂γ = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem gauss_neg (f : ℝ → ℝ) : ∫ z, f (-z) ∂γ = ∫ z, f z ∂γ := by
  have h : MeasurePreserving (fun z : ℝ => -z) γ γ :=
    ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩
  exact h.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

theorem gauss_neg_integrable {f : ℝ → ℝ} (hf : Integrable f γ) :
    Integrable (fun z => f (-z)) γ := by
  have h : MeasurePreserving (fun z : ℝ => -z) γ γ :=
    ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩
  exact (h.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hf

/-- The integral as an integral with the density. -/
theorem gauss_dens (f : ℝ → ℝ) :
    ∫ z, f z ∂γ = ∫ z, gaussianPDFReal 0 1 z * f z := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl

theorem dens_integrable {f : ℝ → ℝ} (hf : Integrable f γ) :
    Integrable (fun z => gaussianPDFReal 0 1 z * f z) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
  have h := (integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)).1 hf
  refine h.congr (ae_of_all _ fun z => ?_)
  simp [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]

/-- Shift by r ≥ 0: the density loses the factor exp(-r²/2). -/
theorem gauss_shift {f : ℝ → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t ≤ 0, f t = 0)
    (hf : Integrable f γ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z, f (z - r) ∂γ ≤ Real.exp (-r^2/2) * ∫ z, f z ∂γ := by
  rw [gauss_dens, gauss_dens, ← integral_const_mul,
    ← integral_add_right_eq_self (fun z => gaussianPDFReal 0 1 z * f (z - r)) r]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun z => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (h0 _))
    ((dens_integrable hf).const_mul _) (ae_of_all _ fun z => ?_)
  simp only [add_sub_cancel_right]
  rcases le_total z 0 with hz | hz
  · simp [h1 z hz]
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (h0 z)
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero]
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith [mul_nonneg hz hr]

/-! ### Tails -/

/-- One-sided tail. -/
theorem gauss_tail_one {r : ℝ} (hr : 0 ≤ r) : (γ).real (Ioi r) ≤ Real.exp (-r^2/2) / 2 := by
  have hi : Integrable ((Ioi (0:ℝ)).indicator fun _ => (1:ℝ)) γ :=
    (integrable_const _).indicator measurableSet_Ioi
  have h := gauss_shift (f := (Ioi (0:ℝ)).indicator fun _ => (1:ℝ))
    (fun t => indicator_nonneg (fun _ _ => zero_le_one) t)
    (fun t ht => indicator_of_notMem (by simpa using ht) _) hi hr
  have e : ∀ z : ℝ, (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) (z - r) =
      (Ioi r).indicator (fun _ => (1:ℝ)) z := fun z => by simp [indicator]
  simp only [e] at h
  rw [integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  have h2 : (γ).real (Ioi (0:ℝ)) ≤ 1/2 := by
    have a1 := gauss_neg ((Ioi (0:ℝ)).indicator fun _ => (1:ℝ))
    have a2 := integral_add hi (gauss_neg_integrable hi)
    have a3 : ∫ z, ((Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) z +
        (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) (-z)) ∂γ ≤ ∫ _z, (1:ℝ) ∂γ := by
      refine integral_mono (hi.add (gauss_neg_integrable hi)) (integrable_const _) fun z => ?_
      simp only [indicator, mem_Ioi, Left.neg_pos_iff]
      split_ifs <;> first | (exfalso; linarith) | norm_num
    rw [a2, a1, integral_indicator_const _ measurableSet_Ioi] at a3
    simp at a3
    linarith
  calc _ ≤ _ := h
    _ ≤ Real.exp (-r^2/2) * (1/2) := by gcongr
    _ = _ := by ring

/-- Two-sided tail. -/
theorem gauss_tail {r : ℝ} (hr : 0 ≤ r) : (γ).real {z | r < |z|} ≤ Real.exp (-r^2/2) := by
  have h1 : {z : ℝ | r < |z|} ⊆ Ioi r ∪ (fun z => -z) ⁻¹' Ioi r := fun z hz => by
    rcases lt_abs.1 (show r < |z| from hz) with h | h
    · exact .inl h
    · exact .inr h
  have h2 : (γ).real ((fun z => -z) ⁻¹' Ioi r) = (γ).real (Ioi r) := by
    rw [← map_measureReal_apply measurable_neg measurableSet_Ioi]; simp [gaussianReal_map_neg]
  have h3 := (measureReal_mono (μ := γ) h1).trans (measureReal_union_le _ _)
  rw [h2] at h3
  linarith [gauss_tail_one hr]

/-! ### Bounds for h -/

theorem hat_int (x : ℝ) : Integrable (fun z => max (|z| - |x|) 0) γ := by
  refine abs_integrable.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_nonneg x]) (abs_nonneg z)

theorem hat_nonneg (x : ℝ) : 0 ≤ hat x := integral_nonneg fun _ => le_max_right _ _

theorem hat_abs (x : ℝ) : hat |x| = hat x := by simp [hat]

theorem abs_mean_le : ∫ z, |z| ∂γ ≤ 1 := by
  have h : ∫ z, |z| ∂γ ≤ ∫ z, (1 + z^2)/2 ∂γ :=
    integral_mono abs_integrable (((integrable_const _).add gsq_integrable).div_const 2)
      fun z => by
        change |z| ≤ (1+z^2)/2
        nlinarith [sq_nonneg (|z|-1), sq_abs z]
  rw [integral_div, integral_add (integrable_const _) gsq_integrable, gsq_integral] at h
  simp at h; linarith

theorem pos_int : Integrable (fun z : ℝ => max z 0) γ := by
  refine abs_integrable.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self z) (abs_nonneg z)

theorem pos_shift_int (r : ℝ) : Integrable (fun z : ℝ => max (z - r) 0) γ := by
  refine (abs_integrable.add (integrable_const |r|)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by simp only [Pi.add_apply]; linarith [le_abs_self z, neg_abs_le r])
    (by simp only [Pi.add_apply]; positivity)

theorem hat_le_sq (x : ℝ) : hat x ≤ Real.exp (-x^2/2) := by
  rw [← hat_abs, ← sq_abs]
  set r := |x|
  have hr : 0 ≤ r := abs_nonneg x
  -- the two sides
  have split (r : ℝ) (hr : 0 ≤ r) : ∫ z, max (|z| - r) 0 ∂γ = 2 * ∫ z, max (z - r) 0 ∂γ := by
    have h1 := gauss_neg fun z => max (z - r) 0
    rw [two_mul]
    nth_rewrite 2 [← h1]
    rw [← integral_add (pos_shift_int r) (gauss_neg_integrable (pos_shift_int r))]
    congr 1; ext z
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz, max_eq_right (by linarith : -z - r ≤ 0), add_zero]
    · rw [abs_of_nonpos hz, max_eq_right (by linarith : z - r ≤ 0), zero_add]
  have h1 := gauss_shift (f := fun t => max t 0) (fun t => le_max_right _ _)
    (fun t ht => max_eq_right ht) pos_int hr
  have h2 := split 0 le_rfl
  have h5 (z : ℝ) : max |z| 0 = |z| := max_eq_left (abs_nonneg z)
  simp only [sub_zero, h5] at h2
  rw [hat, abs_of_nonneg hr, split r hr]
  have h3 := abs_mean_le
  have h4 := Real.exp_pos (-r^2/2)
  nlinarith

theorem hat_le (x : ℝ) : hat x ≤ 2*Real.exp (-|x|) := by
  refine (hat_le_sq x).trans ?_
  have h1 : Real.exp (-x^2/2) ≤ Real.exp (1/2) * Real.exp (-|x|) := by
    rw [← Real.exp_add]; gcongr; nlinarith [sq_nonneg (|x|-1), sq_abs x]
  have h2 : Real.exp (1/2) ≤ 2 := by
    have h3 := Real.exp_one_lt_d9
    have h4 : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1/2)]
  exact h1.trans (by gcongr)

theorem hat_le_one (x : ℝ) : hat x ≤ 1 :=
  (hat_le_sq x).trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))

theorem hat_lip (x y : ℝ) :
    |hat x - hat y| ≤ |x-y| * Real.exp (1/2 + |x-y|)*Real.exp (-|x|) := by
  set r := min |x| |y|
  have hr : 0 ≤ r := le_min (abs_nonneg _) (abs_nonneg _)
  have hm : MeasurableSet {z : ℝ | r < |z|} := measurableSet_lt measurable_const (by fun_prop)
  have h1 : |hat x - hat y| ≤ ∫ z, {z : ℝ | r < |z|}.indicator (fun _ => |x-y|) z ∂γ := by
    rw [hat, hat, ← integral_sub (hat_int x) (hat_int y), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_const _).indicator hm) (ae_of_all _ fun z => ?_)
    by_cases hz : r < |z|
    · rw [indicator_of_mem (show z ∈ {z : ℝ | r < |z|} from hz), Real.norm_eq_abs]
      refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
      rw [show |z| - |x| - (|z| - |y|) = |y| - |x| by ring, abs_sub_comm x y]
      exact abs_abs_sub_abs_le_abs_sub y x
    · rw [indicator_of_notMem (show z ∉ {z : ℝ | r < |z|} from hz)]
      have h2 := le_min_iff.1 (not_lt.1 hz)
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
  rw [integral_indicator_const _ hm, smul_eq_mul] at h1
  have h2 := gauss_tail hr
  have h3 : |x| - |x-y| ≤ r := by
    refine le_min (by linarith [abs_nonneg (x-y)]) ?_
    linarith [abs_sub_abs_le_abs_sub x y]
  calc _ ≤ _ := h1
    _ ≤ Real.exp (-r^2/2) * |x-y| := by gcongr
    _ ≤ Real.exp ((1/2 + |x-y|) + -|x|) * |x-y| := by
        gcongr; nlinarith [sq_nonneg (r-1)]
    _ = _ := by rw [Real.exp_add]; ring

theorem hat_continuous : Continuous hat := by
  have h : LipschitzWith 1 hat := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, hat, hat,
      ← integral_sub (hat_int x) (hat_int y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const |x-y|) (ae_of_all _ fun z => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [show |z| - |x| - (|z| - |y|) = |y| - |x| by ring, abs_sub_comm x y]
    exact abs_abs_sub_abs_le_abs_sub y x
  exact h.continuous

/-! ### The integral of h -/

/-- An integral over a half line of a function that is 0 after a. -/
theorem cut_integral {F : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, a < x → F x = 0) :
    ∫ x in Ioi 0, F x = ∫ x in (0:ℝ)..a, F x := by
  rw [intervalIntegral.integral_of_le ha]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) measurableSet_Ioi
    Ioc_subset_Ioi_self fun x hx => h x (not_le.1 fun h1 => hx.2 ⟨hx.1, h1⟩)

theorem tri_integral (z : ℝ) : Integrable (fun x : ℝ => max (|z| - |x|) 0) ∧
    ∫ x : ℝ, max (|z| - |x|) 0 = z^2 := by
  have hs : Function.support (fun x : ℝ => max (|z| - |x|) 0) ⊆ Icc (-|z|) |z| := fun x hx => by
    refine abs_le.1 (not_lt.1 fun h => hx (max_eq_right (by linarith)))
  have hc : Continuous fun x : ℝ => max (|z| - |x|) 0 := by fun_prop
  refine ⟨hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs), ?_⟩
  rw [integral_comp_abs (f := fun x => max (|z| - x) 0),
    cut_integral (abs_nonneg z) fun x hx => max_eq_right (by linarith)]
  have : ∫ x in (0:ℝ)..|z|, max (|z| - x) 0 = ∫ x in (0:ℝ)..|z|, (|z| - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (abs_nonneg z)] at hx
    exact max_eq_left (by linarith [hx.2])
  rw [this, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  nlinarith [sq_abs z]

theorem hat_prod : Integrable (fun p : ℝ × ℝ => max (|p.2| - |p.1|) 0)
    ((volume : Measure ℝ).prod γ) := by
  have hc : Continuous fun p : ℝ × ℝ => max (|p.2| - |p.1|) 0 := by fun_prop
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2
    ⟨ae_of_all _ fun z => (tri_integral z).1, gsq_integrable.congr (ae_of_all _ fun z => ?_)⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right (_:ℝ) 0)]
  exact (tri_integral z).2.symm

theorem hat_integrable : Integrable hat := hat_prod.integral_prod_left

theorem hat_integral : ∫ x, hat x = 1 := by
  unfold hat
  rw [integral_integral_swap hat_prod]
  simp only [(tri_integral _).2, gsq_integral]

/-! ### The value at 1 -/

theorem abs_mean : ∫ z, |z| ∂γ = 2*(√(2*Real.pi))⁻¹ := by
  rw [gauss_dens]
  have h1 := integral_comp_abs (f := fun x => (√(2*Real.pi))⁻¹ * (x^(1:ℝ) *
    Real.exp (-(1/2)*x^(2:ℝ))))
  rw [integral_const_mul (μ := volume.restrict (Ioi 0)),
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)] at h1
  have h2 : ((1/2:ℝ)^(-((1:ℝ)+1)/2) * (1/2) * Real.Gamma ((1+1)/2)) = 1 := by
    norm_num [Real.Gamma_one, Real.rpow_neg_one]
  rw [h2, mul_one] at h1
  rw [← h1]
  congr 1; ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.rpow_one, Real.rpow_two,
    sq_abs]
  rw [show -x^2/2 = -(1/2)*x^2 by ring]; ring

theorem hat_one : 1/7 < hat 1 := by
  set c := (√(2*Real.pi))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  -- the inner part
  have hi : Integrable (fun z : ℝ => max (1 - |z|) 0) γ := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_nonneg z]) zero_le_one
  have h1 : hat 1 = ∫ z, |z| ∂γ - 1 + ∫ z, max (1 - |z|) 0 ∂γ := by
    have e1 : Integrable (fun z : ℝ => |z| - 1) γ := abs_integrable.sub (integrable_const _)
    have : ∫ z, (|z| - 1) ∂γ = ∫ z, |z| ∂γ - 1 := by
      rw [integral_sub abs_integrable (integrable_const _)]; simp
    rw [← this, ← integral_add e1 hi, hat]
    congr 1; ext z
    rw [abs_one]
    rcases le_total |z| 1 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have h2 : 2*(c*(11/24)) ≤ ∫ z, max (1 - |z|) 0 ∂γ := by
    rw [gauss_dens]
    have e : (fun z => gaussianPDFReal 0 1 z * max (1 - |z|) 0) =
        fun z => (fun x => c * (Real.exp (-x^2/2) * max (1 - x) 0)) |z| := by
      ext z; simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, sq_abs, hc]; ring
    have hcont : Continuous fun x : ℝ => c * (Real.exp (-x^2/2) * max (1 - x) 0) := by fun_prop
    rw [e, integral_comp_abs (f := fun x => c * (Real.exp (-x^2/2) * max (1 - x) 0)),
      cut_integral zero_le_one fun x hx => by
        rw [max_eq_right (by linarith : 1 - x ≤ 0)]; simp]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have e2 : ∫ x in (0:ℝ)..1, c*(1 - x - x^2/2 + x^3/2) = c*(11/24) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have ii (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
        hf.intervalIntegrable _ _
      rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
        intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
        intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop))]
      simp only [intervalIntegral.integral_div, integral_pow, integral_id,
        intervalIntegral.integral_const]
      norm_num
    rw [← e2]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hcont.intervalIntegrable _ _)
      fun x hx => ?_
    have h3 := Real.add_one_le_exp (-x^2/2)
    have h4 : 0 ≤ 1 - x := by linarith [hx.2]
    rw [max_eq_left h4]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  have h3 : 49/125 < c := by
    rw [hc, lt_inv_comm₀ (by norm_num) (by positivity), Real.sqrt_lt' (by norm_num)]
    have := Real.pi_lt_d4
    norm_num; linarith
  rw [h1, abs_mean, ← hc]
  linarith

/-- The form E|x+g| - |x|. -/
theorem hat_eq (x : ℝ) : hat x = ∫ z, |x+z| ∂γ - |x| := by
  have hi : Integrable (fun z : ℝ => |x+z|) γ := by
    refine ((integrable_const |x|).add abs_integrable).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]; exact abs_add_le x z
  have h1 := gauss_neg fun z => |x+z|
  have h2 := integral_add hi (gauss_neg_integrable hi)
  have h3 : ∫ z, (|x+z| + |x + -z|) ∂γ = ∫ z, 2*(max (|z| - |x|) 0 + |x|) ∂γ := by
    congr 1; ext z
    rcases le_total |z| |x| with h | h
    · rw [max_eq_right (by linarith)]
      rcases abs_cases x with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases abs_cases z with ⟨e, f⟩ | ⟨e, f⟩ <;>
        rcases abs_cases (x+z) with ⟨k, l⟩ | ⟨k, l⟩ <;>
        rcases abs_cases (x + -z) with ⟨m, n⟩ | ⟨m, n⟩ <;> linarith
    · rw [max_eq_left (by linarith)]
      rcases abs_cases x with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases abs_cases z with ⟨e, f⟩ | ⟨e, f⟩ <;>
        rcases abs_cases (x+z) with ⟨k, l⟩ | ⟨k, l⟩ <;>
        rcases abs_cases (x + -z) with ⟨m, n⟩ | ⟨m, n⟩ <;> linarith
  rw [h3, h1, integral_const_mul, integral_add (hat_int x) (integrable_const _)] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  rw [hat]; linarith

/-! ### Counting blocks -/

variable {d A r : ℝ} {b m : ℕ} {e : ℕ → ℝ}

/-- One level: the blocks with a distance at most one root of the length. -/
theorem count_one (hd : 0 < d) (hb : 0 < b) (y : ℝ)
    (h : locT d b m (fun x => e x - y*√(b*d)) ≤ A*(m*d)) :
    (((Finset.range (m/b)).filter fun i => |e (i*b)/√(b*d) - y| ≤ 1).card : ℝ) ≤
      7*A*(m*d)/√(b*d) := by
  have hw : 0 < √(b*d) := by positivity
  rw [le_div_iff₀ hw]
  have h1 : (((Finset.range (m/b)).filter fun i => |e (i*b)/√(b*d) - y| ≤ 1).card : ℝ) *
      (√(b*d)*(1/7)) ≤ locT d b m (fun x => e x - y*√(b*d)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun i _ _ => mul_nonneg hw.le (hat_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    have h2 : (e (i*b) - y*√(b*d))/√(b*d) = e (i*b)/√(b*d) - y := by field_simp
    refine hat_one.le.trans ?_
    unfold hat
    refine integral_mono (hat_int 1) (hat_int _) fun z => ?_
    have h3 := (Finset.mem_filter.1 hi).2
    simp only [abs_one, h2]
    gcongr
  linarith

/-- (1.2), first part. -/
theorem count_le (hd : 0 < d) (hb : 0 < b) (hr : 0 ≤ r)
    (h : ∀ y, locT d b m (fun x => e x - y) ≤ A*(m*d)) :
    (((Finset.range (m/b)).filter fun i => |e (i*b)| ≤ r*√(b*d)).card : ℝ) ≤
      7*(r+1)*A*(m*d)/√(b*d) := by
  classical
  have hw : 0 < √(b*d) := by positivity
  set F := (Finset.range (m/b)).filter fun i => |e (i*b)| ≤ r*√(b*d)
  -- the levels -r + 1 + 2k, for k up to r
  set n := ⌊r⌋₊ + 1
  have hn : (n:ℝ) ≤ r + 1 := by push_cast [n]; linarith [Nat.floor_le hr]
  have hn2 : r < n := by push_cast [n]; exact Nat.lt_floor_add_one r
  have hsub : F ⊆ (Finset.range n).biUnion fun k =>
      (Finset.range (m/b)).filter fun i => |e (i*b)/√(b*d) - (-r+1+2*k)| ≤ 1 := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    have h3 : |e (i*b)/√(b*d)| ≤ r := by rwa [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    set x := e (i*b)/√(b*d)
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have h6 : 0 ≤ (x+r)/2 := by linarith
    refine Finset.mem_biUnion.2 ?_
    rcases Nat.lt_or_ge ⌊(x+r)/2⌋₊ n with h7 | h7
    · refine ⟨_, Finset.mem_range.2 h7, Finset.mem_filter.2 ⟨h1, abs_le.2 ⟨?_, ?_⟩⟩⟩
      · linarith [Nat.floor_le h6]
      · linarith [Nat.lt_floor_add_one ((x+r)/2)]
    · have := (Nat.le_floor_iff h6).1 h7
      linarith
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (F.card : ℝ) ≤ ∑ _k ∈ Finset.range n, 7*A*(m*d)/√(b*d) :=
    (Nat.cast_le.2 h1).trans (by
      push_cast; exact Finset.sum_le_sum fun k _ => count_one hd hb _ (h _))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h0 : 0 ≤ 7*A*(m*d)/√(b*d) := (Nat.cast_nonneg _).trans (count_one hd hb 0 (h _))
  calc _ ≤ _ := h2
    _ ≤ (r+1)*(7*A*(m*d)/√(b*d)) := by gcongr
    _ = _ := by ring

/-- A sum over integers. -/
theorem int_sum_le (S : Finset ℤ) :
    ∑ k ∈ S, Real.exp (-|(k:ℝ)|) ≤ 1 + 2/(Real.exp 1 - 1) := by
  set q := Real.exp (-1) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hpow (n : ℕ) : Real.exp (-(n:ℝ)) = q^n := by rw [hq, ← Real.exp_natCast_mul]; ring_nf
  have hs := summable_geometric_of_lt_one hq0.le hq1
  -- nonnegative and negative integers
  have h1 : ∑ k ∈ S.filter (0 ≤ ·), Real.exp (-|(k:ℝ)|) ≤ (1-q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0.le hq1]
    refine le_trans (le_of_eq ?_) (hs.sum_le_tsum ((S.filter (0 ≤ ·)).image Int.toNat)
      fun n _ => by positivity)
    rw [Finset.sum_image fun a ha b hb h => ?_]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have h0 := (Finset.mem_filter.1 hk).2
      rw [← hpow, abs_of_nonneg (by exact_mod_cast h0)]
      congr 2
      exact_mod_cast (Int.toNat_of_nonneg h0).symm
    · have h0 := (Finset.mem_filter.1 ha).2
      have h0' := (Finset.mem_filter.1 hb).2
      omega
  have h2 : ∑ k ∈ S.filter (¬ 0 ≤ ·), Real.exp (-|(k:ℝ)|) ≤ q*(1-q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0.le hq1, ← tsum_mul_left]
    refine le_trans (le_of_eq ?_) ((hs.mul_left q).sum_le_tsum
      ((S.filter (¬ 0 ≤ ·)).image fun k => (-k-1).toNat) fun n _ => by positivity)
    rw [Finset.sum_image fun a ha b hb h => ?_]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have h0 := (Finset.mem_filter.1 hk).2
      have h3 : (((-k-1).toNat : ℕ) : ℤ) = -k-1 := Int.toNat_of_nonneg (by omega)
      have h4 : (((-k-1).toNat : ℕ) : ℝ) = -k-1 := by exact_mod_cast h3
      have h5 : (k:ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      rw [← hpow, h4, hq, ← Real.exp_add, abs_of_nonpos h5]
      congr 1; ring
    · have h0 := (Finset.mem_filter.1 ha).2
      have h0' := (Finset.mem_filter.1 hb).2
      omega
  rw [← Finset.sum_filter_add_sum_filter_not S (0 ≤ ·)]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  have he : Real.exp 1 = q⁻¹ := by rw [hq, Real.exp_neg, inv_inv]
  have h3 : 1 - q ≠ 0 := by linarith
  rw [he]
  have h4 : q⁻¹ - 1 ≠ 0 := by
    have := (one_lt_inv₀ hq0).2 hq1
    linarith
  field_simp
  ring

/-- (1.2), second part. -/
theorem exp_sum_le (hd : 0 < d) (hb : 0 < b)
    (h : ∀ y, locT d b m (fun x => e x - y) ≤ A*(m*d)) :
    ∑ i ∈ Finset.range (m/b), Real.exp (-(|e (i*b)| / √(b*d))) ≤ 25*A*(m*d)/√(b*d) := by
  classical
  have hw : 0 < √(b*d) := by positivity
  set x : ℕ → ℝ := fun i => e (i*b)/√(b*d)
  set F := Finset.range (m/b)
  set T := A*(m*d)/√(b*d)
  have h0 : 0 ≤ 7*T := by
    have := (Nat.cast_nonneg _).trans (count_one hd hb 0 (h _))
    calc _ ≤ _ := this
      _ = _ := by simp only [T]; ring
  have h1 (k : ℤ) : ∑ i ∈ F.filter (fun i => round (x i) = k), Real.exp (-|x i|) ≤
      Real.exp (1/2) * Real.exp (-|(k:ℝ)|) * (7*T) := by
    have h2 : (((F.filter fun i => round (x i) = k).card : ℕ) : ℝ) ≤ 7*T := by
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_))
        ((count_one hd hb (k:ℝ) (h _)).trans (le_of_eq (by simp only [T]; ring)))
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨a1, ?_⟩
      have := abs_sub_round (x i)
      rw [a2] at this
      exact this.trans (by norm_num)
    calc _ ≤ ∑ _i ∈ F.filter (fun i => round (x i) = k),
          Real.exp (1/2) * Real.exp (-|(k:ℝ)|) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have a2 := (Finset.mem_filter.1 hi).2
          have := abs_sub_round (x i)
          rw [a2, abs_sub_comm] at this
          rw [← Real.exp_add]; gcongr
          linarith [abs_sub_abs_le_abs_sub (k:ℝ) (x i)]
      _ = Real.exp (1/2) * Real.exp (-|(k:ℝ)|) * ((F.filter fun i => round (x i) = k).card) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by gcongr
  have h3 : ∑ i ∈ F, Real.exp (-|x i|) ≤
      Real.exp (1/2) * (1 + 2/(Real.exp 1 - 1)) * (7*T) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := F.image fun i => round (x i))
      fun i hi => Finset.mem_image_of_mem _ hi]
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    gcongr
    exact int_sum_le _
  have h4 : Real.exp (1/2) * (1 + 2/(Real.exp 1 - 1)) * 7 ≤ 25 := by
    have a1 := Real.exp_one_lt_d9
    have a2 := Real.exp_one_gt_d9
    have a3 : Real.exp (1/2) ≤ 1.649 := by
      have a4 : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      by_contra a5
      have a6 := not_le.1 a5
      nlinarith
    have a7 : 2/(Real.exp 1 - 1) ≤ 1.164 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have a8 : 0 ≤ 2/(Real.exp 1 - 1) := div_nonneg zero_le_two (by linarith)
    calc _ ≤ (1.649:ℝ) * (1 + 1.164) * 7 := by gcongr
      _ ≤ 25 := by norm_num
  have h5 : ∑ i ∈ F, Real.exp (-(|e (i*b)| / √(b*d))) = ∑ i ∈ F, Real.exp (-|x i|) :=
    Finset.sum_congr rfl fun i _ => by simp only [x]; rw [abs_div, abs_of_pos hw]
  rw [h5]
  have hT : 0 ≤ T := by linarith
  calc _ ≤ _ := h3
    _ = Real.exp (1/2) * (1 + 2/(Real.exp 1 - 1)) * 7 * T := by ring
    _ ≤ 25*T := by gcongr
    _ = _ := by simp only [T]; ring

end OracleCount.PriceLimit
