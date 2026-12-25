module
public import OneCut.Renewal
public import OneCut.Path
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # What a little information is worth to a tree with one pattern

In the model with constant density and slope, the tree cuts every interval by the same pattern Q
with k pieces. Cutting a node of length t saves the bias β t³ and adds the noise of k-1 contrasts.
A node of length exp x contributes `source Q θ x` to the gain from information at price 1/θ, per
unit of its length.

* `gain_limit`: the total gain per unit of length tends to `gainRate Q θ`.
* `gain_rate`: `gainRate Q θ` ~ (k-1) θ² / (18 μ t⋆) as θ → 0, where t⋆ is the length of a node at
  which cutting and not cutting cost the same. -/
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk

variable {Q : Pattern} {θ : ℝ}

/-- Number of contrasts in one cut. -/
def dof (Q : Pattern) : ℕ := Q.k-1

theorem dof_pos (Q : Pattern) : 0 < dof Q := by have := Q.two; unfold dof; omega

/-- The noise of a cut in the Brownian model. -/
theorem node_noise (Q : Pattern) : Noise pathLaw (noise Q) (dof Q) := path_noise Q

/-- A cut of a node of length t saves the bias β t³. -/
def beta (Q : Pattern) : ℝ := (1-∑ j, Q.p j^3)/12

theorem beta_pos (Q : Pattern) : 0 < beta Q := by
  have : ∑ j, Q.p j^3 < ∑ j, Q.p j := Finset.sum_lt_sum_of_nonempty
    ⟨⟨0,Q.kpos⟩,Finset.mem_univ _⟩ fun j _ => by
      have h0 := Q.pos j
      have h1 := Q.p_lt j
      nlinarith [mul_pos h0 (mul_pos (sub_pos.mpr h1) (show 0 < 1+Q.p j by linarith))]
  rw [Q.sum] at this
  exact div_pos (by linarith) (by norm_num)

/-- Logarithm of the length at which the two choices cost the same. -/
def logTie (Q : Pattern) : ℝ := log (dof Q/beta Q)/3

/-- The length t⋆ at which the two choices cost the same. -/
def tie (Q : Pattern) : ℝ := (dof Q/beta Q)^(1/3:ℝ)

theorem ratio_pos (Q : Pattern) : 0 < (dof Q:ℝ)/beta Q :=
  div_pos (by exact_mod_cast dof_pos Q) (beta_pos Q)

theorem tie_eq (Q : Pattern) : tie Q = exp (logTie Q) := by
  rw [tie,logTie,rpow_def_of_pos (ratio_pos Q)]; ring_nf

theorem bias_eq (Q : Pattern) (x : ℝ) :
    beta Q*exp (3*x) = dof Q*exp (3*(x-logTie Q)) := by
  have h : exp (3*logTie Q) = dof Q/beta Q := by
    rw [logTie,mul_div_cancel₀ _ (by norm_num),exp_log (ratio_pos Q)]
  rw [mul_sub,exp_sub,h]
  have := (beta_pos Q).ne'
  have h2 : (dof Q:ℝ) ≠ 0 := by exact_mod_cast (dof_pos Q).ne'
  field_simp

/-- The gain at one node that saves the bias a. -/
def nodeGain (Q : Pattern) (θ a : ℝ) : ℝ := gain pathLaw (noise Q) (dof Q) θ a

/-- The gain at a node of length exp x, per unit of its length. -/
def source (Q : Pattern) (θ x : ℝ) : ℝ := exp (-x)*nodeGain Q θ (beta Q*exp (3*x))

/-- The gain per unit of length of a long interval. -/
def gainRate (Q : Pattern) (θ : ℝ) : ℝ := (∫ x, source Q θ x)/mu Q

theorem source_cont (hθ : 0 < θ) : Continuous (source Q θ) :=
  (by fun_prop : Continuous fun x : ℝ => exp (-x)).mul
    ((gain_cont (node_noise Q) hθ).comp (by fun_prop))

theorem source_zero (hθ : 0 < θ) (hθ' : θ ≤ 1/4) {x : ℝ}
    (hx : 4*θ ≤ |1-exp (3*(x-logTie Q))|) : source Q θ x = 0 := by
  have h0 : (0:ℝ) < dof Q := by exact_mod_cast dof_pos Q
  rw [source,nodeGain,bias_eq,gain_zero (node_noise Q) hθ hθ',mul_zero]
  rw [← mul_one_sub,abs_mul,abs_of_pos h0]
  nlinarith

/-- A node with a gain has nearly the length of a tie. -/
theorem source_window (hθ : 0 < θ) (hθ' : θ ≤ 1/8) {x : ℝ} (hx : 3*θ ≤ |x-logTie Q|) :
    source Q θ x = 0 := by
  refine source_zero hθ (by linarith) ?_
  rcases le_total 0 (x-logTie Q) with h|h
  · rw [abs_of_nonneg h] at hx
    have := add_one_le_exp (3*(x-logTie Q))
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_of_nonpos h] at hx
    refine le_trans ?_ (le_abs_self _)
    have h1 : exp (3*(x-logTie Q)) ≤ exp (-(9*θ)) := exp_le_exp.mpr (by linarith)
    have h2 : exp (-(9*θ)) ≤ (1+9*θ)⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (9*θ)])
    have h3 : (1+9*θ)⁻¹ ≤ 1-4*θ := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith

/-- **The gain of a long interval.** -/
theorem gain_limit (hd : DenseCut Q) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) :
    Tendsto (nodeSum Q (source Q θ)) atTop (𝓝 (gainRate Q θ)) := by
  refine nodeSum_limit hd (source_cont hθ) (a := logTie Q-3*θ) (X := logTie Q+3*θ)
    (fun x hx => source_window hθ hθ' ?_) fun x hx => source_window hθ hθ' ?_
  · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (le_abs_self _)

/-- The expansion of the gain holds for every bias. -/
theorem gain_bump {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {κ : ℝ} (h : Noise P X κ) : ∃ C ≥ 0, ∀ θ, 0 < θ → θ ≤ 1/4 → ∀ a,
    |gain P X κ θ a-bump (κ*θ) (κ-a)| ≤ C*θ^2 := by
  obtain ⟨C,hC,H⟩ := gain_expand h
  refine ⟨C,hC,fun θ hθ hθ' a => ?_⟩
  rcases le_total |κ-a| (4*κ*θ) with ha|ha
  · exact H θ hθ hθ' a ha
  · have : κ*θ-|κ-a| ≤ 0 := by nlinarith [mul_pos h.pos hθ]
    rw [gain_zero h hθ hθ' ha,bump,max_eq_right this]
    simp; positivity

/-- The rescaled gain in the limit. -/
def shape (κ y : ℝ) : ℝ := max (κ-3*κ*|y|) 0^2/(4*κ)

theorem shape_integral {κ : ℝ} (hκ : 0 < κ) : ∫ y, shape κ y = κ/18 := by
  let F := fun y : ℝ => max (κ-3*κ*y) 0^2/(4*κ)
  have h1 : ∫ y, shape κ y = 2*∫ y in Ioi 0, F y := integral_comp_abs (f := F)
  have h2 : ∫ y in Ioi 0, F y = ∫ y in Ioc 0 (1/3), F y := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun y hy => ?_)
    have : 1/3 < y := by
      by_contra h; exact hy.2 ⟨hy.1,not_lt.mp h⟩
    simp only [F]
    rw [max_eq_right (by nlinarith)]; simp
  have h3 : ∫ y in Ioc 0 (1/3), F y = ∫ y in (0:ℝ)..(1/3), κ/4*(1-3*y)^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [F]
    rw [max_eq_left (by nlinarith [hy.2])]; field_simp
  have h4 : ∫ y in (0:ℝ)..(1/3), κ/4*(1-3*y)^2 = κ/36 := by
    have d (y : ℝ) : HasDerivAt (fun y : ℝ => -(κ/36)*(1-3*y)^3) (κ/4*(1-3*y)^2) y := by
      refine (((((hasDerivAt_id y).const_mul 3).const_sub 1).pow 3).const_mul (-(κ/36))).congr_deriv ?_
      simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  rw [h1,h2,h3,h4]; ring

/-- **The gain at small θ.** -/
theorem gain_rate (Q : Pattern) :
    Tendsto (fun θ => gainRate Q θ/θ^2) (𝓝[>] 0) (𝓝 (dof Q/(18*mu Q*tie Q))) := by
  let κ : ℝ := dof Q
  have hκ : 0 < κ := Nat.cast_pos.mpr (dof_pos Q)
  let s := logTie Q
  obtain ⟨C,hC,H⟩ := gain_bump (node_noise Q)
  let g := fun θ y : ℝ => source Q θ (s+θ*y)/θ
  have small : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < 1/8 := Ioo_mem_nhdsGT (by norm_num)
  have resc : ∀ᶠ θ : ℝ in 𝓝[>] 0, (∫ y, g θ y) = (∫ x, source Q θ x)/θ^2 := by
    filter_upwards [small] with θ hθ
    simp only [g]
    rw [integral_div,Measure.integral_comp_mul_left (fun x => source Q θ (s+x)) θ,
      integral_add_left_eq_self,smul_eq_mul,abs_of_pos (inv_pos.mpr hθ.1)]
    field_simp
  have form (θ y : ℝ) (hθ : 0 < θ) : g θ y =
      exp (-(s+θ*y))*(nodeGain Q θ (κ*exp (3*(θ*y)))/θ) := by
    simp only [g,source]
    rw [bias_eq,show s+θ*y-logTie Q = θ*y by simp [s]]; ring
  have bumpθ (θ v : ℝ) (hθ : 0 < θ) : bump (κ*θ) v/θ = max (κ-|v/θ|) 0^2/(4*κ) := by
    have e : max (κ*θ-|v|) 0 = θ*max (κ-|v/θ|) 0 := by
      rw [mul_max_of_nonneg _ _ hθ.le,mul_zero,abs_div,abs_of_pos hθ]
      congr 1; field_simp
    rw [bump,e]; field_simp
  have near (θ y : ℝ) (hθ : 0 < θ ∧ θ < 1/8) :
      |nodeGain Q θ (κ*exp (3*(θ*y)))/θ-max (κ-|(κ-κ*exp (3*(θ*y)))/θ|) 0^2/(4*κ)| ≤ C*θ := by
    rw [← bumpθ θ _ hθ.1,← sub_div,abs_div,abs_of_pos hθ.1,div_le_iff₀ hθ.1]
    exact (H θ hθ.1 (by linarith [hθ.2]) _).trans_eq (by ring)
  have hlim : Tendsto (fun θ => ∫ y, g θ y) (𝓝[>] 0) (𝓝 (∫ y, exp (-s)*shape κ y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (indicator (Icc (-3) 3) fun _ => exp (-s+3)*(κ/4+C)) ?_ ?_ ?_ ?_
    · filter_upwards [small] with θ hθ
      exact (((source_cont hθ.1).comp (by fun_prop)).div_const θ).aestronglyMeasurable
    · filter_upwards [small] with θ hθ
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ Icc (-3:ℝ) 3
      · rw [indicator_of_mem hy,form θ y hθ.1,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_exp]
        have h1 : max (κ-|(κ-κ*exp (3*(θ*y)))/θ|) 0^2/(4*κ) ≤ κ/4 := by
          rw [div_le_iff₀ (by positivity)]
          have : max (κ-|(κ-κ*exp (3*(θ*y)))/θ|) 0 ≤ κ :=
            max_le (by linarith [abs_nonneg ((κ-κ*exp (3*(θ*y)))/θ)]) hκ.le
          have := pow_le_pow_left₀ (le_max_right _ _) this 2
          linarith
        have h0 : 0 ≤ max (κ-|(κ-κ*exp (3*(θ*y)))/θ|) 0^2/(4*κ) := by positivity
        have h2 := abs_le.mp (near θ y hθ)
        have h3 : C*θ ≤ C := mul_le_of_le_one_right hC (by linarith [hθ.2])
        refine mul_le_mul (exp_le_exp.mpr ?_) (abs_le.mpr ⟨by linarith,by linarith⟩)
          (abs_nonneg _) (exp_pos _).le
        nlinarith [hy.1,hθ.1,hθ.2]
      · rw [indicator_of_notMem hy]
        have : source Q θ (s+θ*y) = 0 := by
          refine source_window hθ.1 hθ.2.le ?_
          rw [show s+θ*y-logTie Q = θ*y by simp [s],abs_mul,abs_of_pos hθ.1,mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hθ.1.le
          by_contra h
          exact hy (abs_le.mp (not_le.mp h).le)
        simp [g,this]
    · exact (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const measure_Icc_lt_top.ne)
    · refine Eventually.of_forall fun y => ?_
      have hw : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have e1 : Tendsto (fun θ => exp (-(s+θ*y))) (𝓝[>] 0) (𝓝 (exp (-s))) := by
        have := ((by fun_prop : Continuous fun θ : ℝ => exp (-(s+θ*y))).tendsto 0).comp hw
        simpa [Function.comp_def] using this
      have e2 : Tendsto (fun θ => (κ-κ*exp (3*(θ*y)))/θ) (𝓝[>] 0) (𝓝 (-(3*κ*y))) := by
        have d : HasDerivAt (fun θ : ℝ => κ-κ*exp (3*(θ*y))) (-(3*κ*y)) 0 := by
          refine (((((hasDerivAt_id (0:ℝ)).mul_const y).const_mul 3).exp.const_mul κ).const_sub
            κ).congr_deriv ?_
          simp; ring
        have := d.tendsto_slope_zero_right
        refine this.congr fun θ => ?_
        simp; ring
      have e3 : Tendsto (fun θ => max (κ-|(κ-κ*exp (3*(θ*y)))/θ|) 0^2/(4*κ)) (𝓝[>] 0)
          (𝓝 (shape κ y)) := by
        have hc : Continuous fun v : ℝ => max (κ-|v|) 0^2/(4*κ) := by fun_prop
        have := (hc.tendsto _).comp e2
        rwa [abs_neg,abs_mul,abs_of_pos (show 0 < 3*κ by positivity)] at this
      have e4 : Tendsto (fun θ => nodeGain Q θ (κ*exp (3*(θ*y)))/θ) (𝓝[>] 0) (𝓝 (shape κ y)) := by
        have hz : Tendsto (fun θ => nodeGain Q θ (κ*exp (3*(θ*y)))/θ-
            max (κ-|(κ-κ*exp (3*(θ*y)))/θ|) 0^2/(4*κ)) (𝓝[>] 0) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hw.const_mul C)
          filter_upwards [small] with θ hθ using near θ y hθ
        simpa using hz.add e3
      refine (e1.mul e4).congr' ?_
      filter_upwards [small] with θ hθ using (form θ y hθ.1).symm
  have hv : ∫ y, exp (-s)*shape κ y = κ/(18*tie Q) := by
    rw [integral_const_mul,shape_integral hκ,tie_eq,exp_neg]; field_simp; rfl
  rw [hv] at hlim
  have := (hlim.congr' resc).div_const (mu Q)
  have e : κ/(18*tie Q)/mu Q = dof Q/(18*mu Q*tie Q) := by
    rw [div_div]; congr 1; ring
  rw [e] at this
  refine this.congr fun θ => ?_
  rw [gainRate]; ring

end OracleCount.OneCut
