module

public import SmallConstant.Layer
public import SharpCount.TwoBlocksModel
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # The gain of any step function

`gain_le`: let the step function s depend on the path in any way. Its earnings Σ s_k √δ g_k, less
q times the integral of s², less l times its variation (with the jump at both ends), have a mean of
at most mδ π²/(96 q l²). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open SharpRisk SharpCount.Mesh

/-! ### The integral over the levels -/

theorem exp_moment {b : ℝ} (hb : 0 < b) :
    ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (v * Real.exp (-(b*v))) = ENNReal.ofReal (1/b^2) := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := b) one_pos (by norm_num) hb
  have i1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b) (by norm_num)
    one_pos hb
  simp only [Real.rpow_one, neg_mul] at h1 i1
  have e : b ^ (-(1+1)/1 : ℝ) * (1/1) * Real.Gamma ((1+1)/1) = 1/b^2 := by
    norm_num
  rw [e] at h1
  rw [← h1]
  refine (ofReal_integral_eq_lintegral_ofReal i1 ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have : (0:ℝ) < v := hv
  positivity

theorem bose {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    ENNReal.ofReal (v / (Real.exp (a*v) - 1)) =
      ∑' n : ℕ, ENNReal.ofReal (v * Real.exp (-((((n:ℝ)+1)*a)*v))) := by
  have hr : Real.exp (-(a*v)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := mul_pos ha hv; linarith)
  have h1 := hasSum_geometric_of_lt_one (Real.exp_pos (-(a*v))).le hr
  have h2 : HasSum (fun n : ℕ => v * Real.exp (-((((n:ℝ)+1)*a)*v)))
      (v / (Real.exp (a*v) - 1)) := by
    have h3 := h1.mul_left (v * Real.exp (-(a*v)))
    have e1 : v * Real.exp (-(a*v)) * (1 - Real.exp (-(a*v)))⁻¹ = v / (Real.exp (a*v) - 1) := by
      have h4 : 1 < Real.exp (a*v) := Real.one_lt_exp_iff.2 (mul_pos ha hv)
      have h5 : Real.exp (a*v) - 1 ≠ 0 := by linarith
      rw [Real.exp_neg] at hr ⊢
      have h6 : Real.exp (a*v) ≠ 0 := (Real.exp_pos _).ne'
      have h7 : 1 - (Real.exp (a*v))⁻¹ = (Real.exp (a*v) - 1)/Real.exp (a*v) := by field_simp
      rw [h7]; field_simp
    rw [e1] at h3
    refine h3.congr_fun fun n => ?_
    have h4 : Real.exp (-((((n:ℝ)+1)*a)*v)) = Real.exp (-(a*v)) * Real.exp (-(a*v))^n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [h4]; ring
  rw [← h2.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h2.summable

theorem bose_integral {a : ℝ} (ha : 0 < a) :
    ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (v / (Real.exp (a*v) - 1)) =
      ENNReal.ofReal (Real.pi^2/(6*a^2)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun v hv => bose ha hv,
    lintegral_tsum fun n => by fun_prop]
  simp only [fun n : ℕ => exp_moment (show 0 < ((n:ℝ)+1)*a by positivity)]
  have h1 : HasSum (fun n : ℕ => 1/(((n:ℝ)+1)*a)^2) (Real.pi^2/(6*a^2)) := by
    have h2 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h2
    norm_num at h2
    have h3 := h2.mul_right (1/a^2)
    have e1 : Real.pi^2/6*(1/a^2) = Real.pi^2/(6*a^2) := by field_simp
    rw [e1] at h3
    exact h3.congr_fun fun n => by field_simp
  rw [← h1.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h1.summable).symm

theorem ofReal_int_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ v, f v ∂μ) ≤ ∫⁻ v, ENNReal.ofReal (f v) ∂μ := by
  have h1 : ∫ v, f v ∂μ ≤ ∫ v, max (f v) 0 ∂μ :=
    integral_mono hf hf.pos_part fun v => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun v => le_max_right _ _)]
  refine lintegral_congr fun v => ?_
  rcases le_total 0 (f v) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

/-! ### One path -/

/-- Earnings of s less the two charges. -/
def gain (δ q l : ℝ) (g s : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, s (k+1) * (√δ * g k) - q * ∑ k ∈ Finset.range m, δ * s (k+1)^2 -
    l * (∑ k ∈ Finset.range m, |s (k+1) - s k| + |s m|)

/-- The pushes on the level v. -/
def lift (δ q l v : ℝ) (m : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, push (2*l) (drop δ (2*q*v) g) k

theorem lift_nonneg (δ q l v : ℝ) (m : ℕ) (g : ℕ → ℝ) : 0 ≤ lift δ q l v m g :=
  Finset.sum_nonneg fun k _ => push_nonneg _ _ k

theorem side_le (δ q : ℝ) {l v : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) (g : ℕ → ℝ) {s : ℕ → ℝ}
    (h0 : s 0 = 0) (m : ℕ) : side δ q l g s m v ≤ lift δ q l v m g := by
  refine earn_le hl (drop δ (2*q*v) g) (j := fun k => ind (s k) v) ?_ (fun k => ?_) m
  · simp only [ind, h0, ite_eq_right (not_lt.2 hv)]
  · unfold ind; split_ifs <;> simp

theorem gain_path (δ q : ℝ) {l : ℝ} (hl : 0 ≤ l) (g : ℕ → ℝ) {s : ℕ → ℝ} (h0 : s 0 = 0) (m : ℕ) :
    ENNReal.ofReal (gain δ q l g s m) ≤ ∫⁻ v in Ioi (0:ℝ),
      (ENNReal.ofReal (lift δ q l v m g) + ENNReal.ofReal (lift δ q l v m fun k => -g k)) := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ m, |s k| ≤ B :=
    ⟨∑ k ∈ Finset.range (m+1), |s k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k hk =>
      Finset.single_le_sum (f := fun k => |s k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))⟩
  obtain ⟨i1, e1⟩ := side_integral δ q l g s m hB0 fun k hk => (le_abs_self _).trans (hB k hk)
  obtain ⟨i2, e2⟩ := side_integral δ q l (fun k => -g k) (fun k => -s k) m hB0
    fun k hk => (neg_le_abs _).trans (hB k hk)
  have e : gain δ q l g s m = ∫ v in (0:ℝ)..B,
      (side δ q l g s m v + side δ q l (fun k => -g k) (fun k => -s k) m v) := by
    rw [intervalIntegral.integral_add i1 i2, e1, e2, gain]
    have a1 : ∑ k ∈ Finset.range m, (√δ * g k * max (s (k+1)) 0 - q*δ * (max (s (k+1)) 0)^2) +
        ∑ k ∈ Finset.range m, (√δ * -g k * max (-s (k+1)) 0 - q*δ * (max (-s (k+1)) 0)^2) =
        ∑ k ∈ Finset.range m, s (k+1) * (√δ * g k) - q * ∑ k ∈ Finset.range m, δ * s (k+1)^2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (√δ * g k) * pos_part (s (k+1)) - q*δ * pos_sq (s (k+1))
    have a2 : ∑ k ∈ Finset.range m, (max (max (s (k+1)) (s k)) 0 - max (min (s (k+1)) (s k)) 0) +
        ∑ k ∈ Finset.range m, (max (max (-s (k+1)) (-s k)) 0 - max (min (-s (k+1)) (-s k)) 0) =
        ∑ k ∈ Finset.range m, |s (k+1) - s k| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => pos_abs _ _
    have a3 : max (s m) 0 + max (-s m) 0 = |s m| := by
      rcases le_total 0 (s m) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    linear_combination l * a2 + l * a3 - a1
  rw [e, intervalIntegral.integral_of_le hB0]
  refine (ofReal_int_le (i1.add i2).1).trans ?_
  refine (setLIntegral_mono' measurableSet_Ioc fun v hv => ?_).trans
    (lintegral_mono_set Ioc_subset_Ioi_self)
  rw [← ENNReal.ofReal_add (lift_nonneg _ _ _ _ _ _) (lift_nonneg _ _ _ _ _ _)]
  exact ENNReal.ofReal_le_ofReal (add_le_add (side_le δ q hl hv.1.le g h0 m)
    (side_le δ q hl hv.1.le _ (by rw [h0, neg_zero]) m))

/-! ### The mean -/

theorem drop_joint (δ q : ℝ) (k : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ => drop δ (2*q*p.2) p.1 k := by
  have h1 : Measurable fun p : (ℕ → ℝ) × ℝ => p.1 k := (measurable_pi_apply k).comp measurable_fst
  exact (h1.const_mul _).sub ((measurable_snd.const_mul _).mul_const _)

theorem push_joint (δ q h : ℝ) (k : ℕ)
    (H : Measurable fun p : (ℕ → ℝ) × ℝ => lev h (drop δ (2*q*p.2) p.1) k) :
    Measurable fun p : (ℕ → ℝ) × ℝ => push h (drop δ (2*q*p.2) p.1) k :=
  measurable_const.max ((H.add (drop_joint δ q k)).sub measurable_const)

theorem lev_joint (δ q h : ℝ) (k : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ => lev h (drop δ (2*q*p.2) p.1) k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_const.max (measurable_const.min (ih.add (drop_joint δ q k)))

theorem lift_joint (δ q l : ℝ) (m : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ => lift δ q l p.2 m p.1 := by
  unfold lift
  exact Finset.measurable_fun_sum _ fun k _ => push_joint δ q _ k (lev_joint δ q _ k)

theorem neg_meas : Measurable fun (g : ℕ → ℝ) (k : ℕ) => -g k := by fun_prop

/-- The mean on one level, for the path and for its negative. -/
theorem level_mean {δ q l v : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hl : 0 < l) (hv : 0 < v) (m : ℕ) :
    ∫⁻ g, (ENNReal.ofReal (lift δ q l v m g) +
      ENNReal.ofReal (lift δ q l v m fun k => -g k)) ∂gaussLaw ≤
      ENNReal.ofReal (m*δ*(4*q)) * ENNReal.ofReal (v/(Real.exp ((8*q*l)*v) - 1)) := by
  have h1 := push_mean (h := 2*l) hδ (by positivity) (show 0 < 2*q*v by positivity) m
  have m1 : Measurable fun g => ENNReal.ofReal (lift δ q l v m g) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum _ fun k _ => push_meas _ _ _ k)
  have h2 : ∫⁻ g, ENNReal.ofReal (lift δ q l v m fun k => -g k) ∂gaussLaw =
      ∫⁻ g, ENNReal.ofReal (lift δ q l v m g) ∂gaussLaw := by
    conv_rhs => rw [← SharpCount.gaussLaw_neg]
    exact (lintegral_map m1 neg_meas).symm
  rw [lintegral_add_left m1, h2, ← two_mul]
  refine (mul_le_mul_right h1 2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 2*(2*q*v)*(2*l) = 8*q*l*v by ring]
  ring

theorem pair_joint (δ q l : ℝ) (m : ℕ) : Measurable fun p : (ℕ → ℝ) × ℝ =>
    ENNReal.ofReal (lift δ q l p.2 m p.1) + ENNReal.ofReal (lift δ q l p.2 m fun k => -p.1 k) := by
  have j0 := lift_joint δ q l m
  have j2 : Measurable fun p : (ℕ → ℝ) × ℝ => ((fun k => -p.1 k, p.2) : (ℕ → ℝ) × ℝ) :=
    (neg_meas.comp measurable_fst).prodMk measurable_snd
  have a1 := ENNReal.measurable_ofReal.comp j0
  have a2 := a1.comp j2
  have a3 := a1.add a2
  simpa only [Function.comp_def, Pi.add_def] using a3

/-- **The mean gain of any step function of the path.** Nothing is asked of s, not even
measurability. -/
theorem gain_le {δ q l : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hl : 0 < l) (m : ℕ)
    (s : (ℕ → ℝ) → ℕ → ℝ) (h0 : ∀ g, s g 0 = 0) :
    ∫⁻ g, ENNReal.ofReal (gain δ q l g (s g) m) ∂gaussLaw ≤
      ENNReal.ofReal (m*δ * (Real.pi^2/(96*q*l^2))) := by
  refine (lintegral_mono fun g => gain_path δ q hl.le g (h0 g) m).trans ?_
  rw [lintegral_lintegral_swap (pair_joint δ q l m).aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioi fun v hv => level_mean hδ hq hl hv m).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, bose_integral (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

end OracleCount.SmallConstant
