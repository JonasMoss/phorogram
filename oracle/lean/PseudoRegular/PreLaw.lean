module

public import PseudoRegular.SegmentLaw
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open BrownianReal
/-- The canonical process before taking a continuous modification. -/
def preLaw : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily

theorem coordinate_pre : IsPreBrownianReal (fun t (x : ℝ≥0 → ℝ) => x t) preLaw := by
  constructor
  intro I
  exact ⟨(Finset.measurable_restrict I).aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem pre_increment_tail (h : IsPreBrownianReal W P) (s t : ℝ≥0)
    {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ |W s ω - W t ω|} ≤
      (∫ x, ‖x‖^4 ∂gaussianReal 0 1) * dist s.val t.val ^ 2 / u^4 := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let v := nnDist s.val t.val
  have hv : 0 ≤ (v:ℝ) := v.coe_nonneg
  have hm : HasLaw (fun x : ℝ => Real.sqrt v * x) (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt hv)
  have he : MeasurableSet {x : ℝ | u ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  change P.real {ω | u ≤ |(W s - W t) ω|} ≤ _
  rw [(h.hasLaw_sub s t).measureReal_eq (p := fun x => u ≤ |x|) he,
    ← hm.measureReal_eq he,le_div_iff₀ (by positivity),mul_comm]
  have hi : Integrable (fun x : ℝ => ‖x‖^4) (gaussianReal 0 1) :=
    (IsGaussian.memLp_id _ (4:ℕ) (by simp)).integrable_norm_pow'
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => by
    change 0 ≤ (v:ℝ)^2 * ‖x‖^4; positivity) (hi.const_mul ((v:ℝ)^2)) (u^4)
  rw [integral_const_mul,mul_comm ((v:ℝ)^2)] at hb
  refine le_trans ?_ hb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  intro x hx
  have h4 := pow_le_pow_left₀ hu.le (show u ≤ |Real.sqrt v * x| from hx) 4
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,show (4:ℕ) = 2*2 by rfl,
    pow_mul (Real.sqrt v),Real.sq_sqrt hv] at h4
  exact h4


/-- One Borel–Cantelli estimate for neighboring dyadic points and for
approximating any fixed time. -/
theorem pre_increments (h : IsPreBrownianReal W P) (M : ℕ)
    (s t : ℕ → ℕ → ℝ≥0) (hd : ∀ n k, dist (s n k).val (t n k).val ≤ (1/2:ℝ)^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k < M*2^n,
      |W (s n k) ω - W (t n k) ω| < (9/10:ℝ)^n := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let C := ∫ x, ‖x‖^4 ∂gaussianReal 0 1
  have hc : 0 ≤ C := integral_nonneg fun _ => by positivity
  let B := fun (n k : ℕ) => {ω | (9/10:ℝ)^n ≤ |W (s n k) ω - W (t n k) ω|}
  let E := fun n => ⋃ k ∈ Finset.range (M*2^n), B n k
  let r : ℝ := 2 * (1/2)^2 / (9/10)^4
  have hb (n : ℕ) : P.real (E n) ≤ M*C*r^n := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (M*2^n), C * ((1/2:ℝ)^n)^2 / ((9/10:ℝ)^n)^4 := by
        refine Finset.sum_le_sum fun k _ => (pre_increment_tail h _ _ (by positivity)).trans ?_
        gcongr
        exact hd n k
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
        unfold r
        rw [div_pow (2 * (1/2:ℝ)^2),mul_pow (2:ℝ),pow_right_comm (1/2:ℝ) 2 n, pow_right_comm (9/10:ℝ) 4 n]
        push_cast
        ring
  have hr : Summable (fun n : ℕ => (M:ℝ)*C*r^n) :=
    (summable_geometric_of_lt_one (by unfold r; norm_num) (by unfold r; norm_num)).mul_left _
  have he : (∑' n, P (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, (M:ℝ)*C*r^n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg.trans (hb n)) hr]
    apply tsum_le_tsum
    intro n
    simpa using ENNReal.ofReal_le_ofReal (hb n)
  filter_upwards [ae_eventually_notMem he] with ω hw
  filter_upwards [hw] with n hn k hk
  exact lt_of_not_ge fun he => hn (mem_biUnion (Finset.mem_range.mpr hk) he)

end OracleCount.PseudoRegular
