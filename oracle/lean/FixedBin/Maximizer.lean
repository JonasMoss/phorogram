module

public import HistogramAIC.Clock
import FixedBin.Cone
import FixedBin.GaussianArgmax
import Mathlib.Tactic

/-! Global Brownian maximizers for oracle/note/fixed-bin/README.md,
“Different orders at the winning cut”. The linear envelope gives attainment,
and Gaussian increment variances give uniqueness on the real line. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin
open HistogramAIC.Linear Penalised.Local

private theorem linear_half :
    ∀ᵐ w ∂wiener, ∃ L > (0 : ℝ), ∀ t : ℝ≥0, |w t - w 0| ≤ 1 + L * t := by
  apply ae_iff.mpr
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε he => ?_) measureReal_nonneg
  obtain ⟨L, hL, h⟩ := cone he one_pos
  refine le_trans (measureReal_mono ?_) (h wiener_brownian 0 1 one_pos)
  intro w hw
  by_contra he'
  apply hw
  refine ⟨L, hL, fun t => ?_⟩
  have ht := le_of_not_gt (fun ht => he' ⟨t, ht⟩)
  simpa [abs_of_nonneg t.coe_nonneg] using ht

/-- One linear envelope for both halves suffices for all even powers at least two. -/
theorem ae_linear_growth :
    ∀ᵐ p ∂law, ∃ L > (0 : ℝ), ∀ x : ℝ, |W p x - W p 0| ≤ 2 + L*|x| := by
  filter_upwards [(measurePreserving_fst (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae
    linear_half, (measurePreserving_snd (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae
    linear_half] with p hl hr
  obtain ⟨L, hL, hl⟩ := hl
  obtain ⟨R, hR, hr⟩ := hr
  refine ⟨L + R, add_pos hL hR, fun x => ?_⟩
  have hp := hl x.toNNReal
  have hn := hr (-x).toNNReal
  simp only [Real.coe_toNNReal'] at hp hn
  unfold W
  rw [neg_zero, max_self, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add hp hn).trans ?_)
  have h₁ : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
  have h₂ : max (-x) 0 ≤ |x| := max_le (neg_le_abs x) (abs_nonneg x)
  linarith only [mul_le_mul_of_nonneg_left h₁ hL.le, mul_le_mul_of_nonneg_left h₂ hR.le]

/-- Outside a sufficiently large interval the value falls below its value at zero
by more than one. -/
theorem ae_coercive_even (a : ℝ) {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    ∀ᵐ p ∂law, ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| →
      a * W p x - b * x ^ m < a * W p 0 - b * (0:ℝ) ^ m - 1 := by
  filter_upwards [ae_linear_growth] with p hp
  obtain ⟨L, _, hg⟩ := hp
  refine ⟨max 1 ((|a| * (2+L)+2) / b), fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp hx
  have h₁ : |W p x - W p 0| ≤ (2+L)*|x| := by linarith only [h1, hg x]
  have h₂ := (div_le_iff₀ hb).mp h2
  have h₃ : |x|^2 ≤ x^m := (pow_le_pow_right₀ h1 hm).trans_eq (he.pow_abs x)
  have hle : a * (W p x - W p 0) + 2*|x| ≤ b * x^m := by
    calc
      _ ≤ |a * (W p x - W p 0)| + 2*|x| := by gcongr; exact le_abs_self _
      _ ≤ |a| * ((2+L)*|x|) + 2*|x| := by rw [abs_mul]; gcongr
      _ = (|a| * (2+L)+2) * |x| := by ring
      _ ≤ |x| * b * |x| := mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
      _ = b * |x|^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hb.le
  rw [zero_pow (by omega : m ≠ 0)]
  linarith only [h1, hle]

theorem ae_coercive {a b : ℝ} {m : ℕ} (_ha : a ≠ 0) (hb : 0 < b)
    (hm : m = 2 ∨ m = 4) :
    ∀ᵐ p ∂law, ∃ R : ℝ, ∀ u : ℝ, R ≤ |u| →
      a * W p u - b * u ^ m < a * W p 0 - b * (0:ℝ) ^ m - 1 :=
  ae_coercive_even a hb (by omega) (by rcases hm with rfl | rfl <;> norm_num)

private theorem increment_var (s t : ℝ) :
    Var[fun p => W p s - W p t; law] = |s-t| := by
  have h (x : ℝ) : MemLp (fun p => W p x) 2 law := (gp.hasGaussianLaw_eval x).memLp_two
  rw [variance_fun_sub (h s) (h t), ← covariance_self (h s).aemeasurable,
    ← covariance_self (h t).aemeasurable, W_cov, W_cov, W_cov, min_self, min_self,
    min_self, min_self]
  simp only [min_def, max_def, abs_eq_max_neg]
  split_ifs <;> linarith

/-- The choice on exceptional paths is immaterial. -/
def maximizer (a b : ℝ) (m : ℕ) (p : Pair) : ℝ :=
  Classical.epsilon fun x : ℝ => ∀ t : ℝ, a * W p t - b * t^m ≤ a * W p x - b * x^m

theorem ae_maximizer_even {a b : ℝ} {m : ℕ} (ha : a ≠ 0) (hb : 0 < b)
    (hm : 2 ≤ m) (he : Even m) :
    ∀ᵐ p ∂law, ∀ u : ℝ, u ≠ maximizer a b m p →
      a * W p u - b * u ^ m <
        a * W p (maximizer a b m p) - b * maximizer a b m p ^ m := by
  let G := fun (p : Pair) (t : ℝ) => a * W p t
  let q := fun t : ℝ => -(b * t^m)
  have hG : IsGaussianProcess (fun t p => G p t) law := gp.smul (fun _ => a)
  have hc (p : Pair) : Continuous (fun t : ℝ => G p t + q t) := by
    unfold G q
    have := W_cont p
    fun_prop
  have hv (s : ℝ) : Continuous (fun t => cov[fun p => G p t, fun p => G p s; law]) := by
    unfold G
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, W_cov]
    fun_prop
  have hv' (s t : ℝ) (hne : s ≠ t) : Var[fun p => G p s - G p t; law] ≠ 0 := by
    unfold G
    simp_rw [← mul_sub, variance_const_mul, increment_var]
    exact mul_ne_zero (pow_ne_zero 2 ha) (abs_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hmax : ∀ᵐ p ∂law, ∀ t, G p t + q t ≤ G p (maximizer a b m p) + q (maximizer a b m p) := by
    filter_upwards [ae_coercive_even a hb hm he] with p hp
    obtain ⟨R, hR⟩ := hp
    have ht : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun x => Real.norm_eq_abs x
    refine Classical.epsilon_spec ((hc p).exists_forall_ge' 0 ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop R)] with t h
    exact (hR t h).le.trans (sub_le_self _ zero_le_one)
  have h := EmpiricalProcess.GaussianArgmax.ae_upperSemicontinuous_and_lt_of_isMax
    hG q (ae_of_all _ hc) hv hv' hmax
  exact h.mono fun _ hp => hp.2

theorem ae_maximizer {a b : ℝ} {m : ℕ} (ha : a ≠ 0) (hb : 0 < b)
    (hm : m = 2 ∨ m = 4) :
    ∀ᵐ p ∂law, ∀ u : ℝ, u ≠ maximizer a b m p →
      a * W p u - b * u ^ m <
        a * W p (maximizer a b m p) - b * maximizer a b m p ^ m :=
  ae_maximizer_even ha hb (by omega) (by rcases hm with rfl | rfl <;> norm_num)

end OracleCount.FixedBin
