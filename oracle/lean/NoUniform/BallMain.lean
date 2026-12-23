module

public import NoUniform.BallAverage
public import NoUniform.BallBase
import Mathlib.Tactic

/-! # No rule is uniformly sharp on a ball in H¹[0,1]

For every density f₀ in H¹[0,1], every δ > 0, every rule and every large n there is a density f
within distance δ of f₀ in H¹[0,1] for which the risk of the rule exceeds the oracle risk by the
factor 1 + c min(δ²,1). Here c > 0 depends on f₀ only. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open GeneralPilot

/-- The extension of a density by constants, on [0,1]. -/
theorem ext_h1 {f : ℝ → ℝ} (h : H1Density f) : H1Density (ext f) ∧
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), ext f x = f x ∧ deriv (ext f) x = deriv f x := by
  have hd : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), ext f x = f x ∧ deriv (ext f) x = deriv f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume 1)] with x hx h1
    refine ⟨ext_eq (Ioc_subset_Icc_self hx), Filter.EventuallyEq.deriv_eq ?_⟩
    filter_upwards [Ioo_mem_nhds hx.1 (hx.2.lt_of_ne h1)] with y hy
    exact ext_eq (Ioo_subset_Icc_self hy)
  refine ⟨⟨h.ac.congr fun x hx => (ext_eq (by rwa [uIcc_of_le zero_le_one] at hx)).symm, ?_,
    fun x _ => h.nonneg _ (clip_mem x), h.dens.mass⟩, hd⟩
  refine h.sq.congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [hd] with x hx
  rw [hx.2]

/-- **No rule is uniformly sharp on a ball in H¹[0,1].** Let f₀ be any density in H¹[0,1]. There
is c > 0 that depends on f₀ only. For every δ > 0, all large n and every rule B some density f
within distance δ of f₀ in H¹[0,1] makes the risk of B at least 1 + c min(δ²,1) times the oracle
risk. The oracle risk is finite and positive, so f is not uniform. The threshold for n does not
depend on the rule. The rule is any function of the sample. As its loss need not be measurable,
the risk is the upper integral: the bound holds for every measurable majorant G of the loss. -/
theorem no_uniform_ball {f₀ : ℝ → ℝ} (h₀ : H1Density f₀) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n ≥ N, ∀ B : (Fin n → ℝ) → Bins, (∀ X, FreePartition (B X)) →
      ∃ f : ℝ → ℝ, H1Density f ∧
        (∫ x in (0:ℝ)..1, (f x - f₀ x)^2) + (∫ x in (0:ℝ)..1, (deriv f x - deriv f₀ x)^2) ≤ δ^2 ∧
        Integrable (oracleLoss f) (sampleLaw f n) ∧ 0 < ∫ X, oracleLoss f X ∂sampleLaw f n ∧
        ∀ G : (Fin n → ℝ) → ℝ≥0∞, Measurable G →
          (∀ᵐ X ∂sampleLaw f n, ENNReal.ofReal (histLoss f X (B X)) ≤ G X) →
          ENNReal.ofReal ((1 + c*min (δ^2) 1) * ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
            ∫⁻ X, G X ∂sampleLaw f n := by
  obtain ⟨b, c₁, hb, hb1, hc₁, bad⟩ := flat_bad
  obtain ⟨h₁, hd⟩ := ext_h1 h₀
  have he : ext (ext f₀) = ext f₀ := funext fun x => (ext_eq (f := f₀) (clip_mem x) :)
  obtain ⟨u, C, hu, hC, m₀, hm₀, near⟩ := flat_near h₁ he hb hb1
  have hm₀' : (1:ℝ) ≤ m₀ := by exact_mod_cast hm₀
  refine ⟨c₁*u/((C+1)*(m₀+C+1)), by positivity, fun δ hδ => ?_⟩
  set d := min (δ^2) 1
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := min_le_right _ _
  -- the length of the linear piece
  let m := max m₀ ⌈C/d⌉₊
  have hm : m₀ ≤ m := le_max_left _ _
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm₀.trans hm
  have hmd : C/m ≤ d := by
    have h1 : C/d ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hd0] at h1
    rw [div_le_iff₀ hm0]; linarith
  have hmu : m*d ≤ m₀+C+1 := by
    have h1 : (m:ℝ) ≤ m₀ + (C/d + 1) := by
      have h2 := (Nat.ceil_lt_add_one (show 0 ≤ C/d by positivity)).le
      have h3 : 0 ≤ C/d := by positivity
      rcases max_choice m₀ ⌈C/d⌉₊ with h | h <;> simp only [m, h] <;> linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hd0.le
    have h3 : C/d*d = C := by field_simp
    have h4 := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ (m₀:ℝ) by linarith)
    linarith
  obtain ⟨f₁, lo, k, F, hE, hdist⟩ := near m hm
  obtain ⟨N, hN⟩ := bad f₁ lo (u/m) k F
  refine ⟨N, fun n hn B hB => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ := hN n hn B hB
  refine ⟨_, h4, ?_, h5, h6, fun G hG hle => le_trans (ENNReal.ofReal_le_ofReal ?_) (h7 G hG hle)⟩
  · refine le_trans (le_of_eq ?_) ((hdist φ h1 h2 h3).trans (hmd.trans (min_le_left _ _)))
    simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
    congr 1 <;> refine integral_congr_ae ?_ <;> filter_upwards [hd] with x hx
    · rw [hx.1]
    · rw [hx.2]
  · refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) h6.le
    have hE0 : 0 ≤ ∫ x in (0:ℝ)..1, deriv f₁ x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    have e : c₁*u/((C+1)*(m₀+C+1))*d = c₁*u*(m*d)/((C+1)*(m₀+C+1)*m) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have e2 : c₁*(u/m)*((C+1)*(m₀+C+1)*m) = c₁*u*((m₀+C+1)*(C+1)) := by field_simp
    rw [e2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hmu (by linarith) (by linarith) (by positivity))
      (by positivity)

/-- The same with the mean loss itself. If the loss of the rule is a.e. measurable, then its mean,
finite or not, is at least 1 + c min(δ²,1) times the oracle risk. If the loss is integrable, then
this holds for the usual integrals. -/
theorem no_uniform_ball_mean {f₀ : ℝ → ℝ} (h₀ : H1Density f₀) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n ≥ N, ∀ B : (Fin n → ℝ) → Bins, (∀ X, FreePartition (B X)) →
      ∃ f : ℝ → ℝ, H1Density f ∧
        (∫ x in (0:ℝ)..1, (f x - f₀ x)^2) + (∫ x in (0:ℝ)..1, (deriv f x - deriv f₀ x)^2) ≤ δ^2 ∧
        Integrable (oracleLoss f) (sampleLaw f n) ∧ 0 < ∫ X, oracleLoss f X ∂sampleLaw f n ∧
        (AEMeasurable (fun X => histLoss f X (B X)) (sampleLaw f n) →
          ENNReal.ofReal ((1 + c*min (δ^2) 1) * ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
            ∫⁻ X, ENNReal.ofReal (histLoss f X (B X)) ∂sampleLaw f n) ∧
        (Integrable (fun X => histLoss f X (B X)) (sampleLaw f n) →
          (1 + c*min (δ^2) 1) * ∫ X, oracleLoss f X ∂sampleLaw f n ≤
            ∫ X, histLoss f X (B X) ∂sampleLaw f n) := by
  obtain ⟨c, hc, h⟩ := no_uniform_ball h₀
  refine ⟨c, hc, fun δ hδ => ?_⟩
  obtain ⟨N, h⟩ := h δ hδ
  refine ⟨N, fun n hn B hB => ?_⟩
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h n hn B hB
  have key (hm : AEMeasurable (fun X => histLoss f X (B X)) (sampleLaw f n)) :
      ENNReal.ofReal ((1 + c*min (δ^2) 1) * ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
        ∫⁻ X, ENNReal.ofReal (histLoss f X (B X)) ∂sampleLaw f n := by
    rw [lintegral_congr_ae hm.ennreal_ofReal.ae_eq_mk]
    exact h5 _ hm.ennreal_ofReal.measurable_mk hm.ennreal_ofReal.ae_eq_mk.le
  refine ⟨f, h1, h2, h3, h4, key, fun hi => ?_⟩
  have h8 := key hi.aemeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun X => histLoss_nonneg f X _)] at h8
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun X => histLoss_nonneg f X _)).mp h8

end OracleCount.NoUniform
