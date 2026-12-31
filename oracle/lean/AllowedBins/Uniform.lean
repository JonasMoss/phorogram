module
public import AllowedBins.Select
public import AllowedBins.Likelihood
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! One random bound for all nearly best fits, with mean of order n^(1/3). -/
open Set MeasureTheory Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- The two ways to score a histogram. -/
inductive Score | squares | likelihood

/-- Least squares: n ∫ H². Likelihood: 2 ∑ log H(X_i). Here H is the histogram on the bins B. -/
def Score.value : Score → {n : ℕ} → (Fin n → ℝ) → Bins → ℝ
  | .squares, n, X, B => n*∫ x in (0:ℝ)..1, histogram X B x^2
  | .likelihood, _, X, B => 2*∑ i, log (histogram X B (X i))

theorem value_squares (hB : FreePartition B) (X : Fin n → ℝ) :
    Score.value .squares X B = n*energy X B := by
  have h1 := (hB.integrate X (fun c _ => c^2) fun _ => continuous_const).2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [Score.value, h1, energy]

theorem value_likelihood (hB : FreePartition B) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    Score.value .likelihood X B = n*logScore X B := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := sum_bins hB X (fun x => log (histogram X B x))
  have h2 : ∑ i, (if 0 ≤ X i ∧ X i < 1 then log (histogram X B (X i)) else 0) =
      ∑ i, log (histogram X B (X i)) :=
    Finset.sum_congr rfl fun i _ => ite_eq_left ⟨(hX i).1, (hX i).2⟩
  rw [Score.value, ← h2, ← h1, logScore, mul_left_comm, Finset.mul_sum (a := (n:ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sampleMass, ← mul_assoc, mul_div_cancel₀ _ hn', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [hB.histogram_eq X he ⟨h.1, h.2⟩, one_mul]
  · rw [zero_mul]

theorem sample_unit (hf : H1Density f) (n : ℕ) :
    ∀ᵐ X ∂GeneralPilot.sampleLaw f n, ∀ i, X i ∈ Ico (0:ℝ) 1 := by
  have := hf.prob
  have h1 : ∀ᵐ x ∂densLaw f, x ∈ Ico (0:ℝ) 1 := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume 1)]
      with x hx hx'
    exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hx'⟩
  refine eventually_countable_forall.2 fun i => ?_
  exact (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h1

theorem tame_id (hf : H1Density f) : Tame (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) 1 := by
  have he : EqOn f (ext f) (uIcc 0 1) := fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; exact (ext_eq hx).symm
  refine ⟨hf.ac.congr he, fun x hx => ?_⟩
  have h1 : ext f =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ext_eq (Ioo_subset_Icc_self hy)
  rw [h1.deriv_eq, indicator_of_mem (Ioo_subset_Ioc_self hx), one_mul]

theorem tame_log (hf : H1Density f) {m : ℝ} (hm : 0 < m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) :
    Tame (fun x => log (ext f x)) ((Ioc (0:ℝ) 1).indicator (deriv f)) (1/m) := by
  have ht := tame_id hf
  have hlow (x) (hx : x ∈ Icc (0:ℝ) 1) : m ≤ ext f x := by rw [ext_eq hx]; exact hfm x hx
  constructor
  · have hL : LipschitzOnWith (Real.toNNReal (1/m)) log (Ici m) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x hx => ?_) (fun x hx => ?_) (convex_Ici m)
      · exact differentiableAt_log (hm.trans_le hx).ne'
      · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), deriv_log,
          Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hm.trans_le hx)), one_div]
        exact inv_anti₀ hm hx
    refine hL.comp_absolutelyContinuousOnInterval (fun x hx => ?_) ht.ac
    rw [uIcc_of_le zero_le_one] at hx
    exact hlow x hx
  · intro x hx
    have h1 := hlow x (Ioo_subset_Icc_self hx)
    have h2 := ht.slope x hx
    rw [one_mul] at h2
    have h0 := hm.trans_le h1
    by_cases hd : DifferentiableAt ℝ (ext f) x
    · have h3 : deriv (fun x => log (ext f x)) x = deriv (ext f) x/ext f x :=
        (hd.hasDerivAt.log h0.ne').deriv
      rw [h3, abs_div, abs_of_pos h0, one_div_mul_eq_div]
      exact div_le_div₀ (abs_nonneg _) h2 hm h1
    · have h3 : ¬ DifferentiableAt ℝ (fun x => log (ext f x)) x := by
        intro h4
        refine hd (h4.exp.congr_of_eventuallyEq ?_)
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact (exp_log (hm.trans_le (hlow y (Ioo_subset_Icc_self hy)))).symm
      rw [deriv_zero_of_not_differentiableAt h3, abs_zero]
      positivity

/-- The two scores are fair. -/
theorem fair_squares (hf : H1Density f) (hn : 0 < n) (X : Fin n → ℝ) (H : ℝ) :
    Fair (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) X 3 1 H (energy X) where
  near := ⟨_, fun _ _ _ hC hR hh => energy_near hf.dens (tame_id hf) hn hC hR hh⟩
  gain _ _ _ _ _ _ _ := (one_mul _).ge

theorem fair_likelihood (hf : H1Density f) {m : ℝ} (hm : 0 < m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hn : 0 < n) (X : Fin n → ℝ) (H : ℝ) :
    Fair (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) X (4/m) (2*H) H (logScore X) where
  near := ⟨_, fun _ _ _ hC hR hh => logScore_near hf.dens hm
    (fun x hx => by rw [ext_eq hx]; exact hfm x hx) (tame_log hf hm hfm) hn hC hR hh⟩
  gain _ _ hr hB hC h1 h2 := refine_gain hr hB hC h1 h2

theorem histLoss_ise (hf : H1Density f) (hB : FreePartition B) (X : Fin n → ℝ) :
    histLoss f X B = ise (ext f) X B := by
  rw [histLoss_ext f X B, hB.histLoss_cont X hf.dens.cont]
  rfl

end OracleCount.AllowedBins
