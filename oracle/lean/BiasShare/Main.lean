import BiasShare.Lower
import SharpRisk.Main
import GeneralPilot.Rule
import FixedPlaces.Placed
import Mathlib.Tactic

/-! # One third of the loss of a sample is bias, two thirds are noise

Weigh the bias of a histogram by r³. The least weighted loss is at least r times the least loss L,
in the mean and in the limit. So a histogram with nearly the least loss L has bias b with
r L ≤ L + (r³ - 1) b. Let r tend to 1 from both sides: b = L/3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BiasShare
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- The squared distance from f to its means on the bins. -/
def biasOf (f : ℝ → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, ∫ x in e.1..e.2, (f x - (∫ y in e.1..e.2, f y)/(e.2-e.1))^2

/-- The squared distance from the means of f on the bins to the histogram. -/
def noiseOf (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, (sampleMass X e.1 e.2 - ∫ y in e.1..e.2, f y)^2/(e.2-e.1)

theorem ext_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ y in a..b, ext f y = ∫ y in a..b, f y :=
  intervalIntegral.integral_congr fun y hy => by
    rw [uIcc_of_le hab] at hy
    exact ext_eq ⟨ha.trans hy.1, hy.2.trans hb⟩

theorem lossW_eq (h : H1Density f) {B : Bins} (hB : FreePartition B) (q t : ℝ) :
    lossW q t (ext f) X B = q^2 * biasOf f B + t^2 * noiseOf f X B := by
  rw [lossW, biasOf, noiseOf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h0, h1, h2⟩ := hB.proper e he
  have hm : prim (ext f) e.2 - prim (ext f) e.1 = ∫ y in e.1..e.2, f y := by
    rw [prim_sub h.dens.cont, ext_mass h0 h1.le h2]
  unfold cell SharpRisk.bias massErr
  rw [hm]
  congr 2
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le h1.le] at hy
  simp only [ext_eq (f := f) ⟨h0.trans hy.1, hy.2.trans h2⟩]

/-- The loss is bias plus noise. -/
theorem loss_split (h : H1Density f) {B : Bins} (hB : FreePartition B) :
    histLoss f X B = biasOf f B + noiseOf f X B := by
  have h1 := lossW_eq (X := X) h hB 1 1
  rw [one_pow, one_mul, one_mul] at h1
  rw [← h1, ← GeneralPilot.histLoss_ext, hB.histLoss_cont _ h.dens.cont, lossOf, lossW]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [binLossOf_bias h.dens.cont X (hB.proper e he).2.1, cell]; ring

theorem biasOf_nonneg {B : Bins} (hB : FreePartition B) : 0 ≤ biasOf f B :=
  Finset.sum_nonneg fun e he =>
    intervalIntegral.integral_nonneg_of_forall (hB.proper e he).2.1.le fun _ => sq_nonneg _

theorem noiseOf_nonneg {B : Bins} (hB : FreePartition B) : 0 ≤ noiseOf f X B :=
  Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _) (sub_pos.2 (hB.proper e he).2.1).le

/-- Every ratio u of the weights can be realised. -/
theorem exists_weights (h : H1Density f) {u : ℝ} (hu : 0 < u) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ Allowed (ext f) (u*t) t := by
  rcases le_total 1 u with h1 | h1
  · refine ⟨1/u, by positivity, (div_le_one hu).2 h1, ?_⟩
    have e : u*(1/u) = 1 := by field_simp
    have h2 : 1/u ≤ 1 := (div_le_one hu).2 h1
    rw [e]
    refine ⟨zero_le_one, le_rfl, by positivity, fun x _ => ?_⟩
    have := mul_nonneg (sub_nonneg.2 h2) (h.dens.nonneg x)
    linarith
  · obtain ⟨M, hM0, hM⟩ := FixedPlaces.ext_bound h
    set K := max M 1
    have hK : 1 ≤ K := le_max_right _ _
    have hd : 1 ≤ K*(1-u)+u := by nlinarith
    have hd0 : 0 < K*(1-u)+u := by linarith
    have ht : 1/(K*(1-u)+u) ≤ 1 := (div_le_one hd0).2 hd
    have ht0 : 0 < 1/(K*(1-u)+u) := by positivity
    refine ⟨1/(K*(1-u)+u), ht0, ht, by positivity, (mul_le_of_le_one_right hu.le ht).trans h1, ht0.le, fun x _ => ?_⟩
    set t := 1/(K*(1-u)+u) with hte
    have e : t*(K*(1-u)+u) = 1 := by rw [hte]; field_simp
    have h2 := mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 1))
      (mul_nonneg ht0.le (sub_nonneg.2 h1))
    have h3 : t*(1-u)*K + u*t = 1 := by linear_combination e
    linarith

/-- **The weighted problem.** Bias with weight r³ plus noise: some function of the sample is at
most this sum for every histogram, and its scaled mean is nearly r times the least risk. -/
theorem tilted_lower (h : H1Density f) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → ℝ) → ℝ, Integrable W (sampleLaw f n) ∧
      (∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B → W X ≤ r^3 * biasOf f B + noiseOf f X B) ∧
      r * (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) - ε ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, W X ∂sampleLaw f n := by
  obtain ⟨t, t0, t1, ha⟩ := exists_weights h (Real.sqrt_pos.2 (pow_pos hr 3))
  have hs : √(r^3)^2 = r^3 := Real.sq_sqrt (by positivity)
  have e : ((√(r^3)*t)*t^2)^(2/3:ℝ) = t^2*r := by
    rw [show (√(r^3)*t)*t^2 = √(r^3)*t^3 by ring, Real.mul_rpow (by positivity) (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast r 3, ← Real.rpow_natCast t 3, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le, ← Real.rpow_mul t0.le]
    norm_num
    ring
  have h2 : 0 < t^2 := by positivity
  filter_upwards [weighted_lower h.dens ha t1 (mul_pos h2 hε)] with n ⟨W, w1, w2, w3⟩
  rw [h.law_ext] at w1 w2 w3
  refine ⟨fun X => (t^2)⁻¹ * W X, w1.const_mul _, ?_, ?_⟩
  · filter_upwards [w2] with X hX B hB
    rw [inv_mul_le_iff₀ h2]
    refine (hX B hB).trans_eq ?_
    rw [lossW_eq h hB, mul_pow, hs]; ring
  · have e2 : (n:ℝ)^(2/3:ℝ) * ((t^2)⁻¹ * ∫ X, W X ∂sampleLaw f n) =
        ((n:ℝ)^(2/3:ℝ) * ∫ X, W X ∂sampleLaw f n)/t^2 := by ring
    rw [integral_const_mul, e2, le_div_iff₀ h2]
    refine le_trans (le_of_eq ?_) w3
    rw [e, ext_integral]; ring

theorem measurable_biasOf {B : (Fin n → ℝ) → Bins} (hB : CountableRule B) :
    Measurable fun X => biasOf f (B X) :=
  hB.measurable_comp (φ := fun _ b => biasOf f b) fun _ => measurable_const

/-- **One third is bias.** Let f be a density in H¹[0,1], and choose for each n a partition B n X
from the sample X, with countably many values and measurable level sets. If the risk of these
histograms is asymptotically the least possible, then the mean bias tends to one third of the
limit and the mean noise to two thirds, both multiplied by n^{2/3}. -/
theorem loss_shares (h : H1Density f) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ n, CountableRule (B n)) (hp : ∀ n, ∀ᵐ X ∂sampleLaw f n, FreePartition (B n X))
    (hi : ∀ n, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n))
    (hl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, biasOf f (B n X) ∂sampleLaw f n) atTop
      (𝓝 ((sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))/3)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, noiseOf f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (2*(sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))/3)) := by
  set Λ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  let L (n : ℕ) : ℝ := (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n
  let b (n : ℕ) : ℝ := (n:ℝ)^(2/3:ℝ) * ∫ X, biasOf f (B n X) ∂sampleLaw f n
  have hbi (n) : Integrable (fun X => biasOf f (B n X)) (sampleLaw f n) := by
    refine (hi n).mono' (measurable_biasOf (hB n)).aestronglyMeasurable ?_
    filter_upwards [hp n] with X hX
    rw [Real.norm_of_nonneg (biasOf_nonneg hX), loss_split h hX]
    linarith [noiseOf_nonneg (f := f) (X := X) hX]
  have key {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : ∀ᶠ n in atTop, r*Λ - ε ≤ L n + (r^3-1) * b n := by
    filter_upwards [tilted_lower h hr hε] with n ⟨W, w1, w2, w3⟩
    refine w3.trans ?_
    have h1 : ∫ X, W X ∂sampleLaw f n ≤
        ∫ X, (histLoss f X (B n X) + (r^3-1) * biasOf f (B n X)) ∂sampleLaw f n := by
      refine integral_mono_ae w1 ((hi n).add ((hbi n).const_mul _)) ?_
      filter_upwards [w2, hp n] with X hX hY
      refine (hX _ hY).trans_eq ?_
      rw [loss_split h hY]; ring
    rw [integral_add (hi n) ((hbi n).const_mul _), integral_const_mul] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    simp only [L, b]; ring
  have hcont : Tendsto (fun r : ℝ => Λ / (r^2+r+1)) (𝓝 1) (𝓝 (Λ/3)) := by
    have h1 : Tendsto (fun r : ℝ => r^2+r+1) (𝓝 1) (𝓝 (1^2+1+1)) :=
      (((continuous_pow 2).add continuous_id).add continuous_const).tendsto 1
    have e : (1:ℝ)^2+1+1 = 3 := by norm_num
    rw [e] at h1
    exact tendsto_const_nhds.div h1 (by norm_num)
  have hb : Tendsto b atTop (𝓝 (Λ/3)) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨r, h1, h2⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually_const_lt hy).and
        (self_mem_nhdsWithin : Ioi (1:ℝ) ∈ 𝓝[>] 1)).exists
      have h2 : 1 < r := h2
      have h3 : 0 < r^3 - 1 := by nlinarith [mul_pos (sub_pos.mpr h2) (by positivity : 0 < r^2+r+1)]
      have hz : (r^3-1) * (Λ/(r^2+r+1)) = (r-1)*Λ := by field_simp; ring
      have hε := mul_pos h3 (sub_pos.2 h1)
      filter_upwards [key (r := r) (by linarith) (div_pos hε three_pos),
        hl.eventually_lt_const (lt_add_of_pos_right Λ (div_pos hε three_pos))] with n k1 k2
      change L n < _ at k2
      by_contra! k3
      have := mul_le_mul_of_nonneg_left k3 h3.le
      nlinarith
    · obtain ⟨r, h1, h2⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually_lt_const hy).and
        (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
      have hr := h2.1
      have h3 : 0 < 1 - r^3 := by
        nlinarith [mul_pos (sub_pos.mpr h2.2) (by positivity : 0 < r^2+r+1)]
      have hz : (1-r^3) * (Λ/(r^2+r+1)) = (1-r)*Λ := by field_simp; ring
      have hε := mul_pos h3 (sub_pos.2 h1)
      filter_upwards [key hr (div_pos hε three_pos),
        hl.eventually_lt_const (lt_add_of_pos_right Λ (div_pos hε three_pos))] with n k1 k2
      change L n < _ at k2
      by_contra! k3
      have := mul_le_mul_of_nonneg_left k3 h3.le
      nlinarith
  refine ⟨hb, ?_⟩
  have h1 := hl.sub hb
  rw [show Λ - Λ/3 = 2*Λ/3 by ring] at h1
  refine h1.congr fun n => ?_
  simp only [b]
  rw [← mul_sub, ← integral_sub (hi n) (hbi n)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hp n] with X hX
  rw [loss_split h hX]; ring

theorem near_le {B : Bins} {τ : ℝ} (hX : PilotNear f X B τ) :
    histLoss f X B ≤ oracleLoss f X + τ := by
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨B, hX.1⟩⟩
  have h : histLoss f X B - τ ≤ oracleLoss f X :=
    le_ciInf fun C => by have := hX.2 C.1 C.2; linarith
  linarith

theorem ext_memLp (h : H1Density f) : MemLp (ext f) 2 unitVol := by
  refine (h1_memLp h).ae_eq ?_
  unfold unitVol
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (ext_eq (Ioc_subset_Icc_self hx)).symm

/-- **Nearly best histograms.** A loss within τ n of the least loss is enough, if n^{2/3} τ n
tends to 0. -/
theorem near_shares (h : H1Density f) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} {τ : ℕ → ℝ}
    (hB : ∀ n, CountableRule (B n)) (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hp : ∀ n, ∀ᵐ X ∂sampleLaw f n, PilotNear f X (B n X) (τ n)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, biasOf f (B n X) ∂sampleLaw f n) atTop
      (𝓝 ((sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))/3)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, noiseOf f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (2*(sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))/3)) := by
  obtain ⟨C, _, hC⟩ := oracle_risk h
  have := h.dens.prob
  rw [h.law_ext] at this
  have hi (n) : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Integrable.of_finite
    · have hc : ContinuousOn f (Icc 0 1) := by
        have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
      refine (((hC n hn).1).add (integrable_const (τ n))).mono' ((hB n).measurable_comp
        (measurable_histLoss_fixed hc)).aestronglyMeasurable ?_
      filter_upwards [hp n] with X hX
      rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
      exact near_le hX
  refine loss_shares h hB (fun n => (hp n).mono fun X hX => hX.1) hi ?_
  have h1 := (oracle_tendsto h).add hτ
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (oracle_tendsto h) h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine mul_le_mul_of_nonneg_left (integral_mono_ae (hC n hn).1 (hi n) ?_) (by positivity)
    filter_upwards [hp n] with X hX using oracleLoss_le f X hX.1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := integral_mono_ae (hi n) (((hC n hn).1).add (integrable_const (τ n)))
      ((hp n).mono fun X hX => near_le hX)
    rw [integral_add' (hC n hn).1 (integrable_const (τ n))] at h2
    simpa using h2

/-- Such histograms exist for every density in H¹[0,1]. -/
theorem exists_near (h : H1Density f) : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ n, CountableRule (B n)) ∧ (∀ n X, PilotNear f X (B n X) (1/((n:ℝ)+1))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
  choose B hB using fun n : ℕ => exists_rule (n := n) (g := fun _ => ext f)
    ⟨h.dens.cont.measurable.comp measurable_snd, fun _ => ext_memLp h⟩ (fun _ => h.dens.cont)
    (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  refine ⟨B, fun n => (hB n).2.1, fun n X => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hB n).1 X
    exact ⟨h1, fun C hC => by
      have := h2 C hC
      rwa [GeneralPilot.histLoss_ext, GeneralPilot.histLoss_ext] at this⟩
  · refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (cbrt_tendsto.inv_tendsto_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have e : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by rw [← Real.rpow_add hn']; norm_num
    have hs : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
    simp only [Pi.inv_apply]
    rw [mul_one_div, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hs, e]
    linarith

end OracleCount.BiasShare
