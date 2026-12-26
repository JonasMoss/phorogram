module

public import TameBins.SureSum
public import TameBins.SureTop
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The envelope of a block, and sums of envelopes

`env` puts together what is known of the envelope of an interval: it depends on the data in the
interval, its moments are bounded by powers of `esize`, and it bounds the numbers of bins of all best
parts. `sum_dev` is Lemma 8 for `n` observations, with any scale `T`: the sum of local numbers
is close to a number, off an event with probability at most `n ^ (-3)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw poissonSample iidLaw)
open OracleCount.CLT (countField)
open Zone (Envelops)
open Envelope (ends ends_countable NearBest)

variable {f : ℝ → ℝ}

theorem real_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S T : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ S → x ∈ T) : μ.real S ≤ μ.real T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- The size of the number of bins in an interval. -/
def esize (n : ℕ) (φ S a b : ℝ) : ℝ := √((1 + Zone.units n φ S a b) * (n * φ * (b - a)))

/-- What an envelope does for the best parts. -/
structure IsEnv (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (Z : Batch → ℝ) : Prop where
  meas : Measurable[countField (Ico a b)] Z
  nonneg : ∀ w, 0 ≤ Z w
  sample : ∀ X : Fin n → ℝ, Function.Injective X → (∀ i, X i ≠ a) → (∀ i, X i ≠ b) →
    Envelops f X a b (Z (draw n X))
  dom : ∀ F, Continuous F → (∀ x ∈ Icc a b, f x = F x) → ∀ w, Dominates Z F n a b w

/-- The moments of an envelope of size `s`. -/
def Mom (f : ℝ → ℝ) (n : ℕ) (Z : Batch → ℝ) (M : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ k, 2 ≤ k → Integrable (fun w => Z w ^ k) (poissonSample (law f) n) ∧
    ∫ w, Z w ^ k ∂poissonSample (law f) n ≤ M k * s ^ k

theorem env : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (f : ℝ → ℝ) (φ S a b : ℝ) (n : ℕ), 0 < n →
    Density f → a < b → 0 < φ → 0 < S → S * (b - a) ≤ 8 * φ →
    (∀ x ∈ Icc a b, φ / 4 ≤ f x ∧ f x ≤ φ) →
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|) →
    1 ≤ (1 + Zone.units n φ S a b) * (n * φ * (b - a)) →
      ∃ Z : Batch → ℝ, IsEnv f n a b Z ∧ Mom f n Z M (esize n φ S a b) := by
  obtain ⟨M, hM, h⟩ := Envelope.zonePoisson
  refine ⟨fun k => 2 * M k, fun k => by have := hM k; positivity,
    fun f φ S a b n hn hf hab hφ hS hL hb hs h1 => ?_⟩
  obtain ⟨Z, m1, m2, m3⟩ := h f φ S a b n _ (ends_countable a b) hn hf hab hφ hS hL hb hs
  have ha : a ∈ ends a b := .inr (by simp)
  have hb' : b ∈ ends a b := .inr (by simp)
  have hc : ContinuousOn f (Icc a b) := (LipschitzOnWith.of_dist_le_mul (K := ⟨S, hS.le⟩)
    fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq]; exact hs x hx y hy).continuousOn
  refine ⟨Z, ⟨m1, m2.nonneg, fun X hX ha hb' => ?_, fun F hF hFf w => ⟨m2.nonneg w, fun c hc' => ?_⟩⟩,
    fun k hk => ⟨m2.int k, (m2.le k).trans ?_⟩⟩
  · obtain ⟨F, hF, hfF⟩ := Envelope.exists_ext hab hc
    exact Envelope.envelops_of hf hn hX ha hb' hF hfF hφ (m2.nonneg _)
      fun a' ha' c' hc' j1 j2 j3 P hP => m3 _ a' ha' c' hc' j1 j2 j3 P (hP.eqOn hfF j1 j3)
  · obtain ⟨P, hP, rfl⟩ := hc' φ hφ
    rw [sizes_card]
    exact m3 w a ha b hb' le_rfl hab le_rfl P (hP.eqOn hFf le_rfl le_rfl)
  · simp only [esize]
    set B := (1 + Zone.units n φ S a b) * (n * φ * (b - a))
    have h2 : 1 ≤ √B := Real.one_le_sqrt.2 h1
    have h3 : B ≤ √B ^ k := by
      calc B = √B ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ √B ^ k := pow_le_pow_right₀ h2 hk
    have := hM k
    calc _ ≤ M k * (√B ^ k + √B ^ k) := by gcongr
      _ = _ := by ring

/-- The scale of the number of bins. -/
def scal (n : ℕ) : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)

theorem scal_pos {n : ℕ} (hn : 0 < n) : 0 < scal n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-- Powers against the exponential of a power. -/
theorem exp_small {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (C : ℝ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ r * Real.exp (-(c * (n : ℝ) ^ α)) ≤ ε := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop hc (-(r / α))).tendsto_div_nhds_zero
  have h2 := h1.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have h3 := h2.const_mul C
  rw [mul_zero] at h3
  filter_upwards [h3.eventually_lt_const hε, eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  simp only [Function.comp] at hn
  rw [← Real.rpow_mul h0'.le, show α * -(r / α) = -r by field_simp, Real.rpow_neg h0'.le,
    div_inv_eq_mul] at hn
  calc _ = C * (Real.exp (-c * (n : ℝ) ^ α) * (n : ℝ) ^ r) := by rw [neg_mul]; ring
    _ ≤ ε := hn.le

theorem sq_sum_le {ι : Type*} {I : Finset ι} {s : ι → ℝ} {q A T : ℝ} (hs : ∀ i ∈ I, 0 < s i)
    (h : ∀ i ∈ I, s i ≤ q * T) (hq : 0 ≤ q * T) (h' : ∑ i ∈ I, s i ≤ A * T) :
    ∑ i ∈ I, s i ^ 2 ≤ A * q * T ^ 2 := by
  calc _ ≤ ∑ i ∈ I, (q * T) * s i := Finset.sum_le_sum fun i hi => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (h i hi) (hs i hi).le
    _ ≤ (q * T) * (A * T) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

/-- **Sums of local numbers for `n` observations**, with a bound for the sum of the squares. -/
theorem sum_dev_sq (hf : Density f) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {ρ A θ : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ (T : ℝ), 0 < T → ∀ (ι : Type) (I : Finset ι) (V : ι → Set ℝ)
      (W : ι → Batch → ℝ) (s : ι → ℝ), (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j)) →
      (∀ i ∈ I, Measurable[countField (V i)] (W i)) → (∀ i ∈ I, ∀ w, 0 ≤ W i w) →
      (∀ i ∈ I, 0 < s i) → (∀ i ∈ I, Mom f n (W i) a (s i)) → I.card ≤ n →
      ∑ i ∈ I, s i ^ 2 ≤ A * (n : ℝ) ^ (-ρ) * T ^ 2 →
      ∃ c, c ≤ (1 + a 2) * ∑ i ∈ I, s i ∧
        (samples f n).real {X | θ * T ≤ |∑ i ∈ I, W i (draw n X) - c|} ≤ (n : ℝ) ^ (-3 : ℝ) := by
  have := hf.prob
  obtain ⟨C, hC, htr⟩ := Rigid.outer_transfer (law f)
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (20 / ρ))
  have hk2 : 2 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have hk5 : 5 ≤ ρ / 4 * k := by
    have := (le_max_right _ _).trans hk
    rw [div_le_iff₀ hρ] at this; linarith
  have e1 : ∀ᶠ n : ℕ in atTop, 2 * C * a k ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have e2 := exp_small (show 0 < θ ^ 2 / (2 * A) by positivity) (show 0 < ρ / 2 by positivity)
    (2 * C) (1 / 2 + 3) (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [e1, e2, eventually_ge_atTop 1] with n e1 e2 hn T hT ι I V W s hd hm h0 hs hM hcard hsum
  have hn0 : 0 < n := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < (n : ℝ) ^ (ρ / 4) := Real.rpow_pos_of_pos hn' _
  refine ⟨centre (law f) n I W s ((n : ℝ) ^ (ρ / 4)), centre_le _ _ _ h0 hs hl
    (fun i hi => (hM i hi 2 le_rfl).1) fun i hi => (hM i hi 2 le_rfl).2, ?_⟩
  have hV : ((n : ℝ) ^ (ρ / 4)) ^ 2 * ∑ i ∈ I, s i ^ 2 ≤ A * (n : ℝ) ^ (-(ρ / 2)) * T ^ 2 := by
    have h2 : ((n : ℝ) ^ (ρ / 4)) ^ 2 * (n : ℝ) ^ (-ρ) = (n : ℝ) ^ (-(ρ / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']; congr 1; push_cast; ring
    calc _ ≤ ((n : ℝ) ^ (ρ / 4)) ^ 2 * (A * (n : ℝ) ^ (-ρ) * T ^ 2) := by gcongr
      _ = (((n : ℝ) ^ (ρ / 4)) ^ 2 * (n : ℝ) ^ (-ρ)) * A * T ^ 2 := by ring
      _ = _ := by rw [h2]; ring
  have h1 := poisson_dev (law f) n I hd hm h0 hs hl (fun i hi => (hM i hi k hk2).1)
    (fun i hi => (hM i hi k hk2).2) (show 0 ≤ θ * T by positivity) hV
  have h2 := htr n hn0 {w | θ * T ≤ |∑ i ∈ I, W i w -
    centre (law f) n I W s ((n : ℝ) ^ (ρ / 4))|}
  refine (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans ?_
  -- the two terms
  have t1 : (I.card : ℝ) * (a k * ((n : ℝ) ^ (ρ / 4))⁻¹ ^ k) ≤ a k * (n : ℝ) ^ (-4 : ℝ) := by
    have h3 : ((n : ℝ) ^ (ρ / 4))⁻¹ ^ k ≤ (n : ℝ) ^ (-5 : ℝ) := by
      rw [← Real.rpow_neg hn'.le, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h4 : (I.card : ℝ) ≤ n := by exact_mod_cast hcard
    have h5 : (n : ℝ) * (n : ℝ) ^ (-5 : ℝ) = (n : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_one_add' hn'.le (by norm_num)]; norm_num
    have := ha k
    calc _ ≤ (n : ℝ) * (a k * (n : ℝ) ^ (-5 : ℝ)) := by gcongr
      _ = a k * ((n : ℝ) * (n : ℝ) ^ (-5 : ℝ)) := by ring
      _ = _ := by rw [h5]
  have t2 : -(θ * T) ^ 2 / (2 * (A * (n : ℝ) ^ (-(ρ / 2)) * T ^ 2)) =
      -(θ ^ 2 / (2 * A) * (n : ℝ) ^ (ρ / 2)) := by
    rw [Real.rpow_neg hn'.le]
    have : 0 < (n : ℝ) ^ (ρ / 2) := Real.rpow_pos_of_pos hn' _
    field_simp
  rw [t2, Real.sqrt_eq_rpow]
  have h3 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hn', ← Real.rpow_add hn']; norm_num
  have h4 : (n : ℝ) ^ (1 / 2 + 3 : ℝ) * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  have p1 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn' _
  have p2 : 0 < (n : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have p3 : 0 < (n : ℝ) ^ (-3 : ℝ) := Real.rpow_pos_of_pos hn' _
  set E := Real.exp (-(θ ^ 2 / (2 * A) * (n : ℝ) ^ (ρ / 2)))
  have q1 : C * (n : ℝ) ^ (1 / 2 : ℝ) * ((I.card : ℝ) * (a k * ((n : ℝ) ^ (ρ / 4))⁻¹ ^ k)) ≤
      1 / 2 * (n : ℝ) ^ (-3 : ℝ) := by
    calc _ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * (a k * (n : ℝ) ^ (-4 : ℝ)) := by gcongr
      _ = 1 / 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℝ) * (2 * C * a k)) := by ring
      _ ≤ 1 / 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by rw [h3]
  have q2 : C * (n : ℝ) ^ (1 / 2 : ℝ) * (2 * E) ≤ 1 / 2 * (n : ℝ) ^ (-3 : ℝ) := by
    calc _ = 2 * C * (n : ℝ) ^ (1 / 2 + 3 : ℝ) * E * (n : ℝ) ^ (-3 : ℝ) := by rw [← h4]; ring
      _ ≤ _ := by gcongr
  rw [mul_add]
  linarith

/-- The same with a bound for each size and for their sum. -/
theorem sum_dev (hf : Density f) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {ρ A θ : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ (T : ℝ), 0 < T → ∀ (ι : Type) (I : Finset ι) (V : ι → Set ℝ)
      (W : ι → Batch → ℝ) (s : ι → ℝ), (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j)) →
      (∀ i ∈ I, Measurable[countField (V i)] (W i)) → (∀ i ∈ I, ∀ w, 0 ≤ W i w) →
      (∀ i ∈ I, 0 < s i) → (∀ i ∈ I, Mom f n (W i) a (s i)) → I.card ≤ n →
      (∀ i ∈ I, s i ≤ (n : ℝ) ^ (-ρ) * T) → ∑ i ∈ I, s i ≤ A * T →
      ∃ c, c ≤ (1 + a 2) * ∑ i ∈ I, s i ∧
        (samples f n).real {X | θ * T ≤ |∑ i ∈ I, W i (draw n X) - c|} ≤ (n : ℝ) ^ (-3 : ℝ) := by
  filter_upwards [sum_dev_sq hf ha hρ hA hθ] with n h T hT ι I V W s hd hm h0 hs hM hcard hsm hsum
  refine h T hT ι I V W s hd hm h0 hs hM hcard (sq_sum_le hs hsm (by positivity) hsum)

end TameBins.Sure
