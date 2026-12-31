module

public import JumpRisk.AverageMain
public import JumpRisk.Weights.Pilot

/-! # The pilot with likelihood weights attains the oracle risk

`lik_pilot`: the risk of `likPilot` is o(n^{-2/3}) for every density of bounded variation on [0,1]
if θ > 0, and for those that are bounded away from zero if θ = 0. `lik_rule`: the histogram of the
same sample nearest to it attains the oracle risk. The written proof is in
`oracle/notes/practical-first-estimate.md`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot FrequencyRule Weights

namespace Weights
variable {f F : ℝ → ℝ} {S n : ℕ} {α θ c M m : ℝ} {J : ℕ → ℕ} {σ : Fin S → ℝ}

theorem sq_near {q y K : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ K) (h2 : 0 ≤ y) (h3 : y ≤ M) :
    (q - y) ^ 2 ≤ (K + M) ^ 2 := sq_le_sq' (by linarith) (by linarith)

theorem likPilot_sq (s : Setup F θ c M) (X : Fin n → ℝ) (x : ℝ) :
    (likPilot α θ J σ n X x - F x) ^ 2 ≤ (2 * bins n + M) ^ 2 := by
  have h1 := likPilot_mem (α := α) (θ := θ) (J := J) (σ := σ) X x
  exact sq_near h1.1 h1.2 (s.nonneg x) (s.le x)

theorem likPilot_int (s : Setup F θ c M) (X : Fin n → ℝ) :
    Integrable (fun x => (likPilot α θ J σ n X x - F x) ^ 2) unitVol := by
  have mq : Measurable (likPilot α θ J σ n X) :=
    (likPilot_meas s.θ1 α J σ n).of_uncurry_left
  refine unit_int (B := (2 * bins n + M) ^ 2) ((mq.sub s.meas).pow_const 2) fun x _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact likPilot_sq s X x

/-- The loss for any sample. -/
theorem loss_bad (s : Setup F θ c M) (X : Fin n → ℝ) :
    sqDist (likPilot α θ J σ n X) F ≤ (2 * bins n + M) ^ 2 := by
  rw [sqDist, interval_eq]
  exact (unit_mono (likPilot_int s X) (integrable_const ((2 * bins n + M) ^ 2))
    fun x _ => likPilot_sq s X x).trans_eq (by simp)

/-- The loss for a sample with a good cap. -/
theorem loss_good (s : Setup F θ c M) (hm : ∀ᵐ x ∂unitVol, F x ≤ m) {X : Fin n → ℝ} {B : ℝ}
    (hz : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ shiftMean α θ (J n) σ X x ∧ shiftMean α θ (J n) σ X x ≤ B)
    (h1 : m ≤ 2 * top X) (h2 : 2 * top X ≤ 4 * M) :
    sqDist (likPilot α θ J σ n X) F ≤
      4 * (4 * M + 1) / (1-θ) ^ 2 * hell (shiftMean α θ (J n) σ X) (mixed θ F) := by
  have me : Measurable (shiftMean α θ (J n) σ X) :=
    (shiftMean_meas s.θ1 α (J n) σ).of_uncurry_left
  rw [sqDist, interval_eq, hell, interval_eq, ← integral_const_mul]
  refine integral_mono_ae (likPilot_int s X) (Integrable.const_mul (unit_int (B := B + (M+1))
    ((me.sqrt.sub s.mixed_meas.sqrt).pow_const 2) fun x hx => ?_) _) ?_
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact hell_pt_le (hz x hx).1 (hz x hx).2 (s.mixed_nonneg _) (s.mixed_le _)
  · filter_upwards [Weights.unit_ae, hm] with x hx hxm
    exact clip_pt s.θ0 s.θ1 (hz x hx).1 (s.nonneg x) (hxm.trans h1) h2

theorem shiftMean_mem (s : Setup F θ c M) (h0F : ∀ x, x ∉ Ioc (0:ℝ) 1 → F x = 0) (h0 : 0 < α)
    (hS : 0 < S) (hσ : ∀ i, σ i ∈ Icc (0:ℝ) 1) (k : ℕ) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ioc (0:ℝ) 1) : ∀ x ∈ Ioc (0:ℝ) 1,
    0 ≤ shiftMean α θ k σ X x ∧ shiftMean α θ k σ X x ≤ 2 ^ k := fun x hx => by
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hN : 0 ≤ (n:ℝ) / (1-θ) := div_nonneg (Nat.cast_nonneg n) (sub_pos.2 s.θ1).le
  have := prior_prob hN k zero_le_one
  have hz (i : Fin S) := (mix_hell (spin_setup s h0F (hσ i).1 (hσ i).2) (dens_fam hN k) h0
    fun j => turn_mem (hσ i).1 (hσ i).2 (hX j)).1 _ (turn_mem (hσ i).1 (hσ i).2 hx)
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hz i).1) hS'.le, ?_⟩
  rw [shiftMean, div_le_iff₀ hS']
  exact (Finset.sum_le_sum fun i _ => (hz i).2).trans_eq (by simp [mul_comm])

/-- The risk for a density that is zero outside of (0,1]. -/
theorem setup_pilot (s : Setup F θ c M) (h0F : ∀ x, x ∉ Ioc (0:ℝ) 1 → F x = 0)
    (hv : BoundedVariationOn F univ) (h0 : 0 < α) (h1 : α < 1) (hS : 0 < S)
    (hσ : ∀ i, σ i ∈ Icc (0:ℝ) 1) (hJ : ∀ n, n ≤ 2 ^ J n) :
    PilotRisk F (likPilot α θ J σ) := by
  obtain ⟨m, hm0, hmM, hm, u, v, huv, hu, hv1, hpk⟩ := exists_peak s (hv.mono (subset_univ _))
  have hM : 0 < M := hm0.trans_le hmM
  obtain ⟨r1, r2⟩ := shift_rate s h0F hv h0 h1 hS hσ hJ
  have := s.law_prob
  have ml (n : ℕ) : Measurable fun X => sqDist (likPilot α θ J σ n X) F := by
    simp only [sqDist, interval_eq]
    exact measurable_int (G := fun X x => (likPilot α θ J σ n X x - F x) ^ 2) unitVol
      (((likPilot_meas s.θ1 α J σ n).sub (s.meas.comp measurable_snd)).pow_const 2)
  have il (n : ℕ) : Integrable (fun X => sqDist (likPilot α θ J σ n X) F)
      (GeneralPilot.sampleLaw F n) :=
    .of_bound (ml n).aestronglyMeasurable ((2 * bins n + M) ^ 2) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]; exact loss_bad s X)
  refine ⟨likPilot_l2 s.θ1 α J σ, .of_forall il, ?_⟩
  set D := 4 * (4 * M + 1) / (1-θ) ^ 2
  have hl := (r2.const_mul D).add (bad_small hM hm0)
  rw [mul_zero, add_zero] at hl
  have hK : ∀ᶠ n : ℕ in atTop, 2 / (bins n : ℝ) < v - u := by
    have h2 : Tendsto (fun n : ℕ => (bins n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' _ ((eventually_gt_atTop 0).mono fun n hn => (bins_le hn).1)
        ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    exact (h2.const_div_atTop 2).eventually_lt_const (sub_pos.2 huv)
  refine squeeze_zero' (.of_forall fun n =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => sqDist_nonneg _ _)) ?_ hl
  filter_upwards [r1, hK, eventually_gt_atTop 0] with n i1 k1 hn
  set A : Set (Fin n → ℝ) := {X | ¬ (m ≤ 2 * top X ∧ 2 * top X ≤ 4 * M)}
  have hA : MeasurableSet A :=
    ((measurableSet_le measurable_const (top_meas.const_mul 2)).inter
      (measurableSet_le (top_meas.const_mul 2) measurable_const)).compl
  have hpt : ∀ᵐ X ∂GeneralPilot.sampleLaw F n, sqDist (likPilot α θ J σ n X) F ≤
      D * hell (shiftMean α θ (J n) σ X) (mixed θ F) +
        A.indicator (fun _ => (2 * bins n + M) ^ 2) X := by
    refine s.sample_ae.mono fun X hX => ?_
    by_cases hb : X ∈ A
    · rw [indicator_of_mem hb]
      exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hell_nonneg _ _)) (loss_bad s X)
    · rw [indicator_of_notMem hb, add_zero]
      have h3 := not_not.1 hb
      exact loss_good s hm (shiftMean_mem s h0F h0 hS hσ (J n) hX) h3.1 h3.2
  have h4 := integral_mono_ae (il n)
    ((i1.const_mul D).add ((integrable_const ((2 * bins n + M) ^ 2)).indicator hA)) hpt
  simp only [Pi.add_apply] at h4
  rw [integral_add (i1.const_mul D) ((integrable_const _).indicator hA), integral_const_mul,
    integral_indicator hA, setIntegral_const, smul_eq_mul] at h4
  have h5 := top_bad s hM hm0 hu hv1 k1 hn hpk
  have h6 := h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (n:ℝ) ^ (2/3:ℝ))).trans_eq ?_
  ring

end Weights

/-- **The likelihood pilot has risk o(n^{-2/3})** for every density of bounded variation on [0,1].
The numbers α, θ and the shifts σ₁,…,σ_S are fixed, with S ≥ 1. With θ = 0 the density must be
bounded away from zero. -/
theorem lik_pilot {f : ℝ → ℝ} (hf : BVDensity f) {S : ℕ} (hS : 0 < S) {α θ : ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hpos : 0 < θ ∨ ∃ c > 0, ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x)
    {J : ℕ → ℕ} (hJ : ∀ n, n ≤ 2 ^ J n) {σ : Fin S → ℝ} (hσ : ∀ i, σ i ∈ Icc (0:ℝ) 1) :
    PilotRisk f (likPilot α θ J σ) := by
  have hv := onLine_bv hf.bv
  obtain ⟨M, hM0, hM⟩ := hf.bounded
  have hon : ∀ x ∈ Ioc (0:ℝ) 1, onLine f x = f x := fun x hx => indicator_of_mem hx f
  have h0F : ∀ x, x ∉ Ioc (0:ℝ) 1 → onLine f x = 0 := fun x hx => indicator_of_notMem hx f
  have hn : ∀ x, 0 ≤ onLine f x :=
    indicator_nonneg fun x hx => hf.nonneg x (Ioc_subset_Icc_self hx)
  obtain ⟨c, hc, hlow⟩ : ∃ c > 0, ∀ x ∈ Ioc (0:ℝ) 1, c ≤ mixed θ (onLine f) x := by
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
    rcases hpos with h | ⟨c, hc, h⟩
    · exact ⟨θ, h, fun x _ => le_add_of_nonneg_left (mul_nonneg h1θ.le (hn x))⟩
    · refine ⟨(1-θ) * c, by positivity, fun x hx => ?_⟩
      rw [mixed, hon x hx]
      linarith [mul_le_mul_of_nonneg_left (h x hx) h1θ.le]
  have s : Weights.Setup (onLine f) θ c M := ⟨hv.measurable, hn, fun x => by
      by_cases hx : x ∈ Ioc (0:ℝ) 1
      · rw [hon x hx]; exact (le_abs_self _).trans (hM x (Ioc_subset_Icc_self hx))
      · rw [h0F x hx]; exact hM0, by
      rw [← hf.mass, interval_eq]
      exact integral_congr_ae (Weights.unit_ae.mono fun x hx => hon x hx), hθ, hθ1, hc, hlow⟩
  have h := setup_pilot s h0F hv h0 h1 hS hσ hJ
  have el : densLaw (onLine f) = densLaw f := by
    rw [densLaw, densLaw]
    exact withDensity_congr_ae (Weights.unit_ae.mono fun x hx => by simp only [hon x hx])
  have es (n : ℕ) : GeneralPilot.sampleLaw (onLine f) n = GeneralPilot.sampleLaw f n := by
    simp only [GeneralPilot.sampleLaw, el]
  have ed (u : ℝ → ℝ) : sqDist u (onLine f) = sqDist u f := by
    rw [sqDist, sqDist, interval_eq, interval_eq]
    exact integral_congr_ae (Weights.unit_ae.mono fun x hx => by simp only [hon x hx])
  exact ⟨h.l2, by simpa only [es, ed] using h.int, by simpa only [es, ed] using h.lim⟩

/-- **The nearest histogram attains the oracle risk.** The rule does not depend on f. -/
theorem lik_rule {S : ℕ} (hS : 0 < S) {α θ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hθ : 0 < θ)
    (hθ1 : θ < 1) {J : ℕ → ℕ} (hJ : ∀ n, n ≤ 2 ^ J n) {σ : Fin S → ℝ}
    (hσ : ∀ i, σ i ∈ Icc (0:ℝ) 1) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, CountableRule (B n)) ∧
    (∀ n X, PilotNear (likPilot α θ J σ n X) X (B n X) (1 / ((n:ℝ) + 1))) ∧
    ∀ f : ℝ → ℝ, BVDensity f →
      (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (GeneralPilot.sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n) atTop (𝓝 (limitRisk f)) := by
  choose B hR hB using fun n => exists_near_rule (likPilot_l2 hθ1 α J σ n)
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  exact ⟨B, hR, hB, fun f h => near_sharp h (lik_pilot h hS h0 h1 hθ.le hθ1 (.inl hθ) hJ hσ)
    (fun n => by positivity) tol_lim hR hB (oracleLimit f h)⟩

/-- The density 1/2 + x. -/
theorem slope_bv : BVDensity fun x => 1/2 + x where
  bv := MonotoneOn.boundedVariationOn (C := 2) (fun x _ y _ h => add_le_add_right h _)
    fun x hx => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  nonneg x hx := by linarith [hx.1]
  mass := by
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    simp; norm_num

/-- The density 1/2 + x, with the constants of the simulation: α = 0.9, θ = 0.01 and 16 equally
spaced shifts, on trees of depth ⌈log₂ n⌉. -/
example : PilotRisk (fun x => 1/2 + x)
    (likPilot (9/10) (1/100) (Nat.clog 2) fun i : Fin 16 => (i:ℝ) / 16) :=
  lik_pilot slope_bv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.inl (by norm_num)) (fun n => Nat.le_pow_clog one_lt_two n) fun i =>
      ⟨by positivity, by rw [div_le_one (by norm_num)]; exact_mod_cast i.2.le⟩

/-- A density with a jump, and θ = 0. -/
example : PilotRisk (fun x => if x ≤ 1/2 then 3/2 else 1/2)
    (likPilot (9/10) 0 (Nat.clog 2) fun i : Fin 16 => (i:ℝ) / 16) :=
  lik_pilot jump_bv (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (.inr ⟨1/2, by norm_num, fun x _ => by split_ifs <;> norm_num⟩)
    (fun n => Nat.le_pow_clog one_lt_two n) fun i =>
      ⟨by positivity, by rw [div_le_one (by norm_num)]; exact_mod_cast i.2.le⟩

end OracleCount.JumpRisk
