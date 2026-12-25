module

public import TameBins.GreedyRenewal
public import Mathlib.Probability.StrongLaw

/-!
# The greedy rule: all bins, and the law of large numbers

The greedy bins that start at `0` have independent, identically distributed sizes and lengths. So
almost surely there are about `√e / 2` bins per unit of length, and `√e / 2 * sparse k` bins with
`k` observations.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Greedy

/-- The gaps that are seen from the end of the first `n` greedy bins. -/
def later (n : ℕ) (w : ℕ → ℝ) : ℕ → ℝ := rest^[n] w

/-- The number of observations of the greedy bin with the index `n = 0, 1, …`. -/
def binSize (n : ℕ) (w : ℕ → ℝ) : ℕ := size (later n w)

/-- The length of the greedy bin with the index `n`. -/
def binLen (n : ℕ) (w : ℕ → ℝ) : ℝ := len (later n w)

/-- The greedy cuts: the start of the greedy bin with the index `n`. -/
def cut (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, binLen i w

@[simp] theorem later_zero (w : ℕ → ℝ) : later 0 w = w := rfl

theorem later_succ (n : ℕ) (w : ℕ → ℝ) : later (n + 1) w = later n (rest w) := rfl

theorem later_succ' (n : ℕ) (w : ℕ → ℝ) : later (n + 1) w = rest (later n w) :=
  Function.iterate_succ_apply' _ _ _

@[simp] theorem cut_zero (w : ℕ → ℝ) : cut 0 w = 0 := by simp [cut]

theorem cut_succ (n : ℕ) (w : ℕ → ℝ) : cut (n + 1) w = cut n w + binLen n w := by
  simp [cut, Finset.sum_range_succ]

@[fun_prop] theorem measurable_later (n : ℕ) : Measurable (later n) := measurable_rest.iterate n

@[fun_prop] theorem measurable_binSize (n : ℕ) : Measurable (binSize n) :=
  measurable_size.comp (measurable_later n)

@[fun_prop] theorem measurable_binLen (n : ℕ) : Measurable (binLen n) :=
  measurable_len.comp (measurable_later n)

/-- The first `n` bins and the gaps after them are independent. -/
theorem gapLaw_bins (n : ℕ) : ∀ (t : ℕ → Set (ℕ × ℝ)) (T : Set (ℕ → ℝ)),
    (∀ i, MeasurableSet (t i)) → MeasurableSet T →
    gapLaw {w | (∀ i < n, (binSize i w, binLen i w) ∈ t i) ∧ later n w ∈ T} =
      (∏ i ∈ Finset.range n, binLaw (t i)) * gapLaw T := by
  induction n with
  | zero => intro t T _ _; simp
  | succ n ih =>
    intro t T ht hT
    have hm : MeasurableSet {w | (∀ i < n, (binSize i w, binLen i w) ∈ t (i + 1)) ∧
        later n w ∈ T} := by
      simp only [ofPred_and, ofPred_forall]
      exact (MeasurableSet.iInter fun i => .iInter fun _ =>
        ((measurable_binSize i).prodMk (measurable_binLen i)) (ht _)).inter (measurable_later n hT)
    rw [Finset.prod_range_succ', mul_right_comm, ← ih _ T (fun i => ht (i + 1)) hT, mul_comm,
      ← gapLaw_renewal (ht 0) hm]
    congr 1; ext w
    simp only [mem_ofPred_eq]
    refine ⟨fun H => ⟨H.1 0 (by omega), fun i hi => H.1 (i + 1) (by omega), H.2⟩,
      fun H => ⟨fun i hi => ?_, H.2.2⟩⟩
    cases i with
    | zero => exact H.1
    | succ i => exact H.2.1 i (by omega)

/-- After any number of greedy bins the process starts afresh. -/
theorem map_later (n : ℕ) : gapLaw.map (later n) = gapLaw := by
  ext T hT
  have := gapLaw_bins n (fun _ => univ) T (fun _ => .univ) hT
  simp only [mem_univ, implies_true, true_and, measure_univ, Finset.prod_const_one, one_mul] at this
  rw [Measure.map_apply (measurable_later n) hT]
  exact this

/-- The joint law of all bins is the product law. -/
theorem map_bins : gapLaw.map (fun w n => (binSize n w, binLen n w)) =
    Measure.infinitePi fun _ => binLaw := by
  refine eq_infinitePi_nat fun n t ht => ?_
  have hm : MeasurableSet {f : ℕ → ℕ × ℝ | ∀ i < n, f i ∈ t i} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurable_pi_apply i (ht i)
  have := gapLaw_bins n t univ ht .univ
  simp only [mem_univ, and_true, measure_univ, mul_one] at this
  rw [Measure.map_apply (measurable_pi_iff.2 fun i =>
    (measurable_binSize i).prodMk (measurable_binLen i)) hm]
  exact this

theorem map_bin (n : ℕ) : gapLaw.map (fun w => (binSize n w, binLen n w)) = binLaw := by
  have h : (fun w => (binSize n w, binLen n w)) = (fun w => (size w, len w)) ∘ later n := rfl
  rw [h, ← Measure.map_map measurable_bin (measurable_later n), map_later, binLaw]

/-- **The greedy bins are independent.** -/
theorem iIndepFun_bins : iIndepFun (fun n w => (binSize n w, binLen n w)) gapLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun n =>
    (measurable_binSize n).prodMk (measurable_binLen n)]
  simp only [map_bin]
  exact map_bins

/-- **The greedy bins have the same law.** -/
theorem identDistrib_bins (n : ℕ) : IdentDistrib (fun w => (binSize n w, binLen n w))
    (fun w => (binSize 0 w, binLen 0 w)) gapLaw gapLaw :=
  ⟨((measurable_binSize n).prodMk (measurable_binLen n)).aemeasurable,
    ((measurable_binSize 0).prodMk (measurable_binLen 0)).aemeasurable, by rw [map_bin, map_bin]⟩

/-- Each greedy bin has `k` observations with probability `sparse k`. -/
theorem gapLaw_binSize (n j : ℕ) :
    gapLaw {w | binSize n w = j + 1} = ENNReal.ofReal (sparse (j + 1)) := by
  rw [← gapLaw_size, ← map_later n, Measure.map_apply (measurable_later n) (measurableSet_size _),
    map_later]
  rfl

/-- Almost surely all greedy bins are finite. -/
theorem ae_binSize_ne_zero : ∀ᵐ w ∂gapLaw, ∀ n, binSize n w ≠ 0 := by
  rw [ae_all_iff]
  intro n
  have h := ae_size_ne_zero
  rw [← map_later n] at h
  exact ae_of_ae_map (measurable_later n).aemeasurable h

/-- The strong law for a function of the bins. -/
theorem strong_law_bins {f : ℕ × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun w => f (size w, len w)) gapLaw) :
    ∀ᵐ w ∂gapLaw, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (binSize i w, binLen i w)) / n)
      atTop (𝓝 (∫ w, f (size w, len w) ∂gapLaw)) :=
  strong_law_ae_real (fun n w => f (binSize n w, binLen n w)) hi
    (fun _ _ hij => (iIndepFun_bins.indepFun hij).comp hf hf) fun i => (identDistrib_bins i).comp hf

/-! ### Counting the bins up to `T` -/

/-- The greedy bins that end in `(0, T]`. -/
def ended (T : ℝ) (w : ℕ → ℝ) : Set ℕ := {n | cut (n + 1) w ≤ T}

/-- The number of greedy bins that end in `(0, T]`. -/
def number (T : ℝ) (w : ℕ → ℝ) : ℕ := (ended T w).ncard

/-- The number of greedy bins with `k` observations that end in `(0, T]`. -/
def numberOf (k : ℕ) (T : ℝ) (w : ℕ → ℝ) : ℕ := {n ∈ ended T w | binSize n w = k}.ncard

theorem half_le_binLen (n : ℕ) (w : ℕ → ℝ) : 1 / 2 ≤ binLen n w := half_le_len _

theorem cut_strictMono (w : ℕ → ℝ) : StrictMono fun n => cut n w :=
  strictMono_nat_of_lt_succ fun n => by rw [cut_succ]; linarith [half_le_binLen n w]

theorem half_mul_le_cut (n : ℕ) (w : ℕ → ℝ) : n / 2 ≤ cut n w := by
  induction n with
  | zero => simp
  | succ n ih => rw [cut_succ]; push_cast; linarith [half_le_binLen n w]

theorem ended_eq (T : ℝ) (w : ℕ → ℝ) : ended T w = Iio (number T w) := by
  classical
  have hex : ∃ n, T < cut (n + 1) w := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * T)
    exact ⟨n, by have := half_mul_le_cut (n + 1) w; push_cast at this; linarith⟩
  have h : ended T w = Iio (Nat.find hex) := by
    ext n
    simp only [ended, mem_ofPred_eq, mem_Iio]
    refine ⟨fun hn => ?_, fun hn => not_lt.1 (Nat.find_min hex hn)⟩
    by_contra H
    have := (cut_strictMono w).monotone (show Nat.find hex + 1 ≤ n + 1 by omega)
    exact absurd (Nat.find_spec hex) (not_lt.2 (this.trans hn))
  have h2 : number T w = Nat.find hex := by
    rw [number, h, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  rw [h, h2]

/-- `number T w` is the index of the greedy bin that is open at `T`. -/
theorem lt_number {T : ℝ} {n : ℕ} : n < number T w ↔ cut (n + 1) w ≤ T := by
  have h := Set.ext_iff.1 (ended_eq T w) n
  exact h.symm

theorem cut_number_le {T : ℝ} (hT : 0 ≤ T) (w : ℕ → ℝ) : cut (number T w) w ≤ T := by
  rcases h : number T w with _ | n
  · simpa using hT
  · exact lt_number.1 (by omega)

theorem lt_cut_number (T : ℝ) (w : ℕ → ℝ) : T < cut (number T w + 1) w :=
  not_le.1 fun h => absurd (lt_number.2 h) (lt_irrefl _)

theorem numberOf_eq (k : ℕ) (T : ℝ) (w : ℕ → ℝ) : (numberOf k T w : ℝ) =
    ∑ i ∈ Finset.range (number T w), if binSize i w = k then 1 else 0 := by
  rw [Finset.sum_boole, numberOf, ← Set.ncard_coe_finset]
  congr 2; ext n
  simp [ended_eq]

theorem tendsto_number (w : ℕ → ℝ) : Tendsto (fun T => number T w) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (cut (n + 1) w)] with T hT
  exact (lt_number.2 hT).le

/-- The number of greedy bins per unit of length. -/
theorem inv_mean : (2 * exp (-(1 / 2)))⁻¹ = √(exp 1) / 2 := by
  rw [sqrt_eq_rpow, ← exp_mul, mul_inv, ← exp_neg]; norm_num; ring

/-- The renewal theorem for the counting function of the cuts. -/
theorem tendsto_number_div {w : ℕ → ℝ} {m : ℝ} (hm : 0 < m)
    (h : Tendsto (fun n : ℕ => cut n w / n) atTop (𝓝 m)) :
    Tendsto (fun T => (number T w : ℝ) / T) atTop (𝓝 m⁻¹) := by
  have hN := tendsto_number w
  have h1 : Tendsto (fun T => cut (number T w) w / number T w) atTop (𝓝 m) := h.comp hN
  have h2 : Tendsto (fun T => cut (number T w + 1) w / number T w) atTop (𝓝 m) := by
    have h3 : Tendsto (fun n : ℕ => cut (n + 1) w / (n + 1 : ℕ) * ((n + 1 : ℕ) / n)) atTop
        (𝓝 (m * 1)) := by
      refine (h.comp (tendsto_add_atTop_nat 1)).mul ?_
      have h4 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_one_div_atTop_nhds_zero_nat.const_add 1
      rw [add_zero] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    rw [mul_one] at h3
    have h4 : Tendsto (fun n : ℕ => cut (n + 1) w / n) atTop (𝓝 m) :=
      h3.congr fun n => div_mul_div_cancel₀ (by positivity)
    exact h4.comp hN
  have h3 : Tendsto (fun T => T / number T w) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with T hT
      exact div_le_div_of_nonneg_right (cut_number_le hT w) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun T =>
        div_le_div_of_nonneg_right (lt_cut_number T w).le (Nat.cast_nonneg _)
  exact (h3.inv₀ hm.ne').congr fun T => inv_div _ _

theorem ae_cut : ∀ᵐ w ∂gapLaw,
    Tendsto (fun n : ℕ => cut n w / n) atTop (𝓝 (2 * exp (-(1 / 2)))) := by
  have := strong_law_bins (f := fun p => p.2) measurable_snd integral_len.1
  rw [integral_len.2] at this
  exact this

theorem integral_indicator_size {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun w => if size w = k then (1:ℝ) else 0) gapLaw ∧
      ∫ w, (if size w = k then (1:ℝ) else 0) ∂gapLaw = sparse k := by
  refine integrable_size (f := fun i => if i = k then 1 else 0) (fun i => by positivity) ?_
  have := hasSum_ite_eq (k - 1) (sparse k)
  refine this.congr_fun fun j => ?_
  by_cases h : j = k - 1
  · have : j + 1 = k := by omega
    simp [h, Nat.sub_add_cancel hk]
  · have : j + 1 ≠ k := by omega
    simp [h, this]

/-- **The law of large numbers for the greedy bins.** Almost surely there are `√e / 2` greedy bins
per unit of length, and `√e / 2 * sparse k` bins with `k` observations. -/
theorem greedy_lln : ∀ᵐ w ∂gapLaw,
    Tendsto (fun T => (number T w : ℝ) / T) atTop (𝓝 (√(exp 1) / 2)) ∧
    ∀ k, 1 ≤ k → Tendsto (fun T => (numberOf k T w : ℝ) / T) atTop
      (𝓝 (√(exp 1) / 2 * sparse k)) := by
  have h1 : ∀ᵐ w ∂gapLaw, ∀ k, 1 ≤ k → Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, if binSize i w = k then (1:ℝ) else 0) / n) atTop (𝓝 (sparse k)) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 1 ≤ k
    · have := strong_law_bins (f := fun p => if p.1 = k then 1 else 0)
        ((measurable_of_countable fun i : ℕ => if i = k then (1:ℝ) else 0).comp measurable_fst)
        (integral_indicator_size hk).1
      rw [(integral_indicator_size hk).2] at this
      filter_upwards [this] with w hw _ using hw
    · exact Eventually.of_forall fun w h => absurd h hk
  filter_upwards [ae_cut, h1] with w hw hk
  have h2 := tendsto_number_div (by positivity) hw
  rw [inv_mean] at h2
  refine ⟨h2, fun k hk1 => ?_⟩
  have h3 := (((hk k hk1).comp (tendsto_number w))).mul h2
  rw [mul_comm (√(exp 1) / 2)]
  refine h3.congr' ?_
  filter_upwards [(tendsto_number w).eventually_gt_atTop 0] with T hT
  have : (number T w : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, numberOf_eq]
  rw [div_mul_div_cancel₀ this]

end TameBins.Greedy
