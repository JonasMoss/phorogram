module

public import CountClt.PoissonWindow
public import AlmostSure.Basic
public import Count.ZoneMax
public import Count.Envelope
import Mathlib.Tactic

/-! # The largest count error in a window

The centred counts of all intervals in a window of a Poisson sample have one bound with all moments
(`exists_noise`). The constant depends only on the expected number of observations in the window, in
units n^{2/3}. The file also has a few rules for variables with bounded moments. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure (cnt)

section Moments
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  {X : Ω → ℝ} {A : ℕ → ℝ}

theorem Moments.const_mul (hX : Moments P X A) {c : ℝ} (hc : 0 ≤ c) :
    Moments P (fun w => c * X w) fun k => c^k * A k := by
  refine ⟨hX.meas.const_mul c, fun w => mul_nonneg hc (hX.nonneg w), fun k => ?_, fun k => ?_⟩
  · simp_rw [mul_pow]; exact (hX.int k).const_mul _
  · simp_rw [mul_pow]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hX.le k) (pow_nonneg hc k)

theorem Moments.sq (hX : Moments P X A) : Moments P (fun w => X w ^ 2) fun k => A (2*k) := by
  refine ⟨hX.meas.pow_const 2, fun w => sq_nonneg _, fun k => ?_, fun k => ?_⟩
  · simp_rw [← pow_mul]; exact hX.int _
  · simp_rw [← pow_mul]; exact hX.le _

/-- The sum of K variables with the same bounds. No independence is needed. -/
theorem Moments.sum [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {K : ℕ} (hA : 1 ≤ A 0)
    (h : ∀ j < K, Moments P (Z j) A) :
    Moments P (fun w => ∑ j ∈ Finset.range K, Z j w) fun k => (K:ℝ)^k * A k := by
  have h0 (j) (hj : j ∈ Finset.range K) := h j (Finset.mem_range.mp hj)
  refine .of_le (Finset.measurable_fun_sum _ fun j hj => (h0 j hj).meas)
    (fun w => Finset.sum_nonneg fun j hj => (h0 j hj).nonneg w) fun k => ?_
  cases k with
  | zero => exact ⟨fun _ => 1, integrable_const _, fun w => by simp, by simpa using hA⟩
  | succ q =>
    refine ⟨fun w => (K:ℝ)^q * ∑ j ∈ Finset.range K, Z j w ^ (q+1),
      (integrable_finsetSum _ fun j hj => (h0 j hj).int _).const_mul _, fun w => ?_, ?_⟩
    · have := weighted_pow (Finset.range K) (fun _ => 1) (fun j => Z j w)
        (fun _ _ => zero_le_one) (fun j hj => (h0 j hj).nonneg w) q
      simpa using this
    · rw [integral_const_mul, integral_finsetSum _ fun j hj => (h0 j hj).int _, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_sum fun j hj => (h0 j hj).le _).trans (by simp)

/-- Bounds on the moments pass to another space by a map that preserves the measure. -/
theorem Moments.comp {Y : Ω' → ℝ} (hY : Moments Q Y A) {g : Ω → Ω'} (hg : Measurable g)
    (hm : P.map g = Q) : Moments P (Y ∘ g) A := by
  subst hm
  refine ⟨hY.meas.comp hg, fun w => hY.nonneg _, fun k => (hY.int k).comp_measurable hg,
    fun k => ?_⟩
  have := hY.le k
  rwa [integral_map hg.aemeasurable (hY.meas.pow_const k).aestronglyMeasurable] at this

end Moments

/-- One variable for the whole path of a uniform sample in a window. -/
theorem uniform_noise {n : ℕ} {T a b A : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ T) (hA : √(2*(b-a)) + 1/T ≤ A) :
    ∃ U : Batch → ℝ, Moments (batchLaw n) U (Tube.momentBound 2 A) ∧
      ∀ᵐ w ∂batchLaw n, ∀ t ∈ Icc a b, |batchZ n T w t - batchZ n T w a| ≤ U w := by
  have hT0 : 0 < T := by linarith
  have h1A : 0 ≤ A := le_trans (by positivity) hA
  choose E hE hP hZ using fun k : ℕ =>
    zone_max (x := (k:ℝ)+1) hT0 hn ha hab hb (by positivity)
  have hm (k : ℕ) : MeasurableSet (E k)ᶜ :=
    (region_le measurableSet_Ioc _ (hE k)).compl
  have ht (k : ℕ) : (batchLaw n).real (E k)ᶜ ≤ 2 * Real.exp (-((k:ℝ)+1)) := hP k
  refine ⟨Tube.envelope (fun k => (E k)ᶜ) A, ⟨Tube.envelope_measurable _ hm A,
    fun w => mul_nonneg h1A (by positivity),
    fun k => (Tube.envelope_moment _ zero_le_two h1A hm ht k).1,
    fun k => (Tube.envelope_moment _ zero_le_two h1A hm ht k).2⟩, ?_⟩
  have := Tube.envelope_dominates (fun k => (E k)ᶜ) (A := A)
    (ι := fun _ => Icc a b) (fun w t => |batchZ n T w t - batchZ n T w a|) ht
    fun k w hw t => by
      refine (hZ k w (not_not.mp hw) t t.2).trans ?_
      have hx : 1 ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
      have h1 : √(2*(b-a)*((k:ℝ)+1)) ≤ √(2*(b-a))*((k:ℝ)+1) := by
        rw [Real.sqrt_mul (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
          (Real.sqrt_nonneg _)
      have h2 : 2*(1/T)*((k:ℝ)+1)/3 ≤ 1/T*((k:ℝ)+1) := by
        have : 0 ≤ 1/T*((k:ℝ)+1) := by positivity
        linarith
      have h3 : (k:ℝ)+1 ≤ ((k:ℝ)+1)^12 := le_self_pow₀ hx (by norm_num)
      calc _ ≤ (√(2*(b-a))+1/T)*((k:ℝ)+1) := by linarith
        _ ≤ _ := mul_le_mul hA h3 (by positivity) h1A
  filter_upwards [this] with w hw t ht
  exact hw ⟨t, ht⟩

/-- **One bound for all centred counts in a window.** The constant A is small for a short window. -/
theorem exists_noise_small (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ}
    {T p q A : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hpq : lawTime μ p < lawTime μ q)
    (hA : √(2*(T*(lawTime μ q - lawTime μ p))) + 1/T ≤ A) :
    ∃ U : Batch → ℝ, Moments (poissonSample μ n) U (Tube.momentBound 2 A) ∧
      ∀ᵐ w ∂poissonSample μ n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        |(cnt w l r : ℝ) - n * (lawTime μ r - lawTime μ l)| ≤ 2 * T * U w + 1 := by
  have hT0 : 0 < T := by linarith
  set G := lawTime μ with hG
  have hmono : Monotone G := monotone_lawTime μ
  have hm := measurable_mapBatch hmono.measurable
  have hlaw : (poissonSample μ n).map (mapBatch G) = batchLaw n := by
    rw [mapBatch_law μ hmono.measurable, map_lawTime]
  have hq : QuasiMeasurePreserving (mapBatch G) (poissonSample μ n) (batchLaw n) :=
    ⟨hm.aemeasurable, by rw [hlaw]⟩
  obtain ⟨U, hU, h⟩ := uniform_noise (A := A) (a := T * G p) (b := T * G q) hT hn
    (mul_nonneg hT0.le (cdf_nonneg μ p)) (mul_lt_mul_of_pos_left hpq hT0)
    (mul_le_of_le_one_right hT0.le (cdf_le_one μ q)) (by rw [← mul_sub]; exact hA)
  refine ⟨U ∘ mapBatch G, hU.comp hm hlaw, ?_⟩
  filter_upwards [hq.ae h, hq.ae (poissonSample_injective (μ := uniformTime) n)] with w hw hi
  intro l r hl hlr hr
  -- the count before t and the count up to time G t differ by at most one
  have key (t : ℝ) : OracleCount.before w t ≤ ∑ i, (if G (w.2 i) ≤ G t then (1:ℝ) else 0) ∧
      (∑ i, if G (w.2 i) ≤ G t then (1:ℝ) else 0) ≤ OracleCount.before w t + 1 := by
    classical
    unfold OracleCount.before
    refine ⟨Finset.sum_le_sum fun i _ => ?_, ?_⟩
    · by_cases h1 : w.2 i < t
      · rw [ite_eq_left h1, ite_eq_left (hmono h1.le)]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    · rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      have h1 : ((Finset.univ.filter fun i => G (w.2 i) = G t).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun i hi' j hj => hi ?_)
        exact ((Finset.mem_filter.mp hi').2).trans (Finset.mem_filter.mp hj).2.symm
      refine le_trans ?_ h1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h2 : w.2 i < t
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
      · have h3 := hmono (not_lt.mp h2)
        rw [ite_eq_right h2]
        by_cases h4 : G (w.2 i) ≤ G t
        · rw [ite_eq_left h4, ite_eq_left (le_antisymm h4 h3)]; norm_num
        · rw [ite_eq_right h4]; split_ifs <;> norm_num
  have hZ (t : ℝ) : T * batchZ n T (mapBatch G w) (T * G t) =
      (∑ i, if G (w.2 i) ≤ G t then (1:ℝ) else 0) - n * G t := by
    unfold batchZ
    rw [mul_div_cancel_left₀ _ hT0.ne', mul_div_cancel₀ _ hT0.ne']; rfl
  have hc : (cnt w l r : ℝ) = OracleCount.before w r - OracleCount.before w l := by
    unfold cnt countIn OracleCount.before
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mem_Ico]
    split_ifs <;> first | (norm_num; done) | grind
  have h1 := hw (T * G l) ⟨by gcongr; exact hmono hl, by gcongr; exact hmono (hlr.trans hr)⟩
  have h2 := hw (T * G r) ⟨by gcongr; exact hmono (hl.trans hlr), by gcongr; exact hmono hr⟩
  have h3 := key l
  have h4 := key r
  have h5 := hZ l
  have h6 := hZ r
  rw [abs_le] at h1 h2
  have h7 := mul_le_mul_of_nonneg_left h1.1 hT0.le
  have h8 := mul_le_mul_of_nonneg_left h1.2 hT0.le
  have h9 := mul_le_mul_of_nonneg_left h2.1 hT0.le
  have h10 := mul_le_mul_of_nonneg_left h2.2 hT0.le
  rw [hc, abs_le]
  simp only [Function.comp_apply]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem exists_noise (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ}
    {T p q A : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hpq : lawTime μ p < lawTime μ q)
    (hA : √(2*(T*(lawTime μ q - lawTime μ p))) + 1 ≤ A) :
    ∃ U : Batch → ℝ, Moments (poissonSample μ n) U (Tube.momentBound 2 A) ∧
      ∀ᵐ w ∂poissonSample μ n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        |(cnt w l r : ℝ) - n * (lawTime μ r - lawTime μ l)| ≤ T * (2 * U w + 1) := by
  have h1 : 1/T ≤ 1 := (div_le_one (by linarith)).mpr hT
  obtain ⟨U, hU, h⟩ := exists_noise_small μ (A := A) hT hn hpq (by linarith)
  refine ⟨U, hU, ?_⟩
  filter_upwards [h] with w hw l r hl hlr hr
  exact (hw l r hl hlr hr).trans (by linarith)

end OracleCount.CLT
