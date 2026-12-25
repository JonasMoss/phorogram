module

public import TameBins.LongTail
import Mathlib.Tactic

/-!
# All distances at once

`Model.tail`: for any density, the probability that a count error is at least `x` at some distance from
`p` with at most `V` expected observations is at most `C exp (-c min (x²/V, x))`. If the way from `p`
crosses the median, it is cut there. The proof covers the Poisson model and exactly `n` observations at
once (`models`): only `grid_tail` and `poisson_grid` are used. `dev_tail` is the case of exactly `n`
observations.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Long
open OracleCount (Batch draw countIn poissonSample)
open OracleCount.CLT (count_ico countField countField_le)
open FreeCuts (below)
open Profile.Tails.Cut (dev pop dist dist_mono pop_nonneg)

variable {n : ℕ} {f : ℝ → ℝ} {w : Batch} {S : Set ℝ} {b t u v x y V C : ℝ}

theorem dist_diff (hf : Density f) (h : u ≤ v) : (law f).real (Ico u v) = dist f v - dist f u := by
  have h1 : (law f).real (Ico u v) = ∫ t in Ico u v, f t := hf.real_eq measurableSet_Ico
  have h2 : dist f v - dist f u = ∫ t in u..v, f t := hf.cdf_diff u v
  rw [h1, h2, intervalIntegral.integral_of_le h, integral_Ico_eq_integral_Ioc]

theorem dist_cont (hf : Density f) : Continuous (dist f) := hf.cdf_cont

theorem pop_span (hf : Density f) (n : ℕ) (b t : ℝ) :
    n * (law f).real (span b t) = pop f n b t := by
  rw [span, dist_diff hf min_le_max, pop]
  rcases le_total b t with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.2 (dist_mono f h))]
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (dist_mono f h))]

/-- The error of the count between `b` and `t`, for a sample of any size. The expected count is that
for `n` observations. -/
def devB (f : ℝ → ℝ) (n : ℕ) (w : Batch) (b t : ℝ) : ℝ :=
  (below w.2 t - n * dist f t) - (below w.2 b - n * dist f b)

theorem count_below (w : Batch) (v : ℝ) : countIn (Iio v) w = below w.2 v := by
  simp only [countIn, FreeCuts.below, mem_Iio, Finset.sum_boole, Nat.cast_id]

theorem dev_span (hf : Density f) (w : Batch) (b t : ℝ) :
    |(countIn (span b t) w : ℝ) - pop f n b t| = |devB f n w b t| := by
  rw [← pop_span hf, span, dist_diff hf min_le_max, count_ico _ min_le_max, count_below, count_below,
    devB]
  rcases le_total b t with h | h
  · rw [min_eq_left h, max_eq_right h]; congr 1; ring
  · rw [min_eq_right h, max_eq_left h, ← abs_neg]; congr 1; ring

/-- What is used of the law `Q` of the sample: the exponential inequality on finite grids. -/
def Model (C : ℝ) (f : ℝ → ℝ) (n : ℕ) (Q : Measure Batch) : Prop :=
  0 < C ∧ ∀ S : Set ℝ, MeasurableSet S → (law f).real S ≤ 3 / 4 →
    ∀ z : ℕ → ℝ, Monotone z ∨ Antitone z → ∀ V x : ℝ, 0 < V → 0 < x → ∀ N : ℕ,
      Q {w | ∃ k ≤ N, w ∈ Off (law f) n S V x (z 0) (z k)} ≤
        ENNReal.ofReal (C * Real.exp (-(rateOf V x / 8)))

/-- The Poisson model and the sample of size `n`. -/
theorem models : ∃ C : ℝ, ∀ f, Density f → ∀ n : ℕ, Model C f n (poissonSample (law f) n) ∧
    Model C f n ((samples f n).map (draw n)) := by
  obtain ⟨C, hC, h⟩ := grid_tail
  refine ⟨2 + C, fun f hf n => ?_⟩
  have := hf.prob
  have := hf.prob_samples n
  refine ⟨⟨by positivity, fun S _ _ z hz V x hV hx N => ?_⟩, by positivity,
    fun S hS hμ z hz V x hV hx N => ?_⟩
  · have e : {w | ∃ k ≤ N, w ∈ Off (law f) n S V x (z 0) (z k)} =
        ⋃ k ∈ Finset.range (N + 1), Off (law f) n S V x (z 0) (z k) := by ext w; simp
    rw [e, ← ofReal_measureReal (measure_ne_top (poissonSample (law f) n) _)]
    refine ENNReal.ofReal_le_ofReal ((poisson_grid hz hV hx n N S).trans ?_)
    gcongr; linarith
  · have e : {w | ∃ k ≤ N, w ∈ Off (law f) n S V x (z 0) (z k)} =
        ⋃ k ∈ Finset.range (N + 1), Off (law f) n S V x (z 0) (z k) := by ext w; simp
    have hm : MeasurableSet {w | ∃ k ≤ N, w ∈ Off (law f) n S V x (z 0) (z k)} := by
      rw [e]
      exact Finset.measurableSet_biUnion _ fun k _ => countField_le S _ Off.measurable
    rw [Measure.map_apply (OracleCount.measurable_draw n) hm, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((h (law f) S hS hμ z hz V x hV hx n N).trans ?_)
    gcongr; linarith

variable {Q : Measure Batch}

/-- All dyadic distances on one side of `b`. -/
theorem Model.half (h : Model C f n Q) (hf : Density f) (hS : MeasurableSet S)
    (hμ : (law f).real S ≤ 3 / 4) (b σ : ℝ) (hV : 0 < V) (hx : 0 < x) :
      Q {w | ∃ j k : ℕ, span b (b + σ * (k / 2 ^ j)) ⊆ S ∧
        pop f n b (b + σ * (k / 2 ^ j)) ≤ V ∧ x ≤ |devB f n w b (b + σ * (k / 2 ^ j))|} ≤
      ENNReal.ofReal (C * Real.exp (-(rateOf V x / 8))) := by
  set P : ℝ → Batch → Prop := fun t w => span b t ⊆ S ∧ pop f n b t ≤ V ∧ x ≤ |devB f n w b t|
  set z : ℕ → ℕ → ℝ := fun j k => b + σ * (k / 2 ^ j)
  set E : ℕ → Set Batch := fun j => {w | ∃ k ≤ 4 ^ j, P (z j k) w}
  have hz (j : ℕ) : Monotone (z j) ∨ Antitone (z j) := by
    rcases le_total 0 σ with h | h
    · left; intro k l hkl; simp only [z]; gcongr
    · right; intro k l hkl
      simp only [z]
      have : (k:ℝ) / 2 ^ j ≤ l / 2 ^ j := by gcongr
      nlinarith
  have hE (j : ℕ) : Q (E j) ≤ ENNReal.ofReal (C * Real.exp (-(rateOf V x / 8))) := by
    have h1 := h.2 S hS hμ (z j) (hz j) V x hV hx (4 ^ j)
    have e0 : z j 0 = b := by simp [z]
    have e : {w | ∃ k ≤ 4 ^ j, w ∈ Off (law f) n S V x (z j 0) (z j k)} = E j := by
      ext w
      simp only [E, P, Off, mem_ofPred_eq, e0, pop_span hf, dev_span hf]
    rwa [e] at h1
  have shift (j k d : ℕ) : z (j + d) (k * 2 ^ d) = z j k := by
    simp only [z]; push_cast; rw [pow_add]; congr 2; field_simp
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun j w ⟨k, hk, hP⟩ => ⟨k * 2 ^ 1, ?_, by rwa [shift j k 1]⟩
    rw [pow_succ]; omega
  have hsub : {w | ∃ j k : ℕ, P (z j k) w} ⊆ ⋃ j, E j := by
    rintro w ⟨j, k, hP⟩
    refine mem_iUnion.2 ⟨j + k, k * 2 ^ k, ?_, by rwa [shift j k k]⟩
    have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    calc k * 2 ^ k ≤ 2 ^ k * 2 ^ k := by gcongr
      _ = 4 ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 4 ^ (j + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hE

theorem exists_dyadic {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) : ∃ j k : ℕ,
    a < (k:ℝ) / 2 ^ j ∧ (k:ℝ) / 2 ^ j < c := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (c - a))
  have h0 : 0 < c - a := sub_pos.2 hac
  have h1 : (j:ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : 1 < (c - a) * 2 ^ j := by
    rw [div_lt_iff₀ h0] at hj; nlinarith
  have hp : (0:ℝ) < 2 ^ j := by positivity
  refine ⟨j, ⌊a * 2 ^ j⌋₊ + 1, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; push_cast; exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ hp]; push_cast
    linarith [Nat.floor_le (show 0 ≤ a * 2 ^ j by positivity)]

/-- A dyadic distance close to `t`, with nearly the same error. -/
theorem exists_near (hf : Density f) (hV : 0 < V) (hx : 0 < x) (h1 : pop f n b t ≤ V)
    (h2 : x ≤ |devB f n w b t|) {m₀ m₁ : ℝ} (hb : m₀ < b ∧ b ≤ m₁) (ht : m₀ < t ∧ t ≤ m₁) :
    ∃ σ ∈ ({1, -1} : Set ℝ), ∃ j k : ℕ, span b (b + σ * (k / 2 ^ j)) ⊆ Ico m₀ m₁ ∧
      pop f n b (b + σ * (k / 2 ^ j)) ≤ 2 * V ∧ x / 2 ≤ |devB f n w b (b + σ * (k / 2 ^ j))| := by
  have hne : t ≠ b := by
    rintro rfl
    simp [devB] at h2; linarith
  have hc := dist_cont hf
  have ev : ∀ᶠ s in 𝓝[<] t, m₀ < s ∧ (b < t → b < s) ∧ pop f n b s < 2 * V ∧
      x / 2 < |devB f n w b s| := by
    have l1 : Tendsto (fun s => pop f n b s) (𝓝[<] t) (𝓝 (pop f n b t)) := by
      unfold pop
      exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun s => |((below w.2 t : ℝ) - n * dist f s) - (below w.2 b - n * dist f b)|)
        (𝓝[<] t) (𝓝 |devB f n w b t|) := by
      unfold devB
      exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
    have l3 : ∀ᶠ s in 𝓝[<] t, below w.2 s = below w.2 t := by
      have h : ∀ᶠ s in 𝓝[<] t, ∀ i, w.2 i < t → w.2 i < s := eventually_all.2 fun i => by
        by_cases hi : w.2 i < t
        · filter_upwards [Ioo_mem_nhdsLT hi] with r hr _ using hr.1
        · exact .of_forall fun _ h => (hi h).elim
      filter_upwards [h, self_mem_nhdsWithin] with s hs hst
      exact le_antisymm (FreeCuts.below_mono w.2 (le_of_lt hst)) (Finset.card_le_card fun i => by
        simpa using hs i)
    have l4 : ∀ᶠ s in 𝓝[<] t, b < t → b < s := by
      by_cases h : b < t
      · filter_upwards [Ioo_mem_nhdsLT h] with s hs _ using hs.1
      · exact .of_forall fun _ h' => (h h').elim
    filter_upwards [Ioo_mem_nhdsLT ht.1, l4, l1.eventually_lt_const (show pop f n b t < 2 * V by
      linarith), l2.eventually_const_lt (show x / 2 < |devB f n w b t| by linarith), l3] with s a1 a2 a3
      a4 a5
    refine ⟨a1.1, a2, a3, ?_⟩
    rw [devB, a5]; exact a4
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 ev
  have ha : a < t := ha
  -- a dyadic distance with its place in `(a,t)`, on the side of `t`
  have pick : ∃ σ ∈ ({1, -1} : Set ℝ), ∃ j k : ℕ, a < b + σ * ((k:ℝ) / 2 ^ j) ∧
      b + σ * ((k:ℝ) / 2 ^ j) < t := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨j, k, c1, c2⟩ := exists_dyadic (a := b - t) (c := b - a) (by linarith) (by linarith)
      exact ⟨-1, by simp, j, k, by linarith, by linarith⟩
    · obtain ⟨j, k, c1, c2⟩ := exists_dyadic (a := max 0 (a - b)) (c := t - b) (le_max_left _ _)
        (max_lt (by linarith) (by linarith))
      have := (le_max_right 0 (a - b)).trans_lt c1
      exact ⟨1, by simp, j, k, by linarith, by linarith⟩
  obtain ⟨σ, hσ, j, k, c1, c2⟩ := pick
  obtain ⟨d1, d2, d3, d4⟩ := hsub ⟨c1, c2⟩
  refine ⟨σ, hσ, j, k, Ico_subset_Ico (le_min hb.1.le d1.le) (max_le hb.2 (c2.le.trans ht.2)),
    d3.le, d4.le⟩

/-- **All distances from `p`**, with a bound for the expected count. -/
theorem Model.tail (h : Model C f n Q) (hf : Density f) (p : ℝ) (hV : 0 < V) (hx : 0 < x) :
    Q {w | ∃ t, pop f n p t ≤ V ∧ x ≤ |devB f n w p t|} ≤
      ENNReal.ofReal (8 * C * Real.exp (-(rateOf V x / 256))) := by
  have := hf.prob
  have hC := h.1
  have hc := dist_cont hf
  -- two quantiles
  have quant (a : ℝ) (h0 : 0 < a) (h1 : a < 1) : ∃ m, dist f m = a := by
    obtain ⟨u, hu⟩ := ((tendsto_cdf_atBot (law f)).eventually_lt_const h0).exists
    obtain ⟨v, hv⟩ := ((tendsto_cdf_atTop (law f)).eventually_const_lt h1).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨u, hu.le⟩ ⟨v, hv.le⟩
  obtain ⟨m, hm⟩ := quant (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨m₀, hm₀⟩ := quant (1 / 4) (by norm_num) (by norm_num)
  have hlt : m₀ < m := (dist_mono f).reflect_lt (by rw [hm, hm₀]; norm_num)
  have big : ∀ S : Set ℝ, S = Iio m ∨ S = Ici m₀ → MeasurableSet S ∧ (law f).real S ≤ 3 / 4 := by
    have h1 (v : ℝ) : (law f).real (Iio v) = dist f v := by
      have : NullSingletonClass (law f) := by unfold law; infer_instance
      exact (measureReal_congr Iio_ae_eq_Iic).trans (cdf_eq_real (law f) v).symm
    rintro S (rfl | rfl)
    · exact ⟨measurableSet_Iio, by rw [h1, hm]; norm_num⟩
    · refine ⟨measurableSet_Ici, ?_⟩
      rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, h1, hm₀]; norm_num
  set Z : ℝ → Set ℝ → ℝ → Set Batch := fun b S σ =>
    {w | ∃ j k : ℕ, span b (b + σ * (k / 2 ^ j)) ⊆ S ∧
      pop f n b (b + σ * (k / 2 ^ j)) ≤ 2 * V ∧ x / 4 ≤ |devB f n w b (b + σ * (k / 2 ^ j))|}
  have hZ (b : ℝ) (S : Set ℝ) (hS : S = Iio m ∨ S = Ici m₀) (σ : ℝ) : Q (Z b S σ) ≤
      ENNReal.ofReal (C * Real.exp (-(rateOf V x / 256))) := by
    refine (h.half hf (V := 2 * V) (x := x / 4) (big S hS).1 (big S hS).2 b σ (by positivity)
      (by positivity)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le))
    have h1 : rateOf V x ≤ x ^ 2 / V := min_le_left _ _
    have h2 := rateOf_le (V := V) (x := x)
    have h3 := rateOf_pos hV hx
    have h4 : rateOf V x / 32 ≤ rateOf (2 * V) (x / 4) := by
      refine le_min ?_ (by linarith)
      rw [show (x / 4) ^ 2 / (2 * V) = x ^ 2 / V / 32 by field_simp; norm_num]
      linarith
    linarith
  -- one part of the way, on one side of the median
  have part (w : Batch) (b t : ℝ) (h1 : pop f n b t ≤ V) (h2 : x / 2 ≤ |devB f n w b t|)
      (h3 : b ≤ m ∧ t ≤ m ∨ m ≤ b ∧ m ≤ t) :
      w ∈ Z b (Iio m) 1 ∪ Z b (Iio m) (-1) ∪ (Z b (Ici m₀) 1 ∪ Z b (Ici m₀) (-1)) := by
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain ⟨σ, hσ, j, k, c1, c2, c3⟩ := exists_near hf hV (half_pos hx) h1 h2
        (m₀ := min b t - 1) (m₁ := m) ⟨by linarith [min_le_left b t], h3⟩
        ⟨by linarith [min_le_right b t], h4⟩
      left
      have : w ∈ Z b (Iio m) σ := ⟨j, k, c1.trans fun _ h => h.2, c2, by linarith⟩
      rcases hσ with rfl | rfl
      · exact .inl this
      · exact .inr this
    · obtain ⟨σ, hσ, j, k, c1, c2, c3⟩ := exists_near hf hV (half_pos hx) h1 h2
        (m₀ := m₀) (m₁ := max b t) ⟨by linarith, le_max_left _ _⟩ ⟨by linarith, le_max_right _ _⟩
      right
      have : w ∈ Z b (Ici m₀) σ := ⟨j, k, c1.trans fun _ h => h.1, c2, by linarith⟩
      rcases hσ with rfl | rfl
      · exact .inl this
      · exact .inr this
  set W : ℝ → Set Batch := fun b =>
    Z b (Iio m) 1 ∪ Z b (Iio m) (-1) ∪ (Z b (Ici m₀) 1 ∪ Z b (Ici m₀) (-1))
  have hW (b : ℝ) : Q (W b) ≤
      ENNReal.ofReal (4 * (C * Real.exp (-(rateOf V x / 256)))) := by
    have hpos : 0 ≤ C * Real.exp (-(rateOf V x / 256)) := by positivity
    rw [show 4 * (C * Real.exp (-(rateOf V x / 256))) = (C * Real.exp (-(rateOf V x / 256)) +
      C * Real.exp (-(rateOf V x / 256))) + (C * Real.exp (-(rateOf V x / 256)) +
      C * Real.exp (-(rateOf V x / 256))) by ring, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hpos hpos]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_) <;>
      refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact hZ _ _ (.inl rfl) _
    · exact hZ _ _ (.inl rfl) _
    · exact hZ _ _ (.inr rfl) _
    · exact hZ _ _ (.inr rfl) _
  have hsub : {w | ∃ t, pop f n p t ≤ V ∧ x ≤ |devB f n w p t|} ⊆ W p ∪ W m := by
    rintro w ⟨t, h1, h2⟩
    by_cases h3 : p ≤ m ∧ t ≤ m ∨ m ≤ p ∧ m ≤ t
    · exact .inl (part w p t h1 (by linarith) h3)
    -- the median lies between `p` and `t`
    have h4 : pop f n p m ≤ pop f n p t ∧ pop f n m t ≤ pop f n p t := by
      unfold pop
      rcases le_total p m with h5 | h5
      · have h6 : m ≤ t := by by_contra! h6; exact h3 (.inl ⟨h5, h6.le⟩)
        have a1 := dist_mono f h5
        have a2 := dist_mono f h6
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        constructor <;> gcongr
      · have h6 : t ≤ m := by by_contra! h6; exact h3 (.inr ⟨h5, h6.le⟩)
        have a1 := dist_mono f h5
        have a2 := dist_mono f h6
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        constructor <;> gcongr
    have h5 : devB f n w p t = devB f n w p m + devB f n w m t := by unfold devB; ring
    rw [h5] at h2
    have h6 := h2.trans (abs_add_le _ _)
    rcases le_or_gt (x / 2) |devB f n w p m| with h7 | h7
    · exact .inl (part w p m (h4.1.trans h1) h7 ((le_total p m).imp (fun k => ⟨k, le_rfl⟩)
        fun k => ⟨k, le_rfl⟩))
    · exact .inr (part w m t (h4.2.trans h1) (by linarith) ((le_total t m).imp
        (fun k => ⟨le_rfl, k⟩) fun k => ⟨le_rfl, k⟩))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hW p) (hW m)).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- The case of exactly `n` observations. -/
theorem dev_tail : ∃ C : ℝ, 0 < C ∧ ∀ f, Density f → ∀ p V x : ℝ, 0 < V → 0 < x → ∀ n : ℕ,
    samples f n {X | ∃ t, pop f n p t ≤ V ∧ x ≤ |dev f X p t|} ≤
      ENNReal.ofReal (C * Real.exp (-(rateOf V x / 256))) := by
  obtain ⟨C, h⟩ := models
  refine ⟨8 * |C| + 1, by positivity, fun f hf p V x hV hx n => ?_⟩
  refine (Measure.le_map_apply (OracleCount.measurable_draw n).aemeasurable
    {w | ∃ t, pop f n p t ≤ V ∧ x ≤ |devB f n w p t|}).trans
    (((h f hf n).2.tail hf p hV hx).trans (ENNReal.ofReal_le_ofReal ?_))
  gcongr
  linarith [le_abs_self C]

end TameBins.Long
