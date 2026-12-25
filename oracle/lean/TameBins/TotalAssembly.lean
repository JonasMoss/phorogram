module

public import TameBins.TotalInterface
import Mathlib.Tactic

/-!
# The formula from a scale

If the number of bins divided by `A n` tends to `w 0` in probability, if the shares tend to
`w (k + 1) / w 0`, and if the formula divided by `A n` tends to `w k` for each `k`, then the formula
holds (`Scaled.holds`). The case of a finite `∫ (f |f'|)^(1/3)` is dominated convergence and the
count law (`finite_scaled`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open OracleCount OracleCount.SharpCount

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {A : ℕ → ℝ} {w : ℕ → ℝ} {n k : ℕ}

/-- `A n` is a scale for the bins of `f`, with the limits `w`. -/
structure Scaled (ρ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) (A : ℕ → ℝ) (w : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < A n
  first : 0 < w 0
  nonneg : ∀ k, 0 ≤ w k
  sum : HasSum (fun k => w (k + 1) / w 0) 1
  int : ∀ᶠ n in atTop, Integrable (dens ρ f n 0)
  lim : ∀ k, Tendsto (fun n => mean ρ f n k / A n) atTop (𝓝 (w k))
  count : ∀ ε : ℝ, 0 < ε → Likely f D fun n c => |(c.length : ℝ) / A n - w 0| ≤ ε
  shares : ∀ ε : ℝ, 0 < ε → Likely f D fun _ c =>
    ∑' k, |share c (k + 1) - w (k + 1) / w 0| ≤ ε

/-- Two statements that hold with a probability that tends to one, and a consequence. -/
theorem likely_of (hf : Density f) {P Q R : ℕ → List ℕ → Prop} (h : Likely f D P)
    (h' : Likely f D Q) (hR : ∀ᶠ n in atTop, ∀ c, P n c → Q n c → R n c) : Likely f D R := by
  have h1 := h.add h'
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hR] with n hn
  have := hf.prob_samples n
  refine (measureReal_mono (fun X hX => ?_)).trans (measureReal_union_le _ _)
  by_contra h2
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h2
  exact hX ⟨h2.1.1, fun c hc => hn c (h2.1.2 c hc) (h2.2.2 c hc)⟩

/-- The number of bins with `k + 1` observations is the share times the number of bins. -/
theorem count_eq_share (c : List ℕ) (k : ℕ) : (c.count k : ℝ) = c.length * share c k := by
  rcases Nat.eq_zero_or_pos c.length with h | h
  · rw [List.length_eq_zero_iff.1 h]; simp
  · rw [share, mul_div_cancel₀ _ (by positivity)]

theorem summable_share (c : List ℕ) : Summable fun k => share c (k + 1) := by
  refine (summable_nat_add_iff (f := fun k => share c k) 1).2
    (summable_of_hasFiniteSupport (c.toFinset.finite_toSet.subset fun k hk => ?_))
  rw [Finset.mem_coe, List.mem_toFinset]
  by_contra h
  exact hk (by simp [share, List.count_eq_zero_of_not_mem h])

/-- **The deterministic step.** All sizes at once, from the shares. -/
theorem total_close {c : List ℕ} {p N : ℕ → ℝ} {M η : ℝ} (hM : 0 < M) (hη : η ≤ 1)
    (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (hN : HasSum (fun k => N k / M) 1)
    (h1 : |(c.length : ℝ) / M - 1| ≤ η) (h2 : ∑' k, |share c (k + 1) - p k| ≤ η)
    (h3 : ∑' k, |N k / M - p k| ≤ η) :
    (∑' k, |(c.count (k + 1) : ℝ) - N k|) / M ≤ 4 * η := by
  set r := (c.length : ℝ) / M
  have hr : 0 ≤ r := by positivity
  have hr2 : r ≤ 2 := by linarith [(abs_le.1 h1).2]
  have s1 : Summable fun k => |share c (k + 1) - p k| :=
    ((summable_share c).sub hp1.summable).abs
  have s2 : Summable fun k => |N k / M - p k| := (hN.summable.sub hp1.summable).abs
  have key : ∀ k, |(c.count (k + 1) : ℝ) - N k| / M ≤
      r * |share c (k + 1) - p k| + η * p k + |N k / M - p k| := fun k => by
    have e : |(c.count (k + 1) : ℝ) - N k| / M = |r * (share c (k + 1) - p k) +
        (r - 1) * p k + (p k - N k / M)| := by
      rw [count_eq_share, ← abs_of_pos hM, ← abs_div, abs_of_pos hM]
      congr 1; simp only [r]; field_simp; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hr, abs_mul, abs_of_nonneg (hp k), abs_sub_comm (p k)]
    have := mul_le_mul_of_nonneg_right h1 (hp k)
    linarith
  have s3 := ((s1.mul_left r).add (hp1.summable.mul_left η)).add s2
  have s4 : Summable fun k => |(c.count (k + 1) : ℝ) - N k| / M :=
    s3.of_nonneg_of_le (fun k => by positivity) key
  rw [← tsum_div_const]
  refine (s4.tsum_le_tsum key s3).trans ?_
  rw [((s1.mul_left r).add (hp1.summable.mul_left η)).tsum_add s2,
    (s1.mul_left r).tsum_add (hp1.summable.mul_left η), tsum_mul_left, tsum_mul_left, hp1.tsum_eq]
  have := mul_le_mul hr2 h2 (tsum_nonneg fun k => abs_nonneg _) two_pos.le
  linarith

/-- **From a scale to the formula.** -/
theorem Scaled.holds (hρ : IsProfile ρ) (hf : Density f) (h : Scaled ρ f D A w) :
    Holds ρ f D := by
  have hw := h.first
  have hp : ∀ k, 0 ≤ w (k + 1) / w 0 := fun k => div_nonneg (h.nonneg _) hw.le
  have hpos : ∀ᶠ n in atTop, 0 < mean ρ f n 0 := by
    filter_upwards [h.pos, (h.lim 0).eventually_const_lt hw] with n h1 h2
    exact (div_pos_iff_of_pos_right h1).1 h2
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [h.int, hpos] with n h1 h2
    exact ⟨integrable_dens hρ hf h1, h2, mean_sum hρ hf h1⟩
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4 * η ≤ ε :=
    ⟨min 1 (ε / 4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ε / 4)]⟩
  -- the formula, all sizes at once
  have hrel : ∀ k, Tendsto (fun n => mean ρ f n (k + 1) / mean ρ f n 0) atTop
      (𝓝 (w (k + 1) / w 0)) := fun k => by
    refine ((h.lim (k + 1)).div (h.lim 0) hw.ne').congr' ?_
    filter_upwards [h.pos] with n hn using div_div_div_cancel_right₀ hn.ne' _ _
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - η / 4 ≤ ∑ k ∈ Finset.range K, w (k + 1) / w 0 :=
    (Tendsto.eventually_const_le (by linarith : 1 - η / 4 < 1) h.sum.tendsto_sum_nat).exists
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range K,
      |mean ρ f n (k + 1) / mean ρ f n 0 - w (k + 1) / w 0|) atTop (𝓝 0) := by
    have h1 : ∀ k ∈ Finset.range K, Tendsto (fun n =>
        |mean ρ f n (k + 1) / mean ρ f n 0 - w (k + 1) / w 0|) atTop (𝓝 0) := fun k _ => by
      have h1 := ((hrel k).sub (tendsto_const_nhds (x := w (k + 1) / w 0))).abs
      rwa [sub_self, abs_zero] at h1
    simpa using tendsto_finsetSum _ h1
  have hdet : ∀ᶠ n in atTop, HasSum (fun k => mean ρ f n (k + 1) / mean ρ f n 0) 1 ∧
      ∑' k, |mean ρ f n (k + 1) / mean ρ f n 0 - w (k + 1) / w 0| ≤ η := by
    filter_upwards [h.int, hpos, hsum.eventually_le_const (by positivity : 0 < η / 4)]
      with n h1 h2 h3
    have h4 := (mean_sum hρ hf h1).div_const (mean ρ f n 0)
    rw [div_self h2.ne'] at h4
    exact ⟨h4, (scheffe hp (fun k => div_nonneg (mean_nonneg hρ hf n _) h2.le) h.sum h4 hK
      h3).2.trans_eq (by ring)⟩
  -- the number of bins
  set δ := η * w 0 / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  refine likely_of hf (h.count δ hδ0) (h.shares η hη) ?_
  filter_upwards [h.pos, hpos, hdet, (h.lim 0).eventually (Metric.closedBall_mem_nhds _ hδ0)]
    with n hA h2 h3 h4 c h5 h6
  rw [Real.dist_eq] at h4
  have h7 : |(c.length : ℝ) / mean ρ f n 0 - 1| ≤ η := by
    have e : (c.length : ℝ) / mean ρ f n 0 - 1 =
        (((c.length : ℝ) / A n - w 0) - (mean ρ f n 0 / A n - w 0)) / (mean ρ f n 0 / A n) := by
      field_simp; ring
    have h8 : w 0 / 2 ≤ mean ρ f n 0 / A n := by
      have := (abs_le.1 h4).1
      have : δ ≤ w 0 / 4 := by rw [hδ]; gcongr; exact mul_le_of_le_one_left hw.le hη1
      linarith
    have h9 : 0 < mean ρ f n 0 / A n := (half_pos hw).trans_le h8
    rw [e, abs_div, abs_of_pos h9, div_le_iff₀ h9]
    have h10 := mul_le_mul_of_nonneg_left h8 hη.le
    refine (abs_sub _ _).trans ?_
    linarith
  exact ⟨h7.trans (by linarith),
    (total_close h2 hη1 hp h.sum h3.1 h7 h6 h3.2).trans hη2⟩

/-! ### The finite case -/

/-- **Finite integral.** The scale is `n^(2/3)`, by dominated convergence and the count law. -/
theorem finite_scaled (hρ : IsProfile ρ) (hf : Shape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) (hi : Integrable (rate f)) :
    Scaled ρ f D (fun n => (n : ℝ) ^ (2 / 3 : ℝ)) fun k => countC * mass₀ k * ∫ x, rate f x := by
  have hd := hf.density
  have hI : 0 < ∫ x, rate f x := Finite.rate_pos hf hi hs
  have hκ := countC_pos
  have hm : ∀ k, 0 ≤ mass₀ k := fun k => by
    rw [mass₀]; split_ifs; exacts [zero_le_one, borelMass_nonneg k]
  have e0 : countC * mass₀ 0 * ∫ x, rate f x = countC * ∫ x, rate f x := by simp [mass₀]
  have e1 : ∀ k, countC * mass₀ (k + 1) * (∫ x, rate f x) / (countC * mass₀ 0 * ∫ x, rate f x) =
      borelMass (k + 1) := fun k => by
    rw [e0, mass₀, ite_eq_right k.succ_ne_zero]; field_simp
  have hlaw := fun ε hε => Finite.likely (ε := ε) hf hD hi hI window_goal few_goal flat_goal
    exhaust_goal hε
  obtain ⟨C, hC, -, hle⟩ := exists_dens_le hρ
  have hn0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  refine ⟨hn0, by rw [e0]; positivity, fun k => by have := hm k; positivity,
    by simpa only [e1] using Law.borel_sum, .of_forall fun n => ?_, fun k => ?_, fun ε hε => ?_,
    fun ε hε => ?_⟩
  · exact integrableOn_univ.1 ((mild_mean hρ hd (S := univ) (integrableOn_univ.2 hi)).1 n 0)
  · have h1 : Tendsto (fun n : ℕ => ∫ x, dens ρ f n k x / (n : ℝ) ^ (2 / 3 : ℝ)) atTop
        (𝓝 (∫ x, countC * mass₀ k * rate f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => C * rate f x)
        (fun n => ((measurable_dens hρ hd n k).div_const _).aestronglyMeasurable)
        (hi.const_mul C) (fun n => .of_forall fun x => ?_) ?_
      · rw [Real.norm_of_nonneg (div_nonneg (dens_nonneg hρ hd n k x) (by positivity))]
        have h2 := rate_nonneg hd x
        exact div_le_of_le_mul₀ (by positivity) (by positivity)
          ((hle f hd n k x).trans_eq (by ring))
      · have h3 : ∀ᵐ x, x ∉ insert 0 (poles f) :=
          compl_mem_ae_iff.2 ((finite_places hf).measure_zero _)
        filter_upwards [h3] with x hx
        have hg : 0 < gap f x := by
          rw [Sparse.Ends.gap]
          exact ((finite_places hf).isClosed.notMem_iff_infDist_pos (insert_nonempty _ _)).1 hx
        rcases (hd.nonneg x).eq_or_lt with h4 | h4
        · refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
          simp [dens, rate, ← h4]
        · have h5 : Tendsto (fun n : ℕ => level f n x) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hg h4)
          have h6 := ((profile_high ρ hρ k).comp h5).const_mul (rate f x)
          rw [mul_comm (rate f x)] at h6
          refine h6.congr' ?_
          filter_upwards [hn0] with n hn
          rw [dens_eq hd]; simp only [Function.comp]; field_simp
    simpa only [mean, integral_div, integral_const_mul] using h1
  · exact Contents.likely_mono hd (hlaw ε hε) fun n c h => by rw [e0]; exact h.1
  · exact Contents.likely_mono hd (hlaw ε hε) fun n c h => by simpa only [e1] using h.2

end TameBins.Total
