module

public import TameBins.LongEvents
public import TameBins.LongFits
import Mathlib.Tactic

/-!
# No long bins

`cone_tail` adds up the scales `2^j v₀` of the expected count: the probability that the square of a
count error exceeds `κ` times the expected count, or `κ v₀` if this is larger, is at most
`C (1 + log⁺ (n/v₀)) exp (-c κ)`. This event at the two outer quarters of a stretch is the exceptional
event in `noLongBin`, and `Calm.short` is the deterministic part.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Long
open Profile.Tails.Cut (dev pop dist dist_mono pop_nonneg)

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {t v κ v₀ : ℝ}

theorem pop_le (f : ℝ → ℝ) (n : ℕ) (v t : ℝ) : pop f n v t ≤ n := by
  have h (x : ℝ) : 0 ≤ dist f x ∧ dist f x ≤ 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  refine mul_le_of_le_one_right n.cast_nonneg (abs_le.2 ⟨?_, ?_⟩) <;> linarith [(h v).1, (h v).2,
    (h t).1, (h t).2]

/-- **All scales at once.** -/
theorem cone_tail : ∃ C : ℝ, 0 < C ∧ ∀ f, Density f → ∀ v v₀ κ : ℝ, 0 < κ → κ ≤ v₀ → ∀ n : ℕ,
    samples f n {X | ¬CalmAt f X κ v₀ v} ≤
      ENNReal.ofReal (C * (1 + Real.posLog (n / v₀)) * Real.exp (-(κ / 512))) := by
  obtain ⟨C, hC, h⟩ := dev_tail
  refine ⟨2 * C, by positivity, fun f hf v v₀ κ hκ hκv n => ?_⟩
  have hv : 0 < v₀ := hκ.trans_le hκv
  set L := Real.posLog (n / v₀)
  have hL : 0 ≤ L := Real.posLog_nonneg
  set J := ⌊2 * L⌋₊
  set E : ℕ → Set (Fin n → ℝ) := fun j =>
    {X | ∃ t, pop f n v t ≤ 2 ^ (j + 1) * v₀ ∧ √(κ * (2 ^ j * v₀)) ≤ |dev f X v t|}
  have hE (j : ℕ) : samples f n (E j) ≤ ENNReal.ofReal (C * Real.exp (-(κ / 512))) := by
    refine (h f hf v _ _ (by positivity) (by positivity) n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le))
    have h1 : κ / 2 ≤ rateOf (2 ^ (j + 1) * v₀) √(κ * (2 ^ j * v₀)) := by
      refine le_min ?_ ?_
      · rw [Real.sq_sqrt (by positivity), pow_succ]
        exact le_of_eq (by field_simp)
      · refine Real.le_sqrt_of_sq_le ?_
        have : v₀ ≤ 2 ^ j * v₀ := le_mul_of_one_le_left hv.le (one_le_pow₀ one_le_two)
        nlinarith
    linarith
  have hsub : {X : Fin n → ℝ | ¬CalmAt f X κ v₀ v} ⊆ ⋃ j ∈ Finset.range (J + 1), E j := by
    intro X hX
    unfold CalmAt at hX
    simp only [mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨t, ht⟩ := hX
    set M := max v₀ (pop f n v t)
    have h1 : 1 ≤ M / v₀ := (one_le_div hv).2 (le_max_left _ _)
    obtain ⟨j, h2, h3⟩ := exists_nat_pow_near h1 one_lt_two
    rw [le_div_iff₀ hv] at h2
    rw [div_lt_iff₀ hv] at h3
    have h4 : j ≤ J := by
      refine Nat.le_floor ?_
      have h5 : (2:ℝ) ^ j ≤ max 1 (n / v₀) := by
        rw [← div_self hv.ne', max_div_div_right hv.le, le_div_iff₀ hv]
        exact h2.trans (max_le_max le_rfl (pop_le f n v t))
      have h6 : Real.log (2 ^ j) ≤ L := by
        rcases le_max_iff.1 h5 with h7 | h7
        · exact (Real.log_nonpos (by positivity) h7).trans hL
        · exact (Real.log_le_log (by positivity) h7).trans (le_max_right _ _)
      rw [Real.log_pow] at h6
      nlinarith [Real.log_two_gt_d9, j.cast_nonneg (α := ℝ)]
    refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), t, (le_max_right _ _).trans h3.le, ?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left h2 hκ.le).trans ht.le)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun j _ => hE j).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (J : ℝ) ≤ 2 * L := Nat.floor_le (by positivity)
  push_cast
  calc ((J:ℝ) + 1) * (C * Real.exp (-(κ / 512))) ≤ (2 * L + 2) * (C * Real.exp (-(κ / 512))) := by
        gcongr; linarith
    _ = _ := by ring

/-- The condition holds if it holds at all rational places. -/
theorem calmAt_iff (hf : Density f) :
    CalmAt f X κ v₀ v ↔ ∀ q : ℚ, dev f X v q ^ 2 ≤ κ * max v₀ (pop f n v q) := by
  refine ⟨fun h q => h q, fun h t => ?_⟩
  have hc := dist_cont hf
  have l1 : Tendsto (fun s => (((FreeCuts.below X t : ℝ) - n * dist f s) -
      (FreeCuts.below X v - n * dist f v)) ^ 2) (𝓝[<] t) (𝓝 (dev f X v t ^ 2)) := by
    unfold dev
    exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun s => κ * max v₀ (pop f n v s)) (𝓝[<] t)
      (𝓝 (κ * max v₀ (pop f n v t))) := by
    unfold pop
    exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto_of_frequently l1 l2 ?_
  have l3 : ∀ᶠ s in 𝓝[<] t, FreeCuts.below X s = FreeCuts.below X t := by
    have h : ∀ᶠ s in 𝓝[<] t, ∀ i, X i < t → X i < s := eventually_all.2 fun i => by
      by_cases hi : X i < t
      · filter_upwards [Ioo_mem_nhdsLT hi] with r hr _ using hr.1
      · exact .of_forall fun _ h => (hi h).elim
    filter_upwards [h, self_mem_nhdsWithin] with s hs hst
    exact le_antisymm (FreeCuts.below_mono X (le_of_lt hst)) (Finset.card_le_card fun i => by
      simpa using hs i)
  have l4 : ∃ᶠ s in 𝓝[<] t, ∃ q : ℚ, (q : ℝ) = s := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show a < t from ha)
    exact ⟨q, hs ⟨h1, h2⟩, q, rfl⟩
  refine (l4.and_eventually l3).mono ?_
  rintro _ ⟨⟨q, rfl⟩, h1⟩
  have := h q
  unfold dev at this
  rwa [h1] at this

theorem measurableSet_calmAt (hf : Density f) :
    MeasurableSet {X : Fin n → ℝ | CalmAt f X κ v₀ v} := by
  have e : {X : Fin n → ℝ | CalmAt f X κ v₀ v} =
      ⋂ q : ℚ, {X | dev f X v q ^ 2 ≤ κ * max v₀ (pop f n v q)} := by
    ext X; simp only [mem_iInter, mem_ofPred_eq]; exact calmAt_iff hf
  rw [e]
  refine .iInter fun q => measurableSet_le ?_ measurable_const
  have m (t : ℝ) : Measurable fun X : Fin n → ℝ => (FreeCuts.below X t : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (FreeCuts.measurable_below t)
  unfold dev
  exact (((m _).sub_const _).sub ((m _).sub_const _)).pow_const 2

/-- **No long bins**: Lemma 3 of `oracle/notes/tame-variance-soft.md` for exactly `n` observations,
for any density and any `n`. -/
theorem noLongBin : NoLongBin := by
  obtain ⟨C, hC, h⟩ := cone_tail
  refine ⟨4 * C + 1, 1 / (512 * 3072), by positivity, by norm_num, fun f α β φ s hf hs n => ?_⟩
  have := hf.prob_samples n
  have hφ : 0 < φ := (mul_pos hs.slope_pos (sub_pos.2 hs.lt)).trans_le (hs.top_pos hf)
  have hE : 0 < β - α := sub_pos.2 hs.lt
  have hs0 := hs.slope_pos
  set L := Real.posLog (1 / (φ * (β - α)))
  have hL : 0 ≤ L := Real.posLog_nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨univ, .univ, ?_, fun X hX => (hX (mem_univ _)).elim⟩
    rw [measure_univ, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [cube, Nat.cast_zero, zero_mul, zero_div, mul_zero, neg_zero, Real.exp_zero, mul_one]
    nlinarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set e := (β - α) / 4 with he
  have he0 : 0 < e := by positivity
  set κ := (n:ℝ) * (s ^ 2 * e ^ 3 / (48 * φ))
  set v₀ := (n:ℝ) * (2 * φ * e)
  have hκ : 0 < κ := by positivity
  have hκv : κ ≤ v₀ := by
    refine mul_le_mul_of_nonneg_left ?_ hn'.le
    rw [div_le_iff₀ (by positivity)]
    have h1 : s * e ≤ φ := by
      have := hs.top_pos hf
      nlinarith
    have h2 : (s * e) ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 he0.le, mul_pos he0 (pow_pos hφ 2)]
  have eκ : κ / 512 = 1 / (512 * 3072) * cube n α β φ s := by
    simp only [κ, he, cube]; field_simp; norm_num
  have eL : Real.posLog (n / v₀) ≤ 1 + L := by
    have h1 : n / v₀ = 2 * (1 / (φ * (β - α))) := by simp only [v₀, he]; field_simp; norm_num
    rw [h1]
    refine Real.posLog_mul.trans (add_le_add_left ?_ _)
    rw [Real.posLog_eq_log (by norm_num)]
    linarith [Real.log_two_lt_d9]
  refine ⟨{X | CalmAt f X κ v₀ (cut α β 1)}ᶜ ∪ {X | CalmAt f X κ v₀ (cut α β 3)}ᶜ,
    (measurableSet_calmAt hf).compl.union (measurableSet_calmAt hf).compl, ?_, fun X hX => ?_⟩
  · have h1 (v : ℝ) : samples f n {X | CalmAt f X κ v₀ v}ᶜ ≤ ENNReal.ofReal
        (2 * C * (1 + L) * Real.exp (-(1 / (512 * 3072) * cube n α β φ s))) := by
      refine (h f hf v v₀ κ hκ hκv n).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [eκ]
      gcongr ?_ * _
      nlinarith
    refine (measure_union_le _ _).trans ((add_le_add (h1 _) (h1 _)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_pos (show 0 < 1 + L by linarith)
      (Real.exp_pos (-(1 / (512 * 3072) * cube n α β φ s)))
    nlinarith
  · simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hX
    refine Calm.short (fun k hk => ?_) hs hf hn
    rcases hk with rfl | rfl
    · exact hX.1
    · exact hX.2

end TameBins.Long
