module

public import SampleMenu.Bins

/-! # The cost of a few bins of ordinary length

`few_bins`: the total cost bound of any selection of bins from a fixed list is at most a constant
times their number, plus one random variable for all selections. Its mean is small if the constants
A and R are large. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ}

/-- The part of g² above R². -/
def tail (g : ℝ → ℝ) (R x : ℝ) : ℝ := max (g x ^ 2 - R^2) 0

theorem tail_nonneg (g : ℝ → ℝ) (R x : ℝ) : 0 ≤ tail g R x := le_max_right _ _

theorem tail_le (g : ℝ → ℝ) (R x : ℝ) : tail g R x ≤ g x ^ 2 :=
  max_le (by linarith [sq_nonneg R]) (sq_nonneg _)

theorem le_tail (g : ℝ → ℝ) (R x : ℝ) : g x ^ 2 ≤ R^2 + tail g R x := by
  have := le_max_left (g x ^ 2 - R^2) 0
  unfold tail; linarith

theorem tail_int (hD : Dens f g) (R a b : ℝ) : IntervalIntegrable (tail g R) volume a b := by
  refine (hD.sq a b).mono_fun ?_ (ae_of_all _ fun x => ?_)
  · have h1 := (hD.sq a b).aestronglyMeasurable_restrict_uIoc.aemeasurable
    exact ((h1.sub_const _).max aemeasurable_const).aestronglyMeasurable
  · dsimp only
    rw [Real.norm_of_nonneg (tail_nonneg _ _ _), Real.norm_of_nonneg (sq_nonneg _)]
    exact tail_le _ _ _

/-- The integral of the tail tends to zero. -/
theorem tail_tendsto (hD : Dens f g) :
    Tendsto (fun R : ℕ => ∫ x in (0:ℝ)..1, tail g R x) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := fun R : ℕ => tail g R) (f := fun _ => 0) (l := atTop)
    (fun x => g x ^ 2)
    (Eventually.of_forall fun R => (tail_int hD R 0 1).aestronglyMeasurable_restrict_uIoc)
    (Eventually.of_forall fun R => ae_of_all _ fun x _ => by
      rw [Real.norm_of_nonneg (tail_nonneg _ _ _)]; exact tail_le _ _ _) (hD.sq 0 1)
    (ae_of_all _ fun x _ => ?_)
  · simpa using h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |g x|] with R hR
    refine (max_eq_right ?_).symm
    rw [← sq_abs (g x)]
    linarith [pow_le_pow_left₀ (abs_nonneg (g x)) hR 2]

/-- Windows that reach over at most four cells cover every point at most four times. -/
theorem overlap {e : ℝ → ℝ} (he : ∀ x, 0 ≤ e x) (hi : ∀ a b, IntervalIntegrable e volume a b)
    {L : ℕ} (hL : 0 < L) {x y : ℕ → ℝ} (h : ∀ i < L, (i:ℝ)/L ≤ x i ∧ x i ≤ y i ∧
      y i ≤ min 1 (((i:ℝ)+4)/L)) :
    ∑ i ∈ Finset.range L, ∫ t in x i..y i, e t ≤ 4 * ∫ t in (0:ℝ)..1, e t := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let F (i : ℕ) : ℝ := ∫ t in (0:ℝ)..min 1 ((i:ℝ)/L), e t
  have h0 (i : ℕ) : 0 ≤ min 1 ((i:ℝ)/L) := le_min zero_le_one (by positivity)
  have hF0 (i : ℕ) : 0 ≤ F i := intervalIntegral.integral_nonneg_of_forall (h0 i) he
  have hF1 (i : ℕ) : F i ≤ ∫ t in (0:ℝ)..1, e t :=
    intervalIntegral.integral_mono_interval le_rfl (h0 i) (min_le_left _ _)
      (ae_of_all _ he) (hi 0 1)
  have h1 : ∀ i ∈ Finset.range L, ∫ t in x i..y i, e t ≤ ∑ k ∈ Finset.range 4,
      (F (i+1+k) - F (i+k)) := fun i hiL => by
    have hiL' := Finset.mem_range.1 hiL
    obtain ⟨a, b, c⟩ := h i hiL'
    have h2 : min 1 ((i:ℝ)/L) = (i:ℝ)/L :=
      min_eq_right ((div_le_one hL').2 (by exact_mod_cast hiL'.le))
    have h3 : F (i+4) - F i = ∫ t in ((i:ℝ)/L)..min 1 (((i:ℝ)+4)/L), e t := by
      simp only [F, h2]
      push_cast
      exact intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
    have h4 : ∑ k ∈ Finset.range 4, (F (i+1+k) - F (i+k)) = F (i+4) - F i := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      have e1 : i+1+0 = i+1 := rfl
      have e2 : i+1+1 = i+2 := rfl
      have e3 : i+1+2 = i+3 := by omega
      have e4 : i+1+3 = i+4 := by omega
      rw [e2, e3, e4, e1, add_zero]; ring
    rw [h4, h3]
    exact intervalIntegral.integral_mono_interval a b c (ae_of_all _ he) (hi _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h5 (k : ℕ) : ∑ i ∈ Finset.range L, (F (i+1+k) - F (i+k)) ≤ ∫ t in (0:ℝ)..1, e t := by
    rw [Finset.sum_range_sub fun i => F (i+k)]
    linarith [hF1 (L+k), hF0 (0+k)]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => h5 k).trans_eq ?_
  simp

theorem few_bins (hD : Dens f g) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (n L : ℕ) (w A R : ℝ) (x : ℕ → ℝ), 2 ≤ n →
    0 < w → 1 ≤ n * w → supBd g * (8*w) ≤ 1/2 → 0 < L →
    (∀ i < L, (i:ℝ)/L ≤ x i ∧ x i ≤ 1 ∧ x i + 8*w ≤ ((i:ℝ)+4)/L) → 0 < A →
    ∃ χ : ℕ → (Fin n → ℝ) → ℝ, (∀ i X, 0 ≤ χ i X) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i < L, BinBd f g n w (x i) (χ i X) X) ∧
      (∀ i, Integrable (χ i) (iidLaw (densLaw f) n) ∧
        Integrable (fun X => χ i X ^ 2) (iidLaw (densLaw f) n) ∧
        ∫ X, χ i X ^ 2 ∂iidLaw (densLaw f) n ≤ M) ∧
      ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧ Integrable Z (iidLaw (densLaw f) n) ∧
        ∫ X, Z X ∂iidLaw (densLaw f) n ≤
          M * L / A + n * (8*w)^2 * (4 * ∫ t in (0:ℝ)..1, tail g R t) ∧
        ∀ X, ∀ T ⊆ Finset.range L, ∑ i ∈ T, (χ i X + winBias g n w (x i)) ≤
          T.card * (A + n * (8*w)^3 * R^2) + Z X := by
  obtain ⟨M₀, hM₀, h⟩ := bin_window
  have hS := supBd_pos g
  refine ⟨M₀ * (8 * supBd g + 1)^2, by nlinarith, ?_⟩
  intro n L w A R x hn hw hnw hSw hL hx hA
  set M := M₀ * (8 * supBd g + 1)^2
  have hM : 0 ≤ M := by positivity
  have := hD.prob
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hex (i : ℕ) : ∃ χ : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ χ X) ∧ Integrable χ (iidLaw (densLaw f) n) ∧
      Integrable (fun X => χ X ^ 2) (iidLaw (densLaw f) n) ∧
      ∫ X, χ X ^ 2 ∂iidLaw (densLaw f) n ≤ M ∧
      (i < L → ∀ᵐ X ∂iidLaw (densLaw f) n, BinBd f g n w (x i) (χ X) X) := by
    by_cases hi : i < L
    · obtain ⟨a, b, -⟩ := hx i hi
      obtain ⟨χ, a1, a2, a3, a4, -, a6⟩ := h f g hD n w (x i) hn hw hnw hSw
        ⟨le_trans (by positivity) a, b⟩
      exact ⟨χ, a1, a2, a3, a4, fun _ => a6⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp, by simpa using hM, fun h => absurd h hi⟩
  choose χ h0 h1 h2 h3 h4 using hex
  let T₀ : ℝ := n * (8*w)^2 * ∑ i ∈ Finset.range L, ∫ t in x i..winEnd w (x i), tail g R t
  have hend (i : ℕ) (hi : i < L) : x i ≤ winEnd w (x i) := le_min (hx i hi).2.1 (by linarith)
  have ht0 (i : ℕ) (hi : i < L) : 0 ≤ ∫ t in x i..winEnd w (x i), tail g R t :=
    intervalIntegral.integral_nonneg_of_forall (hend i hi) fun _ => tail_nonneg _ _ _
  have hT₀ : 0 ≤ T₀ := mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi =>
    ht0 i (Finset.mem_range.1 hi))
  have hi2 : Integrable (fun X => ∑ i ∈ Finset.range L, χ i X ^ 2 / A) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i _ => (h2 i).div_const _
  refine ⟨χ, h0, ?_, fun i => ⟨h1 i, h2 i, h3 i⟩,
    fun X => ∑ i ∈ Finset.range L, χ i X ^ 2 / A + T₀, fun X => ?_, hi2.add (integrable_const _),
    ?_, fun X T hT => ?_⟩
  · refine ae_all_iff.2 fun i => ?_
    by_cases hi : i < L
    · filter_upwards [h4 i hi] with X hX _ using hX
    · exact ae_of_all _ fun X h => absurd h hi
  · exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity) hT₀
  · have e := integral_add hi2 (integrable_const (μ := iidLaw (densLaw f) n) T₀)
    rw [integral_const, probReal_univ, one_smul] at e
    refine e.trans_le (add_le_add ?_ ?_)
    · rw [integral_finsetSum _ fun i _ => (h2 i).div_const _]
      refine (Finset.sum_le_card_nsmul _ _ (M/A) fun i _ => ?_).trans_eq ?_
      · rw [integral_div]; exact div_le_div_of_nonneg_right (h3 i) hA.le
      · rw [Finset.card_range, nsmul_eq_mul]; ring
    · refine mul_le_mul_of_nonneg_left (overlap (tail_nonneg g R) (tail_int hD R) hL
        fun i hi => ⟨(hx i hi).1, hend i hi, le_min (min_le_left _ _) ?_⟩) (by positivity)
      exact (min_le_right _ _).trans (hx i hi).2.2
  · have h5 : ∀ i ∈ T, χ i X + winBias g n w (x i) ≤ (A + n * (8*w)^3 * R^2) +
        (χ i X ^ 2 / A + n * (8*w)^2 * ∫ t in x i..winEnd w (x i), tail g R t) := fun i hi => by
      have hi' := Finset.mem_range.1 (hT hi)
      have h6 : χ i X ≤ A + χ i X ^ 2 / A := by
        have e : A + χ i X ^ 2 / A - χ i X = ((χ i X - A/2)^2 + 3*A^2/4)/A := by field_simp; ring
        have : 0 ≤ ((χ i X - A/2)^2 + 3*A^2/4)/A := by positivity
        linarith
      have h7 : ∫ t in x i..winEnd w (x i), g t ^ 2 ≤
          8*w*R^2 + ∫ t in x i..winEnd w (x i), tail g R t := by
        have h8 : winEnd w (x i) - x i ≤ 8*w := by
          have : winEnd w (x i) ≤ x i + 8*w := min_le_right _ _
          linarith
        have h9 := intervalIntegral.integral_mono_on (hend i hi') (hD.sq _ _)
          (intervalIntegrable_const.add (tail_int hD R _ _)) fun t _ => le_tail g R t
        rw [intervalIntegral.integral_add intervalIntegrable_const (tail_int hD R _ _),
          intervalIntegral.integral_const, smul_eq_mul] at h9
        exact h9.trans (add_le_add (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)) le_rfl)
      have h10 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ (n:ℝ) * (8*w)^2)
      rw [winBias]
      linarith
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    refine add_le_add le_rfl (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · exact Finset.sum_le_sum_of_subset_of_nonneg hT fun i _ _ => by positivity
    · exact Finset.sum_le_sum_of_subset_of_nonneg hT fun i hi _ => ht0 i (Finset.mem_range.1 hi)

end OracleCount.SampleMenu
