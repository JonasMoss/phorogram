module

public import Rigid.Interface
public import CountClt.PiecesCrit
public import Count.Condition
import Mathlib.Tactic

/-!
# Shared knots: the density and the law

A strictly monotone smooth density is steep somewhere in each interval (`exists_steep`). The law of
the sample in `FreeCuts` is the one of `CountClt`, and an event of the Poisson model costs a factor
of order √n, without any measurability.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts
open OracleCount (densLaw iidLaw draw poissonSample Batch iid_transfer)
open OracleCount.CLT (deriv_between UpOn SteepOn KinkedAt)

variable {f f' f'' : ℝ → ℝ} {l r : ℝ}

/-! ### The density -/

theorem Smooth2.cont_deriv (h : Smooth2 f f' f'') : ContinuousOn f' (Icc 0 1) :=
  fun x hx => (h.two x hx).continuousWithinAt

theorem Smooth2.lip (h : Smooth2 f f' f'') :
    ∃ S : ℝ, 0 < S ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S * (y - x) := by
  obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image h.cont_deriv.abs
  have hS' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |f' t| ≤ S := hS (mem_image_of_mem _ ht)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS' 0 (by simp))
  refine ⟨S + 1, by linarith, fun x y hx hxy hy => ?_⟩
  have := deriv_between hx hxy hy h.one h.cont_deriv (continuous_const (y := -S))
    (continuous_const (y := S)) fun t ht => abs_le.1 (hS' t ⟨hx.trans ht.1, ht.2.trans hy⟩)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at this
  exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

/-- A strictly monotone density has a place with `f' ≠ 0` in each interval. -/
theorem exists_deriv_ne (h : Smooth2 f f' f'') (hm : Monotonic f) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) : ∃ x ∈ Ioo l r, f' x ≠ 0 := by
  by_contra! h0
  have h1 : (2 * l + r) / 3 < (l + 2 * r) / 3 := by linarith
  have h2 := deriv_between (x := (2 * l + r) / 3) (y := (l + 2 * r) / 3) (by linarith) h1.le
    (by linarith) h.one h.cont_deriv (continuous_const (y := 0)) (continuous_const (y := 0))
    fun t ht => by
      have := h0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨this.ge, this.le⟩
  simp only [intervalIntegral.integral_const, smul_zero] at h2
  have m1 : (2 * l + r) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m2 : (l + 2 * r) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rcases hm with hm | hm
  · linarith [hm m1 m2 h1]
  · linarith [hm m1 m2 h1]

/-- Steep near a place with `f' > 0`. -/
theorem upOn_of_deriv {g g' : ℝ → ℝ} {c d D : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Icc 0 1) x)
    (h2 : ContinuousOn g' (Icc 0 1)) (hD : 0 < D) (h : ∀ t ∈ Icc c d, |g' t - D| ≤ D / 2) :
    UpOn (max 1 (max (2 / D) (2 * D))) g c d := by
  intro x y hx hxy hy
  set Λ := max 1 (max (2 / D) (2 * D))
  have a1 : 2 / D ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have a2 : 2 * D ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  have a3 : 0 < Λ := one_pos.trans_le (le_max_left _ _)
  have a4 : 1 / Λ ≤ D / 2 := by
    rw [div_le_iff₀ a3]; rw [div_le_iff₀ hD] at a1; linarith
  have := deriv_between (hc.trans hx) hxy (hy.trans hd) h1 h2 (continuous_const (y := 1 / Λ))
    (continuous_const (y := Λ)) fun t ht => by
      have := abs_le.1 (h t ⟨hx.trans ht.1, ht.2.trans hy⟩)
      constructor <;> linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at this
  exact ⟨by rw [div_eq_mul_one_div]; exact this.1, by linarith [this.2]⟩

/-- Bins that meet the middle of a steep interval have a steep part. -/
theorem kinkedAt_of_steep {g : ℝ → ℝ} {x ε Λ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : SteepOn Λ g (x - ε) (x + ε)) : KinkedAt g (ε / 2) Λ (Icc (x - ε / 2) (x + ε / 2)) := by
  rintro l r hl hlr hr ⟨p, hp, h1, h2⟩
  refine ⟨max l (x - ε), min r (x + ε), le_max_left _ _, min_le_left _ _, ?_,
    h.sub (le_max_right _ _) (min_le_right _ _)⟩
  have a1 : p + ε / 2 * (r - p) ≤ min r (x + ε) := by
    refine le_min ?_ ?_
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ 1 - ε / 2)]
    · nlinarith [hp.2, mul_nonneg hε.le (by linarith : 0 ≤ 1 - (r - p))]
  have a2 : max l (x - ε) ≤ p - ε / 2 * (p - l) := by
    refine max_le ?_ ?_
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 1 - ε / 2)]
    · nlinarith [hp.1, mul_nonneg hε.le (by linarith : 0 ≤ 1 - (p - l))]
  linarith

/-- Near a place with `f' ≠ 0` there is a steep interval. -/
theorem exists_steep_near {x : ℝ} (h : Smooth2 f f' f'') (hl : 0 ≤ l) (hx : x ∈ Ioo l r)
    (hr : r ≤ 1) (h0 : f' x ≠ 0) : ∃ u v κ Λ : ℝ, l ≤ u ∧ u < v ∧ v ≤ r ∧ 0 < κ ∧ 1 ≤ Λ ∧
      KinkedAt f κ Λ (Icc u v) := by
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds (hl.trans_lt hx.1) (hx.2.trans_le hr)
  have hc : ContinuousAt f' x := h.cont_deriv.continuousAt hI
  have hD : 0 < |f' x| := abs_pos.2 h0
  have h1 : ∀ᶠ t in 𝓝 x, |f' t - f' x| ≤ |f' x| / 2 ∧ t ∈ Ioo l r :=
    ((Metric.tendsto_nhds.1 hc _ (half_pos hD)).mono fun t ht => le_of_lt ht).and
      (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc] at h2
  have e1 := (h2 (left_mem_Icc.2 (by linarith : x - ε ≤ x + ε))).2.1
  have e2 := (h2 (right_mem_Icc.2 (by linarith : x - ε ≤ x + ε))).2.2
  refine ⟨x - ε / 2, x + ε / 2, ε / 2, max 1 (max (2 / |f' x|) (2 * |f' x|)), by linarith,
    by linarith, by linarith, by positivity, le_max_left _ _,
    kinkedAt_of_steep hε (by linarith) ?_⟩
  rcases h0.lt_or_gt with h3 | h3
  · refine .inr (upOn_of_deriv (g' := fun x => -f' x) (by linarith) (by linarith)
      (fun x hx => (h.one x hx).neg) h.cont_deriv.neg hD fun t ht => ?_)
    have := (h2 ht).1
    rw [abs_of_neg h3] at this ⊢
    rwa [← abs_neg, show -(-f' t - -f' x) = f' t - f' x by ring]
  · refine .inl (upOn_of_deriv (by linarith) (by linarith) h.one h.cont_deriv hD fun t ht => ?_)
    have := (h2 ht).1
    rw [abs_of_pos h3] at this ⊢; exact this

/-- **A strictly monotone density is steep somewhere in each interval.** -/
theorem exists_steep (h : Smooth2 f f' f'') (hm : Monotonic f) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) : ∃ u v κ Λ : ℝ, l ≤ u ∧ u < v ∧ v ≤ r ∧ 0 < κ ∧ 1 ≤ Λ ∧
      KinkedAt f κ Λ (Icc u v) := by
  obtain ⟨x, hx, h0⟩ := exists_deriv_ne h hm hl hlr hr
  exact exists_steep_near h hl hx hr h0

/-! ### The law -/

/-- The two laws of the sample agree. -/
theorem sampleLaw_eq (hf : IsDensity f) (n : ℕ) : sampleLaw f n = iidLaw (densLaw f) n := by
  have h : volume.withDensity (fun x => ENNReal.ofReal (f x)) = densLaw f := by
    rw [densLaw, ← withDensity_indicator measurableSet_Ioc]
    refine withDensity_congr_ae ?_
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with x hx
    by_cases h1 : x ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem h1]
    · rw [indicator_of_notMem h1, hf.outside x fun h2 => h1 ⟨h2.1.lt_of_ne' hx, h2.2⟩,
        ENNReal.ofReal_zero]
  rw [sampleLaw, iidLaw, h]

/-- **From the Poisson model to a fixed sample size, for all sets.** The probabilities are outer
measures. -/
theorem outer_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ n : ℕ, 0 < n → ∀ E : Set Batch,
      (iidLaw μ n).real (draw n ⁻¹' E) ≤ C * √n * (poissonSample μ n).real E := by
  obtain ⟨C, hC, h⟩ := iid_transfer μ
  refine ⟨C, hC, fun n hn E => ?_⟩
  refine (measureReal_mono (preimage_mono (subset_toMeasurable (poissonSample μ n) E))).trans ?_
  refine ((h n hn).1 _ (measurableSet_toMeasurable _ _)).trans_eq ?_
  rw [measureReal_def, measureReal_def, measure_toMeasurable]

end Rigid
