import LocalMinimax.Main
import Information.Positive
import BrownianRange.UpperNumber

/-! # The constant C does not hold uniformly near f, for any estimator

* `local_minimax`: the lower bound 0.34 ∫ (f|f'|)^(2/3) for every estimator and every large n.
* `local_minimax_liminf`: the same as a limit inferior of the worst case.
* `above_oracle`: the bound is more than 1.04 times C ∫ (f|f'|)^(2/3), as C < 0.32509. -/

open Set MeasureTheory Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.LocalMinimax
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

theorem near_self (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : ∫ x in (0:ℝ)..1, f x = 1) {r : ℝ} (hr : 0 ≤ r) : Near f r f := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  exact ⟨CLT.h1_of_lip hpos hK hmass, hpos, fun x _ => by simpa using hr, fun _ _ _ h => h,
    fun _ _ _ h => h⟩

/-- **A local minimax bound.** Let f be a positive density on [0,1] with a continuous derivative. There is
C > 0 such that for all large n and every estimator, a measurable function of the sample and the place,
some density g near f has n^(2/3) E ∫ (est - g)² ≥ 0.34 ∫ (f|f'|)^(2/3). Here g is in H¹[0,1], positive,
within C n^(-1/3) of f, and monotone on each interval where f is, in the same direction. How large n must
be does not depend on the estimator. -/
theorem local_minimax (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : ∫ x in (0:ℝ)..1, f x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ g, Near f (C * (n:ℝ)^(-(1/3):ℝ)) g ∧
        ENNReal.ofReal (0.34 * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≤
          ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk est g := by
  set J := ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (hpos x hx).le (abs_nonneg _)) _
  rcases hJ0.eq_or_lt with h0 | h0
  · refine ⟨1, one_pos, Eventually.of_forall fun n est _ => ⟨f, near_self hf hpos hmass (by positivity),
      ?_⟩⟩
    rw [← h0]; simp
  obtain ⟨C, hC, h⟩ := minimax_pos hf hpos hmass h0
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h hn est hest
  obtain ⟨g, h1, h2⟩ := h est hest
  refine ⟨g, h1, ?_⟩
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 zero_le)
  rw [← ENNReal.ofReal_mul (by positivity), ← hJ, ← mul_assoc, ← Real.rpow_add hn0]
  norm_num

/-- The same for the limit inferior of the worst case near f. -/
theorem local_minimax_liminf (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : ∫ x in (0:ℝ)..1, f x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ est : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ, (∀ n, Measurable (uncurry (est n))) →
      ENNReal.ofReal (0.34 * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≤
        liminf (fun n : ℕ => ⨆ (g : ℝ → ℝ) (_ : Near f (C * (n:ℝ)^(-(1/3):ℝ)) g),
          ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk (est n) g) atTop := by
  obtain ⟨C, hC, h⟩ := local_minimax hf hpos hmass
  refine ⟨C, hC, fun est hest => le_liminf_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [h] with n h
  obtain ⟨g, h1, h2⟩ := h (est n) (hest n)
  exact h2.trans (le_iSup₂ (f := fun g _ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk (est n) g) g h1)

/-- **The constant C cannot hold uniformly near f.** If f is not uniform, then for all large n every
estimator has near f a density at which its scaled risk is more than 1.04 times C ∫ (f|f'|)^(2/3). -/
theorem above_oracle (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : ∫ x in (0:ℝ)..1, f x = 1) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ g, Near f (C * (n:ℝ)^(-(1/3):ℝ)) g ∧
        ENNReal.ofReal (1.04 * (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) <
          ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk est g := by
  have hJ := Information.J_pos (near_self hf hpos hmass zero_le_one).h1 hne
  obtain ⟨C, hC, h⟩ := local_minimax hf hpos hmass
  refine ⟨C, hC, h.mono fun n h est hest => ?_⟩
  obtain ⟨g, h1, h2⟩ := h est hest
  refine ⟨g, h1, lt_of_lt_of_le ?_ h2⟩
  have := BrownianRange.sharpC_lt
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  nlinarith

end OracleCount.LocalMinimax
