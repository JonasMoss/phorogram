module

public import AlmostSure.FinalRobust
public import AlmostSure.OracleLoss
public import SharpCount.Deficit
import Mathlib.Tactic

/-! # The deficit along almost every sequence

Lemma 8 of the sharp count, for one sequence of samples and all pilots that are close along this
sequence. The number of up-crossings is at most the number of occupied bins plus ε n^{2/3}. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {τ : ℕ → ℝ}

/-- Conditions (P') and (D) for one sequence of pilots. The slope of g n differs from the slope of f
by at most a fixed small error r n and an error that is at most W n on a window of length n^{-1/3}
around each point. The error W n may be large on a small set. -/
structure PathClose (f : ℝ → ℝ) (r g : ℕ → ℝ → ℝ) : Prop where
  ac : ∀ᶠ n in atTop, AbsolutelyContinuousOnInterval (g n) 0 1
  close : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * √(sqDist (g n) f)) atTop (𝓝 0)
  slope : ∃ W : ℕ → ℝ → ℝ, (∀ n, Measurable (W n)) ∧ (∀ n x, 0 ≤ W n x) ∧
    (∀ᶠ n : ℕ in atTop, ∀ᵐ y ∂unitVol, ∀ x ∈ Icc (0:ℝ) 1, |y - x| ≤ (n:ℝ)^(-(1/3):ℝ) →
      |deriv (g n) y - deriv f y| ≤ r n y + W n x) ∧
    Tendsto (fun n => ∫ x in (0:ℝ)..1, min 1 (W n x)) atTop (𝓝 0)

/-- The density is close to itself. -/
theorem pathClose_self (h : H1Density f) : PathClose f (fun _ _ => 0) fun _ => f := by
  refine ⟨Eventually.of_forall fun _ => h.ac, ?_, fun _ _ => 0, fun _ => measurable_const,
    fun _ _ => le_rfl, Eventually.of_forall fun n => ae_of_all _ fun y x _ _ => by simp, by simp⟩
  simp [sqDist]

theorem ac_memLp {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 1) : MemLp g 2 unitVol := by
  have hc : ContinuousOn g (Icc 0 1) := by
    have := hg.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)

/-- A near fit exists only for a nonnegative tolerance. -/
theorem near_nonneg {n : ℕ} {X : Fin n → ℝ} {g : ℝ → ℝ} {B : Bins} {t : ℝ}
    (hB : PilotNear g X B t) : 0 ≤ t := by
  have := hB.2 B hB.1
  linarith

/-- The loss of the best partition is at most of order n^{-2/3}. -/
theorem budget_ae (h : H1Density f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop,
    n * oracleLoss f (first n ω) ≤ M * cube n := by
  set L := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  refine ⟨|L|+1, by positivity, ?_⟩
  filter_upwards [oracle_loss_ae h] with ω hω
  filter_upwards [hω.eventually_le_const (show L < |L|+1 by linarith [le_abs_self L])] with n hn
  rw [cube_sq] at hn
  have := mul_le_mul_of_nonneg_right hn (cube_nonneg n)
  calc (n:ℝ) * oracleLoss f (first n ω) = cube n^2 * oracleLoss f (first n ω) * cube n := by
        nth_rw 1 [← cube_pow n]; ring
    _ ≤ _ := this

/-- Near fits to a close pilot have small excess, for each sample with a bounded oracle loss. -/
theorem near_excess_path (h : H1Density f)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {r g : ℕ → ℝ → ℝ}
    (hg : PathClose f r g) {e M : ℝ} (he : 0 < e) (hM : 0 ≤ M) :
    ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, n * oracleLoss f X ≤ M * cube n → ∀ B,
      PilotNear (g n) X B (τ n) → Excess f X B e := by
  let η := e/(4*(M+1))
  have hη : 0 < η := by positivity
  let K := 2/η+4
  have hK : 0 < K := by positivity
  let ε := min 1 (e/(6*K))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : K*(3*ε) ≤ e/2 := by
    have h1 : ε ≤ e/(6*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [cube_atTop.eventually_ge_atTop 1, hτ.eventually_le_const hε, hg.ac,
    hg.close.eventually_le_const hε] with n hT hτn hac hX X hB B hN
  have h0 := near_nonneg hN
  refine ⟨hN.1, ?_⟩
  change _ ≤ _ + e*cube n
  change cube n * _ ≤ ε at hX
  rw [cube_seven] at hτn
  have hT0 := cube_nonneg n
  have h1 := hN.excess h0 (h1_memLp h) (ac_memLp hac) hη
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h3 : (cube n * √(sqDist (g n) f))^2 ≤ ε := by
    have := pow_le_pow_left₀ (by positivity) hX 2
    nlinarith
  rw [mul_pow, Real.sq_sqrt (sqDist_nonneg _ _)] at h3
  have h4 : cube n^2*τ n ≤ ε :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by norm_num)) h0).trans hτn
  have h5 : n*(2*sqDist (g n) f + τ n/2) ≤ 3*ε*cube n := by
    calc (n:ℝ)*(2*sqDist (g n) f + τ n/2)
        = cube n*(2*(cube n^2*sqDist (g n) f) + cube n^2*τ n/2) := by
          nth_rw 1 [← cube_pow n]; ring
      _ ≤ cube n*(2*ε+ε/2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hT0 hε.le]
  have h6 := mul_le_mul_of_nonneg_left h5 hK.le
  have h7 := mul_le_mul_of_nonneg_right hεK hT0
  have h8 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*η)
  have h9 : 2*η*(M*cube n) ≤ e/2*cube n := by
    have : 2*η*M ≤ e/2 := by
      simp only [η]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 2*η*(M*cube n) = 2*η*M*cube n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hT0
  have e1 : (n:ℝ)*(2*η*oracleLoss f X + (2/η+4)*(2*sqDist (g n) f + τ n/2)) =
    2*η*(n*oracleLoss f X) + K*(n*(2*sqDist (g n) f + τ n/2)) := by simp only [K]; ring
  rw [e1] at h2
  linarith

/-- Few up-crossings lie outside the good intervals G. -/
theorem thin_ae (h : H1Density f) {G : Finset (ℝ × ℝ)} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hthin : ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
      Integrable V (sampleLaw f n) ∧ (∫ X, V X ∂sampleLaw f n) ≤ ε*(1/2)*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ V X + C*e*(n:ℝ)^(2/3:ℝ)) :
    ∃ e : ℝ, 0 < e ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, ∀ B, Excess f (first n ω) B e →
      (ups (first n ω) B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ 3*ε*(n:ℝ)^(2/3:ℝ) := by
  have h1 : Mostly f (1/2) fun n X => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) + C*e*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ v + C*e*(n:ℝ)^(2/3:ℝ)) hε
      (fun n X a b hab hP B e hB => (hP B e hB).trans (by linarith)) h hthin
  have h2 : C*(ε/(C+1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨e, h3, h4⟩ := kind_ae h (Z := fun _ => (⋃ p ∈ G, Icc p.1 p.2)ᶜ) (α := -1) (β := 0)
    (σ := 1) (s := 2*ε) (fun _ => (Finset.measurableSet_biUnion _ fun _ _ =>
      measurableSet_Icc).compl) le_rfl le_rfl (by norm_num) (show 0 < ε/(C+1) by positivity)
    (h1.transfer le_rfl (Eventually.of_forall fun n X hX B hB => by
      rw [one_mul, kindUps_ups]
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
      linarith [hX B _ hB])) hε
  refine ⟨e, h3, ?_⟩
  filter_upwards [h4] with ω h4
  filter_upwards [h4] with n h4 B hB
  have := h4 B hB
  rw [one_mul, kindUps_ups] at this
  linarith

end OracleCount.AlmostSure
