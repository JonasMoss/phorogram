module

public import TameBins.GapSlow
public import TameBins.EdgeOuterZone
public import TameBins.ArmPlainCell
import TameBins.ZoneCuts
import TameBins.EnvelopeZone
import Mathlib.Tactic

/-!
# One shell of a critical arm

On the shell `[T,2T]` of an arm where `f` is `Slow`, two best histograms with knots of the arm on both
sides have nearly the same number of bins. The error is at most `B √λ` in `L²`, with `λ = n T f(T)` and
an absolute constant `B` (`shell`). If the shell has many units, this is `zone_agree`. If not, `λ` is
bounded, and we count the observations.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open Gap hiding inside Rest
open FreeCuts (Knot)
open Rest (inside)
open Zone (IsZone unit units)
open Zone.Parts (Err obs)
open Edge (Slow lam)

variable {f : ℝ → ℝ} {n : ℕ} {D I V : Set ℝ} {a b T : ℝ}

/-- In `[a,b]` the numbers of bins of all best histograms with knots of the arm on both sides are
close, with an error of size `r`. The error also counts the bins that go over an end of `[a,b]`. -/
def SidedNear (f : ℝ → ℝ) (D I : Set ℝ) (n : ℕ) (r a b : ℝ) : Prop :=
  ∃ E : (Fin n → ℝ) → ℝ, Err (samples f n) E r ∧ ∀ᵐ X ∂samples f n, ∀ t t',
    IsBest f D X t → Sided I D a b X t → IsBest f D X t' → Sided I D a b X t' →
      |(inside (Icc a b) t : ℝ) - inside (Icc a b) t'| +
        2 * ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ E X

/-- The number of observations. -/
theorem obs_err (hf : Density f) (hV : MeasurableSet V) {ν : ℝ} (h : n * (law f).real V ≤ ν) :
    Err (samples f n) (fun X => (obs X V : ℝ)) √(ν + ν ^ 2) := by
  have h0 : 0 ≤ n * (law f).real V := by positivity
  refine .of_sq (Zone.Parts.obs_memLp hf hV) (Real.sqrt_nonneg _)
    ((Zone.Parts.obs_moments hf hV).2.trans ?_)
  rw [Real.sq_sqrt (add_nonneg (h0.trans h) (sq_nonneg ν))]
  gcongr

/-- **One shell.** -/
theorem shell : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (D I : Set ℝ) (T : ℝ),
    Density f → IsDomain f D → Slow f I → I ⊆ D → 0 < T → Icc T (2 * T) ⊆ I →
      (law f).real (Icc T (2 * T)) ≤ 1 / 2 → Curved f T (2 * T) →
        SidedNear f D I n (B * √(lam f n T)) T (2 * T) := by
  obtain ⟨C₁, c, hC₁, hc, H₁⟩ := noLong_sided
  obtain ⟨C, K₀, hC, H⟩ := zone_agree Zone.zoneCuts Envelope.zoneEnvelope hc
  set K₁ := max K₀ 1
  have hK₁ : 1 ≤ K₁ := le_max_right _ _
  set L := 25 * K₁ ^ 3
  refine ⟨√(C * C₁) + 2 + 3 * √(1 + L), by positivity, ?_⟩
  filter_upwards [H, eventually_gt_atTop 0] with n H hn f D I T hf hD hS hID hT hsub hm hcv
  have := hf.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hTI : T ∈ Edge.Dense.off I := ⟨hsub ⟨le_rfl, by linarith⟩, hT⟩
  have hT2 : 2 * T ∈ I := hsub ⟨by linarith, le_rfl⟩
  have hZ := hS.zone hT hsub
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := Zone.unit_pos hn hφ hs
  have hlam := Edge.Dense.lam_eq hS hn hTI hT2
  have hlam0 : 0 < lam f n T := by unfold lam; positivity
  have hK0 : 0 < units n (f T) (f T / (5 * T)) T (2 * T) := by
    rw [units]; have : 0 < 2 * T - T := by linarith
    positivity
  have hq := Real.sqrt_nonneg (lam f n T)
  rcases le_or_gt K₁ (units n (f T) (f T / (5 * T)) T (2 * T)) with hK | hK
  · obtain ⟨E, h1, h2, h3⟩ := H f D (f T) (f T / (5 * T)) T (2 * T) C₁ (Sided I D T (2 * T)) hf hD hZ
      hcv hm ((le_max_left _ _).trans hK) hC₁
      (H₁ f D I _ _ T (2 * T) n hf hn hS hID hZ fun x hx => ⟨hsub hx, hT.trans_le hx.1⟩)
    have k1 : ∫ X, E X ^ 2 ∂samples f n ≤ (√(C * C₁) * √(lam f n T)) ^ 2 := by
      refine h2.trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlam0.le]
      set K := units n (f T) (f T / (5 * T)) T (2 * T)
      set ℓ := unit n (f T) (f T / (5 * T))
      have hK1 : 1 ≤ K := hK₁.trans hK
      have e1 : K * ℓ = T := by
        have : K = (2 * T - T) / ℓ := rfl
        rw [this, div_mul_cancel₀ _ hl.ne']; ring
      have e2 : K ^ (1 / 4 : ℝ) ≤ K := by
        simpa using Real.rpow_le_rpow_of_exponent_le hK1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      calc C * (f T * ℓ * K ^ (1 / 4 : ℝ) * C₁) * n ≤ C * (f T * ℓ * K * C₁) * n := by gcongr
        _ = C * C₁ * (K * ℓ * (n * f T)) := by ring
        _ = _ := by rw [e1, lam]
    have k2 : Err (samples f n) (fun _ => (2 : ℝ)) (2 * √(lam f n T)) := by
      refine .of_sq (memLp_const 2) (by positivity) ?_
      simp only [integral_const, probReal_univ, one_smul]
      have : 1 ≤ lam f n T := by
        rw [hlam]
        have := one_le_pow₀ (n := 3) (hK₁.trans hK)
        linarith
      rw [mul_pow, Real.sq_sqrt hlam0.le]
      linarith
    refine ⟨_, ((Err.of_sq h1 (by positivity) k1).add k2 (by positivity) (by positivity)).mono ?_,
      h3.mono fun X hX t t' a1 a2 a3 a4 => ?_⟩
    · have : 0 ≤ 3 * √(1 + L) * √(lam f n T) := by positivity
      linarith
    · have h5 : ((min 1 (obs X (Icc T (2 * T))) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
      linarith [hX t t' a1 a2 a3 a4]
  · have hL : lam f n T ≤ L := by
      rw [hlam]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0.le hK.le 3) (by norm_num)
    have h1 : n * (law f).real (Icc T (2 * T)) ≤ lam f n T := by
      have := Zone.Cell.law_le (f := f) (show T ≤ 2 * T by linarith) hφ.le hZ.top
      calc n * (law f).real (Icc T (2 * T)) ≤ n * (f T * (2 * T - T)) := by gcongr
        _ = _ := by rw [lam]; ring
    refine ⟨_, ((obs_err hf measurableSet_Icc h1).const_mul (by norm_num : (0 : ℝ) ≤ 3)).mono ?_, ?_⟩
    · have k1 : √(lam f n T + lam f n T ^ 2) ≤ √(1 + L) * √(lam f n T) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        nlinarith
      have : 0 ≤ (√(C * C₁) + 2) * √(lam f n T) := by positivity
      linarith
    · filter_upwards [ae_injective f n] with X hinj t t' a1 _ a3 _
      obtain ⟨c1, c2⟩ := Zone.Cell.core_facts a1.1
      obtain ⟨d1, d2⟩ := Zone.Cell.core_facts a3.1
      have k1 : (inside (Icc T (2 * T)) t : ℝ) ≤ obs X (Icc T (2 * T)) := by
        exact_mod_cast Zone.Parts.inside_le_obs hinj c1 c2 ordConnected_Icc
      have k2 : (inside (Icc T (2 * T)) t' : ℝ) ≤ obs X (Icc T (2 * T)) := by
        exact_mod_cast Zone.Parts.inside_le_obs hinj d1 d2 ordConnected_Icc
      have k3 : ((min 1 (obs X (Icc T (2 * T))) : ℕ) : ℝ) ≤ obs X (Icc T (2 * T)) := by
        exact_mod_cast min_le_right _ _
      have k4 : (0 : ℝ) ≤ inside (Icc T (2 * T)) t := Nat.cast_nonneg _
      have k5 : (0 : ℝ) ≤ inside (Icc T (2 * T)) t' := Nat.cast_nonneg _
      rcases abs_cases ((inside (Icc T (2 * T)) t : ℝ) - inside (Icc T (2 * T)) t') with h | h <;>
        linarith

end TameBins.Agree
