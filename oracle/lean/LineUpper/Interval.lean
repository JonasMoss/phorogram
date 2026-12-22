module

public import LineUpper.Mean
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import LineUpper.PieceBound
import LineUpper.Rescale

/-! The local bound of order n^{2/3}, stated without the notions used in its proof. The imports of
the proof are private, so the upper and the lower bounds meet only through this file. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {u v : ℝ}

/-- **Local bound with explicit constants.** On an interval of length w where |f'| ≤ (L/w) f the
constant depends only on L, and the bound is of order (nq)^{2/3} with q the mass of the interval. -/
theorem interval_upper : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (u w L : ℝ), SquareDensity f → 0 < w →
    0 ≤ L → (∀ x ∈ Icc u (u+w), 0 < f x) → (∀ x ∈ Icc u (u+w), DifferentiableAt ℝ f x) →
    (∀ x ∈ Icc u (u+w), |deriv f x| ≤ L/w*f x) →
    ∀ n : ℕ, CountBound f n (Ico u (u+w))
      (C*(1+L^2*Real.exp L^2)*(1+(n*∫ x in u..u+w, f x)^(2/3:ℝ))) := by
  obtain ⟨C, hC, h⟩ := piece_bound
  refine ⟨C, hC, fun f u w L hf hw hL hpos hd hb n => ?_⟩
  have hle : u ≤ u+w := by linarith
  have hcf : ContinuousOn f (Icc u (u+w)) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc u (u+w), |deriv f x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcf).bddAbove
    refine ⟨L/w*|M|, by positivity, fun x hx => (hb x hx).trans ?_⟩
    gcongr
    exact (hM ⟨x, hx, rfl⟩).trans (le_abs_self M)
  have hsq : IntervalIntegrable (fun x => deriv f x ^ 2) volume u (u+w) := by
    refine (intervalIntegrable_const (c := M^2)).mono_fun
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le hle] at hx
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x ⟨hx.1.le, hx.2⟩) 2
  have hac : AbsolutelyContinuousOnInterval f u (u+w) := by
    have h1 : LipschitzOnWith ⟨M, hM0⟩ f (Icc u (u+w)) :=
      (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le (fun x hx => hd x hx)
        hM
    rw [← uIcc_of_le hle] at h1
    exact h1.absolutelyContinuousOnInterval
  have hq0 : 0 < ∫ x in u..u+w, f x := by
    refine intervalIntegral.integral_pos (by linarith)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x _ => hf.nonneg x) ?_
    exact ⟨u, ⟨le_rfl, hle⟩, hpos u ⟨le_rfl, hle⟩⟩
  obtain ⟨φ, γ, hP, hG⟩ := exists_piece hw (fun x _ => hf.nonneg x) hac hsq rfl hq0
  have h1 : CountBound f n (Ico u (u+w)) _ := h f φ γ u w _ hf hP n
  refine h1.mono subset_rfl ?_
  rw [hG]
  have h2 := energy_le hw hL hpos hd hb hsq rfl
  gcongr

/-- **Local upper bound.** Let f be a square integrable density on the line that is absolutely
continuous on [u,v] with a square integrable derivative there. Then the expected number of bins
with an observation in [u,v) is at most C n^{2/3}, for all fits of the line close enough to the
infimum. Nothing is assumed about f outside [u,v]. -/
theorem local_upper (hf : SquareDensity f) (huv : u < v)
    (hac : AbsolutelyContinuousOnInterval f u v)
    (hsq : IntervalIntegrable (fun x => deriv f x ^ 2) volume u v) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, CountBound f n (Ico u v) (C*(n:ℝ)^(2/3:ℝ)) := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 < w ∧ v = u+w := ⟨v-u, by linarith, by ring⟩
  have hI : (∫ x in Ico u (u+w), f x) = ∫ x in u..u+w, f x := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioc]
  have h0 : 0 ≤ ∫ x in u..u+w, f x :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) hf.nonneg
  rcases h0.eq_or_lt with h0 | h0
  · refine ⟨1, one_pos, fun n => ?_⟩
    refine (CountBound.tally hf n measurableSet_Ico).mono subset_rfl ?_
    rw [hI, ← h0, mul_zero]; positivity
  obtain ⟨φ, γ, hP, -⟩ := exists_piece hw (fun x _ => hf.nonneg x) hac hsq rfl h0
  set q := ∫ x in u..u+w, f x
  obtain ⟨C, hC, h⟩ := piece_bound
  let D := C*(1+∫ x in (0:ℝ)..1, γ x ^ 2)
  have hG : 0 ≤ ∫ x in (0:ℝ)..1, γ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hD : 0 < D := by positivity
  refine ⟨D*(1+q^(2/3:ℝ)), by positivity, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact (CountBound.zero hf measurableSet_Ico).mono subset_rfl (by positivity)
  · refine CountBound.mono (h f φ γ u w q hf hP n) subset_rfl ?_
    have h1 : (1:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    rw [Real.mul_rpow (Nat.cast_nonneg n) h0.le, mul_assoc D]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    have h2 : 0 ≤ q^(2/3:ℝ) := by positivity
    linarith

/-- The same bound for the occupied bins whose left end point lies in [u,v). -/
theorem local_upper_starts (hf : SquareDensity f) (huv : u < v)
    (hac : AbsolutelyContinuousOnInterval f u v)
    (hsq : IntervalIntegrable (fun x => deriv f x ^ 2) volume u v) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ U : (Fin n → ℝ) → ℝ,
      Integrable U (sampleLaw n (tailLaw f)) ∧
      (∫ X, U X ∂sampleLaw n (tailLaw f)) ≤ C*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∃ τ : ℝ, 0 < τ ∧ ∀ B, LineNear f X τ B →
        ((B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ e.1 ∈ Ico u v).card : ℝ) ≤ U X := by
  have := hf.prob
  obtain ⟨C, hC, h⟩ := local_upper hf huv hac hsq
  refine ⟨C+1, by positivity, fun n hn => ?_⟩
  obtain ⟨U, h1, h2, h3⟩ := h n
  refine ⟨fun X => U X + 1, h1.add (integrable_const _), ?_, h3.mono fun X hX => ?_⟩
  · rw [integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    have : (1:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    linarith
  · obtain ⟨τ, hτ, hX⟩ := hX
    refine ⟨τ, hτ, fun B hB => ?_⟩
    have h4 : ((B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ e.1 ∈ Ico u v).card : ℝ) ≤
        meets X B (Ico u v) + 1 := by exact_mod_cast starts_le hB.1 u v
    linarith [hX B hB]

end OracleCount
