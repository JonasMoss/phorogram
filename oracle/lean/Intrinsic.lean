module

public import Intrinsic.Geometry
public import Intrinsic.Blocks
public import Intrinsic.Selection
public import Intrinsic.Fine
public import Intrinsic.CompactLimits
public import Intrinsic.Pins
public import Intrinsic.PilotBudget
public import TailCounts.Attain

/-! # Risk transfer for the minimum residual histogram

This is conditional on the constrained oracle limit and the three small
mean-square terms in the last part of notes/intrinsic-histogram.md.
P, Q and the approximation factor may all depend on the same sample. -/

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {r : ℕ → ℝ} {ℓ : ℝ}

/-- Three root errors can be combined without assuming independence. -/
theorem combine_errors {u v w : ∀ n, Ω n → ℝ}
    (iu : ∀ n, Integrable (u n) (μ n)) (iv : ∀ n, Integrable (v n) (μ n))
    (iw : ∀ n, Integrable (w n) (μ n))
    (hu : Tendsto (fun n => r n * ∫ x, u n x ∂μ n) atTop (𝓝 0))
    (hv : Tendsto (fun n => r n * ∫ x, v n x ∂μ n) atTop (𝓝 0))
    (hw : Tendsto (fun n => r n * ∫ x, w n x ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => r n * ∫ x, 3 * (u n x + 4 * v n x + w n x) ∂μ n) atTop (𝓝 0) := by
  have ht := ((hu.add (hv.const_mul 4)).add hw).const_mul 3
  simp only [mul_zero, add_zero] at ht
  refine ht.congr fun n => ?_
  have huv : Integrable (fun x => u n x + 4 * v n x) (μ n) := (iu n).add ((iv n).const_mul 4)
  rw [integral_const_mul, integral_add huv (iw n),
    integral_add (iu n) ((iv n).const_mul 4), integral_const_mul]
  ring

private theorem three_sq (x y z : ℝ) :
    (x + 2 * y + z) ^ 2 ≤ 3 * (x ^ 2 + 4 * y ^ 2 + z ^ 2) := by
  nlinarith only [sq_nonneg (x - 2 * y), sq_nonneg (x - z), sq_nonneg (2 * y - z)]

/-- C is the true-loss minimizer on the same constrained grid as H.
The errors are squared trend leakage of C, approximation bias of f,
and noise in the mandatory subblock masses, in that order. -/
theorem sharp_risk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : ∀ n, Ω n → Submodule ℝ E)
    [∀ n x, (P n x).HasOrthogonalProjection] [∀ n x, (Q n x).HasOrthogonalProjection]
    (f : E) (H C : ∀ n, Ω n → E) (a : ∀ n, Ω n → ℝ)
    (hr : ∀ n, 0 ≤ r n) (ha : ∀ n x, 0 ≤ a n x) (ha' : ∀ n x, a n x ≤ 1 / 2)
    (hangle : ∀ n x, Resolves (P n x) (Q n x) (a n x))
    (hmin : ∀ n x, ‖(P n x)ᗮ.starProjection (H n x)‖ ^ 2 ≤
      ‖(P n x)ᗮ.starProjection (C n x)‖ ^ 2)
    (hopt : ∀ n x, ‖C n x - f‖ ^ 2 ≤ ‖H n x - f‖ ^ 2)
    (iH : ∀ n, Integrable (fun x => ‖H n x - f‖ ^ 2) (μ n))
    (iC : ∀ n, Integrable (fun x => ‖C n x - f‖ ^ 2) (μ n))
    (iu : ∀ n, Integrable (fun x => (a n x * ‖C n x - f‖) ^ 2) (μ n))
    (iv : ∀ n, Integrable (fun x => ‖(P n x)ᗮ.starProjection f‖ ^ 2) (μ n))
    (iw : ∀ n, Integrable (fun x => ‖(Q n x).starProjection (H n x - f)‖ ^ 2) (μ n))
    (horacle : Tendsto (fun n => r n * ∫ x, ‖C n x - f‖ ^ 2 ∂μ n) atTop (𝓝 ℓ))
    (hleak : Tendsto (fun n => r n * ∫ x, (a n x * ‖C n x - f‖) ^ 2 ∂μ n) atTop (𝓝 0))
    (hbias : Tendsto (fun n => r n * ∫ x, ‖(P n x)ᗮ.starProjection f‖ ^ 2 ∂μ n) atTop (𝓝 0))
    (hnoise : Tendsto (fun n => r n * ∫ x,
      ‖(Q n x).starProjection (H n x - f)‖ ^ 2 ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => r n * ∫ x, ‖H n x - f‖ ^ 2 ∂μ n) atTop (𝓝 ℓ) := by
  have small := combine_errors iu iv iw hleak hbias hnoise
  refine (risk_transfer (s := fun n x => ‖H n x - f‖ ^ 2)
    (o := fun n x => ‖C n x - f‖ ^ 2)
    (d := fun n x => 3 * ((a n x * ‖C n x - f‖) ^ 2 +
      4 * ‖(P n x)ᗮ.starProjection f‖ ^ 2 + ‖(Q n x).starProjection (H n x - f)‖ ^ 2))
    hr iH iC (fun n => (((iu n).add ((iv n).const_mul 4)).add (iw n)).const_mul 3)
    (fun _ _ => sq_nonneg _) (fun _ _ => by positivity) hopt ?_ horacle small).2
  intro n x
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine (root_bound (P n x) (Q n x) (f := f) (ha n x) (ha' n x)
    (hangle n x) (hmin n x)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (three_sq _ _ _)) (by norm_num))

/-- Selection in expectation, given a comparator and the two score
fluctuation estimates. The candidate set may change with n. -/
theorem selection_limit [∀ n, IsProbabilityMeasure (μ n)]
    {ι : ℕ → Type*} (score : ∀ n, Ω n → ι n → ℝ)
    (bias penalty : ∀ n, ι n → ℝ) (s : ∀ n, Ω n → ι n) (j : ∀ n, ι n)
    (Z W offset : ∀ n, Ω n → ℝ)
    (hr : ∀ n, 0 ≤ r n) (hp : ∀ n i, 0 ≤ penalty n i)
    (hmin : ∀ n x, score n x (s n x) ≤ score n x (j n))
    (hdev : ∀ n x i, |score n x i + offset n x - (bias n i ^ 2 + penalty n i)| ≤
      2 * Z n x * bias n i + W n x)
    (iS : ∀ n, Integrable (fun x => bias n (s n x) ^ 2 + penalty n (s n x)) (μ n))
    (iZ : ∀ n, Integrable (fun x => Z n x ^ 2) (μ n))
    (iW : ∀ n, Integrable (W n) (μ n))
    (hj : Tendsto (fun n => r n * (bias n (j n) ^ 2 + penalty n (j n))) atTop (𝓝 0))
    (hz : Tendsto (fun n => r n * ∫ x, Z n x ^ 2 ∂μ n) atTop (𝓝 0))
    (hw : Tendsto (fun n => r n * ∫ x, W n x ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => r n * ∫ x, bias n (s n x) ^ 2 + penalty n (s n x) ∂μ n)
      atTop (𝓝 0) := by
  have ht := ((hj.const_mul 3).add (hz.const_mul 8)).add (hw.const_mul 4)
  simp only [mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => mul_nonneg (hr n) (integral_nonneg fun x =>
      add_nonneg (sq_nonneg _) (hp n _))) fun n => ?_
  let c := 3 * (bias n (j n) ^ 2 + penalty n (j n))
  have hc : Integrable (fun _ => c) (μ n) := integrable_const _
  have he : Integrable (fun x => c + 8 * Z n x ^ 2) (μ n) :=
    hc.add ((iZ n).const_mul 8)
  have hi : (∫ x, bias n (s n x) ^ 2 + penalty n (s n x) ∂μ n) ≤
      ∫ x, c + 8 * Z n x ^ 2 + 4 * W n x ∂μ n :=
    integral_mono (iS n) (he.add ((iW n).const_mul 4)) fun x =>
      scale_bound _ _ _ _ _ _ _ _ (hp n) (hmin n x) (hdev n x)
  rw [integral_add he ((iW n).const_mul 4), integral_add hc ((iZ n).const_mul 8),
    integral_const_mul, integral_const_mul, integral_const] at hi
  simp only [integral_const_mul, probReal_univ, one_smul] at hi
  exact (mul_le_mul_of_nonneg_left hi (hr n)).trans (le_of_eq (by ring))

/-- The random angle need not be independent of the constrained oracle.
A bounded second moment for scaled loss and a vanishing mean squared
angle imply the leakage estimate in sharp_risk. -/
theorem leakage_limit (a L : ∀ n, Ω n → ℝ) (M : ℝ) (hM : 0 < M)
    (ha : ∀ n x, a n x ≤ 1) (ha0 : ∀ n x, 0 ≤ a n x)
    (ia : ∀ n, Integrable (fun x => a n x ^ 2) (μ n))
    (iL : ∀ n, Integrable (fun x => (r n * L n x ^ 2) ^ 2) (μ n))
    (iu : ∀ n, Integrable (fun x => (a n x * L n x) ^ 2) (μ n))
    (hr : ∀ n, 0 ≤ r n)
    (hlim : Tendsto (fun n => ∫ x, a n x ^ 2 ∂μ n) atTop (𝓝 0))
    (hbound : ∀ n, (∫ x, (r n * L n x ^ 2) ^ 2 ∂μ n) ≤ M) :
    Tendsto (fun n => r n * ∫ x, (a n x * L n x) ^ 2 ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (mul_nonneg (hr n) (integral_nonneg fun _ => sq_nonneg _)), fun ε hε => ?_⟩
  let t := ε / (2*M)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : t*M = ε/2 := by dsimp [t]; field_simp
  filter_upwards [(hlim.const_mul (1/t)).eventually
    (gt_mem_nhds (show 1/t * 0 < ε/2 by rw [mul_zero]; positivity))] with n hn
  have hi : (∫ x, r n * (a n x * L n x) ^ 2 ∂μ n) ≤
      ∫ x, t * (r n * L n x ^ 2) ^ 2 + (1/t) * a n x ^ 2 ∂μ n := by
    refine integral_mono ((iu n).const_mul _) (((iL n).const_mul t).add
      ((ia n).const_mul (1/t))) fun x => ?_
    change r n * (a n x * L n x) ^ 2 ≤ t * (r n * L n x ^ 2) ^ 2 + (1/t) * a n x ^ 2
    field_simp
    have h := mul_le_mul_of_nonneg_right (ha n x)
      (mul_nonneg (mul_nonneg ht.le (hr n)) (mul_nonneg (ha0 n x) (sq_nonneg (L n x))))
    nlinarith only [h, sq_nonneg (t * (r n * L n x ^ 2) - a n x),
      sq_nonneg (a n x), sq_nonneg (t * (r n * L n x ^ 2))]
  rw [integral_add ((iL n).const_mul t) ((ia n).const_mul (1/t)), integral_const_mul,
    integral_const_mul, integral_const_mul] at hi
  linarith [mul_le_mul_of_nonneg_left (hbound n) ht.le]

end OracleCount.Intrinsic
