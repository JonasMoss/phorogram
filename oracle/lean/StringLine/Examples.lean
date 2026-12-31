module

public import StringLine.Risk
public import LineCount.Examples

/-! # The normal density

The normal density with any mean and any positive variance satisfies the hypotheses of
`string_line`: it is in H¹(ℝ), it increases up to the mean and decreases after it. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {μ : ℝ} {v : ℝ≥0} {ε : ℕ → ℝ}

theorem normal_pieces (μ : ℝ) (v : ℝ≥0) : Pieces (gaussianPDFReal μ v) := by
  have hm {x y : ℝ} (h : (x-μ)^2 ≤ (y-μ)^2) : gaussianPDFReal μ v y ≤ gaussianPDFReal μ v x := by
    unfold gaussianPDFReal
    gcongr
  refine ⟨0, fun _ => μ, monotone_const, fun x hx y hy hxy => hm ?_, fun x hx y hy hxy => hm ?_,
    fun i hi => (Nat.not_lt_zero i hi).elim⟩
  · have := mem_Iic.mp hy; nlinarith
  · have := mem_Ici.mp hx; nlinarith

/-- The radii c n^{-1/2} are allowed. -/
theorem root_radius {c : ℝ} (hc : 0 < c) : Radius fun n : ℕ => c*(n:ℝ)^(-(1/2):ℝ) := by
  refine ⟨?_, c, .of_forall fun n => le_rfl⟩
  have h1 : Tendsto (fun n : ℕ => c*(n:ℝ)^(1/6:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_left_comm, ← Real.rpow_add hn0]; norm_num

/-- **The normal density.** For a sample from N(μ,v) with v > 0 the string between the least and the
greatest observation exists, and the scaled risk of its histogram tends to G ∫ (f|f'|)^{2/3}. -/
theorem string_normal (hv : v ≠ 0) (hε : Radius ε) :
    (∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (w : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample (gaussianPDFReal μ v) n,
        IsStringOn X (ε n) (least X) (greatest X) (B n X) (w n X)) ∧
    ∀ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (w : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      (∀ᶠ n in atTop, ∀ᵐ X ∂lineSample (gaussianPDFReal μ v) n,
        IsStringOn X (ε n) (least X) (greatest X) (B n X) (w n X)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (tautHist X (B n X) (w n X) x -
        gaussianPDFReal μ v x)^2) ∂lineSample (gaussianPDFReal μ v) n) atTop
        (𝓝 (tautG * ∫ x, (gaussianPDFReal μ v x * |deriv (gaussianPDFReal μ v) x|)^(2/3:ℝ))) :=
  string_line (LineCount.normal_h1 μ hv) (normal_pieces μ v) hε

/-- The law of the sample is the usual normal law. -/
theorem normal_sample (hv : v ≠ 0) (n : ℕ) : lineSample (gaussianPDFReal μ v) n =
    Measure.pi fun _ : Fin n => gaussianReal μ v := by
  rw [lineSample, OracleCount.sampleLaw, tailLaw, gaussianReal_of_var_ne_zero μ hv]; rfl

end OracleCount.StringLine
