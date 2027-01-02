module
public import GridCounts.LocalShiftFill
public import GridCounts.LocalShiftMoment
import Mathlib.Tactic

/-! # The Gaussian slope shift with outside fillers

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Insert the
inside observations into an independent sample from the outside law.
After centering, bound the mean absolute change in the score sum
relative to its smoothing scale √(n b).
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem gaussian_fill_change_bound {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : Set ℝ} {χ : ℝ → ℝ} {x b R T C D : ℝ} {n : ℕ}
    (hn : 0 < n) (ht : 0 < T) (hb : 0 < b) (hr : 0 ≤ R)
    (hd : 0 ≤ D) (hp : P ≤ ENNReal.ofReal D • volume)
    (ha : MeasurableSet A) (hb' : MeasurableSet B)
    (hm : P.real (A ∪ B) ≤ C/T) (h : P.real (A ∪ B) ≤ 1/2)
    (hmχ : Measurable χ) (hχ : ∀ t, |χ t| ≤ 1)
    (hB : ∀ t ∈ B, χ t = 0) (hx : ∀ t ∈ A, |x-t| ≤ R/T) :
    let Y := localGaussianScore χ b x
    let μ := (iidLaw P n).prod (iidLaw (outsideLaw P (A ∪ B)) n)
    ∃ c : ℝ, Integrable (fun z => |fillChange (A ∪ B) Y z.1 z.2 - c|) μ ∧
      (∫ z, |fillChange (A ∪ B) Y z.1 z.2 - c| ∂μ) / √((n:ℝ)*b) ≤
        √((2*C*R^2)/(T*b)^3 + (4*C*D)/T) := by
  have hu := ha.union hb'
  have := outside_probability P hu (by linarith : P.real (A ∪ B) < 1)
  obtain ⟨h2,he⟩ := localGaussianScore_outside_moment hd hp hu h hb hmχ hχ x
  obtain ⟨c,hi,hc⟩ := fill_change_bound (P := P) hu (measurable_localGaussianScore hmχ b x)
    (localGaussianScore_le hr ht hb hχ hB hx) h2 he n
  refine ⟨c,hi,(div_le_div_of_nonneg_right hc (sqrt_nonneg _)).trans ?_⟩
  rw [← sqrt_div' _ (by positivity)]
  refine sqrt_le_sqrt ?_
  calc
    _ ≤ (n:ℝ)*(C/T)*(2*(R/(T*b))^2+2*(2*D*b)) / ((n:ℝ)*b) := by gcongr
    _ = _ := by field_simp; ring

end OracleCount.GridCone
