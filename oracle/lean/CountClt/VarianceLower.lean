module

public import CountClt.NormalInput
public import CountClt.Stops
public import CountClt.Cutter
public import CountClt.LowerMean
import CountClt.VarianceSum
import CountClt.BlockCut
import CountClt.OnePointDefect
import CountClt.DefectVar

/-! # Proposition 13

The lower bound for the variance of m - βN, for regular densities with cuts (`variance_lower_reg`)
and so for the class `Sloped` (`variance_lower`). `variance_lower_part_reg` is the bound for the
count of a part [u,v), if its mean has the order n^{2/3}. The proof is in `CountClt/VarianceSum`.
The inputs are `block_cut`, `run_prob` and `point_defect`. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- **Proposition 13** for every regular density with cuts that is not uniform. No slope is needed
here. -/
theorem variance_lower_reg {f : ℝ → ℝ} (hr : Regular f) (hK : HasCutter f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : VarianceLow f := by
  obtain ⟨b, C, hb, hD⟩ := point_defect hr hK
  exact variance_lower_of hr hne (exists_sideCuts hr.h1 hK) ⟨b, C, hb, hD⟩

/-- **The lower bound on a part**, for every regular density with cuts. -/
theorem variance_lower_part_reg {f : ℝ → ℝ} (hr : Regular f) (hK : HasCutter f) {u v c₀ : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hc₀ : 0 < c₀) : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → c₀*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n u v →
        ∀ β : ℝ, c*n ≤ Var[fun w => win f n u v w - β*(AlmostSure.cnt w u v : ℝ);
          poissonSample (densLaw f) n] := by
  obtain ⟨b, C, hb, hD⟩ := point_defect hr hK
  exact variance_lower_part_of hr (exists_sideCuts hr.h1 hK) ⟨b, C, hb, hD⟩ hu huv hv hc₀

/-- **Proposition 13.** In the Poisson model the variance of m - βN is at least cn, with one c for
all β. -/
theorem variance_lower {f : ℝ → ℝ} (h : Sloped f) (hf : Continuous f) : VarianceLow f :=
  variance_lower_reg (h.regular hf) (block_cut h hf) h.kinked.not_one

end OracleCount.CLT
