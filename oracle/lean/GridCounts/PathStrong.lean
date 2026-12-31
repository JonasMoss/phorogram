module
public import GridCounts.PathWindow
public import GridCounts.PathRate
public import GridCounts.LocalDisintegration
import Mathlib.Tactic

/-! # The Poisson–Gaussian strong approximation in a shrinking window

For oracle/notes/ratio-one-general.md, §4. The constants are uniform in
the endpoints. The same conditional kernel gives the approximation on
the original data with one additional window mass in the failure bound.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {f : ℝ → ℝ} {l r C ε : ℝ} {n : ℕ}

/-- The two probabilities concern the same measurable error event, with
the record drawn first from the Poisson law and then from the iid law. -/
structure StrongWindow (f : ℝ → ℝ) (n : ℕ) (l r C δ ε : ℝ)
    (J : Measure (LocalPoints × WindowPath l r)) [IsProbabilityMeasure J] : Prop where
  record : J.fst = (poissonSample (densLaw f) n).map (localRecord (Ico l r))
  gaussian : WindowGaussian f l r (cubeTime n) J.snd
  bound : ∃ E, WindowError (densLaw f) n l r (cubeTime n) (C*log (n:ℝ)/cubeTime n) E ∧
    J.real E ≤ δ ∧
    (((iidLaw (densLaw f) n).map (fun X => localRecord (Ico l r) (draw n X))) ⊗ₘ
      J.condKernel).real E ≤ ε

theorem poisson_path_bound (hf : H1Density f) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ {n : ℕ}, 0 < n → ∀ {l r : ℝ},
      0 ≤ l → l ≤ r → r ≤ 1 → (densLaw f).real (Ico l r) < 1 →
      ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
        StrongWindow f n l r C (pathRate K c n + (densLaw f).real (Ico l r))
          (pathRate K c n + (densLaw f).real (Ico l r) + (densLaw f).real (Ico l r)) J := by
  have := hf.prob
  obtain ⟨C,hC,K,hK,c,hc,h⟩ := Penalised.exists_density_kmt hf
  refine ⟨2*(C+1),by positivity,K,hK,c,hc,?_⟩
  intro n hn l r hl hlr hr hp
  have ht : 0 < cubeTime n := by unfold cubeTime; positivity
  obtain ⟨Ω,_,μ,_,X,W,hX,hw,hk⟩ := h n hn
  obtain ⟨J,E,hJ,hj,hg,he,hm⟩ := path_window_comparison hf hn ht (cubeTime_cube n) hl hlr hr
    hp hX hw (hk _ (Real.log_natCast_nonneg n))
  rw [show 2*(C*log (n:ℝ)+log (n:ℝ)) = 2*(C+1)*log (n:ℝ) by ring] at he
  exact ⟨J,hJ,hj,hg,E,he,hm,(local_path_transfer hn measurableSet_Ico hj he.1).trans
    (add_le_add_left hm _)⟩

theorem poisson_path_uniform (hf : H1Density f) :
    ∃ C > (0:ℝ), ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ {l r : ℝ},
      0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ 2*R/cubeTime n →
      ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
        StrongWindow f n l r C ε ε J := by
  obtain ⟨C,hC,K,_,c,hc,h⟩ := poisson_path_bound hf
  have hf' : ContinuousOn f (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hf.ac.continuousOn
  refine ⟨C,hC,fun R ε he => ?_⟩
  filter_upwards [path_rate_uniform (K := K) (R := R) hf' hc he] with n hn
  intro l r hl hlr hr hw
  obtain ⟨hp,hm⟩ := hn.2.2 hl hlr hr hw
  obtain ⟨J,hJ,hj,hg,E,hE,h1,h2⟩ := h hn.1 hl hlr hr hp
  exact ⟨J,hJ,hj,hg,E,hE,h1.trans ((le_add_of_nonneg_right measureReal_nonneg).trans hm),
    h2.trans hm⟩

end OracleCount.GridCone
