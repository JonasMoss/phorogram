module
public import GridCounts.WindowMaximum
import Mathlib.Tactic

/-! # The per-window error for the fixed sample

For oracle/notes/ratio-one-general.md, §3, Corollary 3. The mean
error is at most a constant times the largest root mean square of a
cell maximum. The constant does not depend on the window length,
the grid, or the price bound.
-/

open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n r : ℕ} {T G β₀ a A B L U σ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

def sampleBoundary (n r : ℕ) (T G β₀ a A B L U σ : ℝ) :=
  windowCharge (cellMiss (r := r) n T G β₀ a A B L U σ) (cellMax T G β₀ a A B L U σ)

theorem sampleBoundary_nonneg (z : Fin n → ℝ) :
    0 ≤ sampleBoundary n r T G β₀ a A B L U σ z := by
  unfold sampleBoundary windowCharge
  refine Finset.sum_nonneg fun i _ => ?_
  exact indicator_nonneg (fun v _ => cellMax_nonneg i v) z

def windowRMS (P : Measure ℝ) [IsProbabilityMeasure P] (n r : ℕ) (T G β₀ a A B L U σ : ℝ) :=
  ⨆ i : Fin r, √(∫ z, (cellMax T G β₀ a A B L U σ i z)^2 ∂iidLaw P n)

theorem cell_rms_le (i : Fin r) :
    √(∫ z, (cellMax T G β₀ a A B L U σ i z)^2 ∂iidLaw P n) ≤
      windowRMS P n r T G β₀ a A B L U σ := by
  unfold windowRMS
  exact le_ciSup (f := fun j : Fin r =>
    √(∫ z, (cellMax T G β₀ a A B L U σ j z)^2 ∂iidLaw P n)) (finite_range _).bddAbove i

theorem SampleRate.window {f : ℝ → ℝ} {δ C c : ℝ} {T G : ℕ → ℝ}
    (h : SampleRate P f δ C c) (hc : 0 < c) (hr : SampleRegime T G) (hβ : 0 ≤ β₀) :
    ∀ᶠ n in atTop, ∀ {a A B L U σ : ℝ} {r : ℕ},
      0 ≤ A → A ≤ L → U ≤ B → B ≤ 1 → T n*(B-A) ≤ 2*(Real.log n)^2 →
      δ ≤ |σ| → PhysicalSlope A B σ f →
      L ∈ latticeSites a (1/G n) → U ∈ latticeSites a (1/G n) → L < U →
      (r:ℝ)-1 < T n*(U-L) → T n*(U-L) ≤ r →
      let err := sampleBoundary n r (T n) (G n) β₀ a A B L U σ
      WindowBounds (T n) (G n) β₀ a A B L U σ err ∧ Integrable err (iidLaw P n) ∧
        (∫ z, err z ∂iidLaw P n) ≤ windowConstant (max 1 (2*C)) c 4 *
          windowRMS P n r (T n) (G n) β₀ a A B L U σ := by
  filter_upwards [h.window_moment hc hr hβ,hr.root,hr.size] with n hm ht hg
  intro a A B L U σ r ha hL hU hb hw hσ hf hl hu hlu hlen hlen'
  have hpos : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos ht (sub_pos.mpr hlu)) hlen')
  have hQ : 0 ≤ windowRMS P n r (T n) (G n) β₀ a A B L U σ :=
    (sqrt_nonneg _).trans (cell_rms_le ⟨0,hpos⟩)
  refine ⟨(cellMax_envelope hg).bounds ht hg hL hU hl hu hlu hlen hlen',
    hm ha hL hU hb hw hσ hf hlen hQ (cellMax_memLp hg) ?_⟩
  intro i
  exact (sqrt_le_iff.mp (cell_rms_le i)).2

end OracleCount.GridCone
