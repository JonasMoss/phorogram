module
public import Penalised.FastPressureFit
public import Penalised.FastPressurePrice
import Mathlib.Tactic

/-! The fixed-tilt comparison is equivalent to the same estimate on observable one-unit fits in score units. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureTransfer
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureClock PressureBase PressureTilt PressureUniform MarkedPieces PressureIntegral PressureSupport PressurePair ScanSampleRate AttainedPrice AttainedFamily AttainedInfimum PressureComparison PressureFit PressureValue ScanPooled
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {F f : ℝ → ℝ} {b U α γ v : ℝ} {D S : Bins}

/-- The tolerance is h in normalised units, or one unit of the original score. -/
def Selected (F f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (W h L z : ℕ → ℝ)
    (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ fit base : (Fin (N i) → ℝ) → Bins,
    Pick (data f (N i)) α γ f (W i) (h i) (L i) (z i) v (h i) fit →
    Pick (data f (N i)) α γ f (W i) (h i) (L i) (z i) 0 (h i) base →
    L i * (meanAt α γ f (h i) (L i) (z i) v fit - meanAt α γ f (h i) (L i) (z i) 0 base +
      totalInc F f α γ (L i) (z i) v S) ≤ ε * PressurePair.width γ f S z L i

theorem slack (reg : Regime atTop N L h W) (hA : 0 < MarkedRisk.amplitude γ f S)
    (z : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, h i * L i ≤ ε/2 * PressurePair.width γ f S z L i := by
  have hl : Tendsto (fun i => h i * L i) atTop (𝓝 0) := by
    simpa only [rpow_one] using reg.h_pow zero_lt_one 1
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos he))] with i hi
  exact hi.le.trans (le_mul_of_one_le_right (half_pos he).le <|
    (le_add_of_nonneg_right (abs_nonneg _)).trans (dominates hA z L i))

theorem compare_iff (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    Compare F f S α γ N W h L z v ↔ Selected F f S α γ N W h L z v := by
  have hA := MarkedRisk.positive hf P hs γ
  have small := slack reg hA z
  constructor
  · intro ht ε he
    filter_upwards [ht _ (half_pos he),small ε he,reg.level.eventually (eventually_gt_atTop 0),
      bounds reg hf P ha hg,eventually_pick reg hf P ha hg] with i hi he' hl hb hu fit base hr hs
    obtain ⟨hv,_⟩ := hr.sandwich hf hg hu.1 (hb _ _)
    obtain ⟨_,h₀⟩ := hs.sandwich hf hg hu.1 (hb _ _)
    unfold discrepancy changeAt V at hi
    linarith only [hi,he',mul_le_mul_of_nonneg_left hv hl.le,mul_le_mul_of_nonneg_left h₀ hl.le]
  intro ht ε he
  filter_upwards [ht _ (half_pos he),small ε he,reg.level.eventually (eventually_gt_atTop 0),
    bounds reg hf P ha hg,eventually_pick reg hf P ha hg,reg.pos] with i hi he' hl hb hu hh
  obtain ⟨fit,hr⟩ := hu.2 (z i) v _ hh
  obtain ⟨base,hs⟩ := hu.2 (z i) 0 _ hh
  obtain ⟨_,hv⟩ := hr.sandwich hf hg hu.1 (hb _ _)
  obtain ⟨h₀,_⟩ := hs.sandwich hf hg hu.1 (hb _ _)
  unfold discrepancy changeAt V
  linarith only [hi _ _ hr hs,he',mul_le_mul_of_nonneg_left hv hl.le,mul_le_mul_of_nonneg_left h₀ hl.le]

end OracleCount.Penalised.Extreme.Fast.PressureTransfer
