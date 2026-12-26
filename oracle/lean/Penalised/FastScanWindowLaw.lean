module
public import Penalised.FastScanPhysical
public import Penalised.FastScanDensityClock
public import Penalised.FastScanAggregate
import Mathlib.Tactic

/-! Physical tile experiment on each labelled slice of the actual iid
sample. There is no conditioning on the height of a rare scan. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanWindowLaw
open MeasureTheory ProbabilityTheory Filter Topology Set Real GeneralPilot HaarRisk
open ScanPhysical ScanSlice ScanDensityClock ScanHungarian ScanTransfer ScanClock ScanPower
open OracleCount.Penalised.Local

variable {n : ℕ} {A : Finset (Fin n)} {f F : ℝ → ℝ} {h y τ σ C c : ℝ}

theorem physical (hf : H1Density f) (H : Tile (ext f) F y h τ)
    (hy : 0 ≤ y) (hz : y+h*τ ≤ 1) (hσ : |σ| = 1) :
    Location f y (y+h*τ) h τ (ScanDensityClock.mass (ext f) y h τ) (ScanDensityClock.weight H σ) :=
  ⟨hf,hy,le_add_of_nonneg_right (mul_nonneg H.scale.le H.length.le),hz,
    H.mass_pos,H.scale,H.mass_eq,fun _ ht => H.mem ht,fun _ ht => time_eq H hσ ht⟩

/-- All the product-law and coupling conclusions use this same measure.
The rightmost quantile and the half-open physical window match the
strict-left convention even at a random location. -/
theorem couple (hk : UniformKMT C c) (hf : H1Density f) (H : Tile (ext f) F y h τ)
    (hy : 0 ≤ y) (hz : y+h*τ ≤ 1) (hσ : |σ| = 1) (hA : 0 < A.card) :
    let p := ScanDensityClock.mass (ext f) y h τ
    let G := ScanDensityClock.weight H σ
    let ν := ScanPhysical.window f y (y+h*τ) A
    ∃ P : Measure (Input A.card), Experiment G τ C c P ∧
      MeasurePreserving (obs A f y p) (ν.prod P)
        ((iidLaw (densLaw f) n).restrict (slice (Ico y (y+h*τ)) A)) ∧
      (∀ a, ∀ ha : 0 < a, MeasurePreserving
        (fun ω : Space A => (ω.1,pair ha τ ω.2)) (ν.prod P)
        (ν.prod (wiener.prod wiener))) ∧
      ∀ᵐ ω ∂ν.prod P,
        Fit G τ σ (n*h*ext f y) (n*p) ω.2 (observed (obs A f y p ω) (ext f y) σ y h) ∧
        ∀ x, x ≤ y ∨ y+h*τ ≤ x →
          leftCDF (obs A f y p ω) x = leftCDF (dummy A f y p ω.1) x := by
  have := hf.prob
  obtain ⟨P,he⟩ := construct (ScanDensityClock.weight H σ) hk H.length (time_one H hσ) hA
  have hl := physical hf H hy hz hσ
  exact ⟨P,he,observables hl he,fun _ ha => motion _ he ha,
    (realised hl he hA H.start hσ).and (ScanPhysical.outside hl he)⟩

end OracleCount.Penalised.Extreme.Fast.ScanWindowLaw
