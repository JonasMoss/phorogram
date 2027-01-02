module
public import RegularSecond.Counter.RegularTail
public import RegularSecond.LineValues.LowParts

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter

structure Bump (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  supp : ∀ x ∉ Icc (1/4:ℝ) (1/2), ψ x = 0
  nonneg : ∀ x, 0 ≤ ψ x
  pos : 0 < ∫ x, ψ x

def coeff (N : ℕ) : ℝ := amp N / (2 * π * N)
def inc (ψ : ℝ → ℝ) (N : ℕ) := LineValues.waveR (coeff N) ψ (deriv ψ) (2*N)
def incD (ψ : ℝ → ℝ) (N : ℕ) :=
  LineValues.waveR' (coeff N) ψ (deriv ψ) (deriv (deriv ψ)) (2*N)

def lineF (g ψ : ℝ → ℝ) (N : ℕ → ℕ) (x : ℝ) := g x + ∑' i, inc ψ (N i) x
def lineD (g' ψ : ℝ → ℝ) (N : ℕ → ℕ) (x : ℝ) := g' x + ∑' i, incD ψ (N i) x

def LineFractional (v : ℝ → ℝ) (σ : ℝ) : Prop :=
  Integrable (fun p : ℝ × ℝ => (v p.1 - v p.2)^2 / |p.1-p.2| ^ (1+2*σ)) (volume.prod volume)

end OracleCount.RegularSecond.Counter
