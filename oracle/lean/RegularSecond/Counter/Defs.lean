module

public import RegularSecond.Values.WaveSums

/-! # Waves with a logarithmic loss at the half-Hölder endpoint -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter

def amp (n : ℕ) : ℝ := log n / (n:ℝ) ^ (3/2:ℝ)

def wk (n : ℕ) := Values.waveSlope (amp n) (2*n)

def series (N : ℕ → ℕ) (x : ℝ) := 1/4 + ∑' i, wk (N i) x

end OracleCount.RegularSecond.Counter
