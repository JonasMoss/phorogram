module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The error in the comparison of two windows

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Here p is the
mass of their union, m is a smoothing weight, d a smoothing width,
B a bound on inside scores and M a bound on outside second moments.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def localError (n : ℕ) (p m d B M : ℝ) : ℝ :=
  2 * ((2 / (n:ℝ)) * ((n:ℝ) * p) + (2 / √((n:ℝ) / 2 * m)) *
    (2 + (√((n:ℝ)*p*(2*B^2+2*M)) + √((n:ℝ)*p*(2*B^2+2*M))) / d)) + p

theorem localError_mono {n : ℕ} {p q m d B M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (h : p ≤ q) :
    localError n p m d B M ≤ localError n q m d B M := by
  unfold localError
  gcongr

end OracleCount.GridCone
