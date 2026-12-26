module

public import PseudoRegular.RunSum
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

structure Widths (T k K : ℕ) (ε η W ρ d : ℝ) : Prop where
  wp : 0 < W
  rp : 0 < ρ
  dp : 0 < d
  wle : 100*W ≤ η
  rle : 4*ρ ≤ ε*W
  dle : 2*d ≤ ε*ρ
  fine : 1 ≤ ε*d*k
  count : T/ρ ≤ (K:ℝ)

def oscCost (ε W ρ d ω₁ ω₂ ω₃ : ℝ) :=
  8*ω₁/(ε*(W/2)^2) + 8*ω₂/(ε*ρ^2) + 8*ω₃/(ε*d^2)

def OscOn (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (a b U h ω : ℝ) : Prop :=
  ∀ x y, a ≤ x → y ≤ b → y-x ∈ Icc (0:ℝ) (h*U) → n * massErr f X x y ^ 2 ≤ ω*U

def runV {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (θ : ℝ) (N T k K J i : ℕ) :=
  SharpRisk.opt (fun x y => runEdge (blockCost f X N (T*k*K.factorial) J) x y + θ)
    (i*K.factorial)

end OracleCount.PseudoRegular
