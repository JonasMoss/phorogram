module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Compact

/-! Real cuts in local coordinates. The empty tiling is used only at horizon zero. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

abbrev Path := C(ℝ, ℝ)
abbrev Bin := ℝ × ℝ

inductive Tiles : ℝ → ℝ → List Bin → Prop
  | nil (a : ℝ) : Tiles a a []
  | cons {a b c : ℝ} {l : List Bin} (hab : a + 1 ≤ b) (tail : Tiles b c l) :
      Tiles a c ((a,b)::l)

def total (F : Bin → ℝ) (l : List Bin) := (l.map F).sum

def bias (θ : ℝ) (e : Bin) := θ^2 * (e.2-e.1)^3 / 12

def noise (W : Path) (e : Bin) := (W e.2 - W e.1)^2 / (e.2-e.1)

def cross (W : Path) (θ : ℝ) (e : Bin) :=
  θ * ((e.2-e.1) * (W e.1 + W e.2) / 2 - ∫ x in e.1..e.2, W x)

def risk (W : Path) (θ : ℝ) (e : Bin) := bias θ e + noise W e

def cost (W : Path) (θ p q : ℝ) (e : Bin) :=
  (1+q) * bias θ e - (1-q) * noise W e + 2 * cross W θ e + p

def shift (n : ℕ) (W : Path) : Path :=
  ⟨fun x => W (max x 0 + n) - W n, by fun_prop⟩

def osc (W : Path) : ℝ := ⨆ x : Icc (0:ℝ) 1, |W x - W 0|

end OracleCount.Penalised.Local
