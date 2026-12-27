module

public import Count.BufferPatch
import Mathlib.Tactic

/-! # Block tests for the free fit

Definitions for oracle/notes/knot-stein.md, "Why preassigned trees miss the free optimum".
Times, including the arguments of the centred path, are in global coordinates. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free

abbrev Piece (l r : ℝ) (D : Bins) := Patch (fun _ => True) l r D

def Valid (δ L : ℝ) (B : Bins) : Prop :=
  Piece 0 L B ∧ ∀ e ∈ B, δ ≤ e.2 - e.1

def energy (Y : ℝ → ℝ) (l r : ℝ) : ℝ := (Y r - Y l)^2 / (r-l)

def score (Y : ℝ → ℝ) (p : ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, (energy Y e.1 e.2 - p)

def flat (Y : ℝ → ℝ) (a t : ℝ) := Y t - Y a - a*(t-a)

def Center (a δ c : ℝ) : Prop :=
  c = a + 5*δ ∨ c = a + 25*δ/2 ∨ c = a + 20*δ

/-- The parts of the three-tent event used by the improvement argument. -/
structure Success (Y : ℝ → ℝ) (a δ A : ℝ) : Prop where
  bound : ∀ t, a ≤ t → t ≤ a+26*δ → |flat Y a t| ≤ A+1
  peak : ∀ c, Center a δ c → A-1 ≤ flat Y a c
  quiet : ∀ c, Center a δ c → ∀ t, δ/16 ≤ |t-c| → |t-c| ≤ 3*δ → |flat Y a t| ≤ 1

structure Site (a δ : ℝ) where
  l : ℝ
  x : ℝ
  r : ℝ
  ha : a ≤ l
  hl : δ ≤ x-l
  hr : δ+δ/20 ≤ r-x
  hb : r ≤ a+26*δ

def jump {a δ : ℝ} (Y : ℝ → ℝ) (s : Site a δ) :=
  (flat Y a s.x - flat Y a s.l)/(s.x-s.l) -
    (flat Y a s.r - flat Y a s.x)/(s.r-s.x)

/-- The test deliberately does not condition on the heights or success. -/
def Missing {a δ : ℝ} (Y : ℝ → ℝ) (s : Site a δ) (A ε : ℝ) : Prop :=
  |jump Y s| < Real.sqrt ε ∨ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ δ/20 →
      σ * (Y (s.x+u) - Y s.x - ((s.x+u)^2-s.x^2)/2) -
        (26*δ+2*(A+1)/δ)*u ≤ Real.sqrt ε/2

end OracleCount.Knot.Free
