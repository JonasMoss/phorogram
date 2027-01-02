module

public import PseudoRegular.ThinRecover
public import PseudoRegular.SkeletonChance
public import PseudoRegular.ZeroHausdorff
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open scoped Topology
variable {k n : ℕ} {x y z c d : ℝ} {Z : Set ℝ}

/-- Consecutive two-bin runs may meet at vertices. -/
def stripCost (u : Fin (k+1) → ℝ) : ℝ :=
  ∑ i : Fin k, (u i.succ - u i.castSucc)^3 / 48

structure PairStrip (Z : Set ℝ) (u : Fin (k+1) → ℝ) : Prop where
  step : ∀ i : Fin k, u i.castSucc < u i.succ
  hit : ∀ i, u i ∈ Z
  mid : ∀ i : Fin k, (u i.castSucc + u i.succ)/2 ∈ Z

variable {u : Fin (k+1) → ℝ}

theorem stripCost_tail (v : Fin (k+1+1) → ℝ) :
    stripCost v = (v (Fin.succ 0) - v 0)^3/48 + stripCost (fun i => v i.succ) := by
  rw [stripCost,Fin.sum_univ_succ]
  rfl

theorem PairStrip.cons (h : PairStrip Z u) (hx : x ∈ Z) (hl : x < u 0)
    (hm : (x+u 0)/2 ∈ Z) : PairStrip Z (Fin.cons (α := fun _ => ℝ) x u) where
  step := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hl
    simpa [Fin.castSucc_succ] using h.step j
  hit := by
    intro i
    exact Fin.cases (by simpa using hx) (fun j => by simpa using h.hit j) i
  mid := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hm
    simpa [Fin.castSucc_succ] using h.mid j

theorem PairStrip.mono (h : PairStrip Z u) : StrictMono u :=
  Fin.strictMono_iff_lt_succ.mpr h.step

theorem ThinStride.pair (hx : x ∈ Z) (hy : y ∈ Z) (hxy : x ≤ y) (hm : (x+y)/2 ∈ Z) :
    ThinStride true Z x y ((y-x)/2) := by
  have hs := ThinStride.single true hm hy (by linarith)
  rw [show y-(x+y)/2 = (y-x)/2 by ring] at hs
  exact hs.extend hx (by ring)

theorem PairStrip.trace (h : PairStrip Z u) :
    ThinTrace true Z k (u 0) (u (Fin.last k)) (stripCost u) := by
  induction k with
  | zero => simp [ThinTrace,stripCost]
  | succ k ih =>
    let v : Fin (k+1) → ℝ := fun i => u i.succ
    have hv : PairStrip Z v :=
      ⟨fun i => h.step i.succ,fun i => h.hit i.succ,fun i => h.mid i.succ⟩
    refine ⟨v 0,_,ThinStride.pair (h.hit 0) (h.hit _) (h.step 0).le (h.mid 0),?_⟩
    rw [stripCost_tail]
    change ThinTrace true Z k (v 0) (v (Fin.last k))
      ((v 0-u 0)^3/48 + stripCost v - (v 0-u 0)*((v 0-u 0)/2)^2/12)
    convert ih hv using 1
    ring

theorem ThinTrace.join {r : Bool} (h : ThinTrace r Z k x y c) (g : ThinTrace r Z n y z d) :
    ThinTrace r Z (k+n) x z (c+d) := by
  induction k generalizing x c with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    simpa using g
  | succ k ih =>
    obtain ⟨a,w,h1,h2⟩ := h
    rw [Nat.succ_add]
    refine ⟨a,w,h1,?_⟩
    convert ih h2 using 1
    ring

end OracleCount.PseudoRegular
