module
public import Penalised.FastPressureGrid
import Mathlib.Tactic

/-! Exact count stability for finite Gaussian menus, including data with tied scores. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshTies
open Real MeasureTheory Set Filter Topology MarkedBase PressureGrid PressureGaussian
open scoped Classical

variable {m : ℕ} (A : Grid m)

/-- An exchange preserving total count and total score preserves the
count of each least-count optimiser separately. -/
theorem exchange {x y : Vec m} {D E : Bins} (hd : D ∈ A.menu) (he : E ∈ A.menu)
    (h : PressureGrid.gain A x (select A x) + PressureGrid.gain A y (select A y) ≤ PressureGrid.gain A x D + PressureGrid.gain A y E)
    (hk : D.card + E.card ≤ (select A x).card + (select A y).card) :
    (select A x).card = D.card ∧ (select A y).card = E.card := by
  have h₁ := (winner A).best x _ hd
  have h₂ := (winner A).best y _ he
  have h₃ := least A x D hd (by linarith)
  have h₄ := least A y E he (by linarith)
  omega

/-- Cross scores at the two winning partitions are sufficient. -/
theorem same {x y : Vec m}
    (hx : PressureGrid.gain A x (select A x) = PressureGrid.gain A y (select A x))
    (hy : PressureGrid.gain A x (select A y) = PressureGrid.gain A y (select A y)) :
    PressureGrid.rate A x = PressureGrid.rate A y := by
  have h := exchange A ((winner A).mem y) ((winner A).mem x)
    (x := x) (y := y) (by linarith) (by omega)
  unfold PressureGrid.rate
  rw [h.1]

def Avoids (U : Set ℝ) (D : Bins) : Prop :=
  ∀ e ∈ D, e.1 ∉ U ∧ e.2 ∉ U

theorem gain_eq {x y : Vec m} {U : Set ℝ} {D : Bins}
    (hp : ∀ r ∉ U, path A x r = path A y r) (hd : Avoids U D) :
    PressureGrid.gain A x D = PressureGrid.gain A y D := by
  apply Finset.sum_congr rfl
  intro e he
  simp only [LongResponse.Interlace.edge,hp _ (hd e he).1,hp _ (hd e he).2]

theorem unchanged {x y : Vec m} {U : Set ℝ} (hp : ∀ r ∉ U, path A x r = path A y r)
    (hx : Avoids U (select A x)) (hy : Avoids U (select A y)) :
    PressureGrid.rate A x = PressureGrid.rate A y :=
  same A (gain_eq A hp hx) (gain_eq A hp hy)

theorem measurable_avoid (U : Set ℝ) :
    MeasurableSet {x | Avoids U (select A x)} := by
  have hm := (winner A).obs (fun _ D => if Avoids U D then (1:ℝ) else 0)
    (fun _ => measurable_const)
  convert hm (measurableSet_singleton (1:ℝ)) using 1
  ext z
  by_cases h : Avoids U (select A z) <;> simp [h]

end OracleCount.Penalised.Extreme.Fast.RefreshTies
