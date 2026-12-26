module

public import RegularSecond.Aggregate.Core
public import RegularSecond.GoalsFormula

/-! # The frozen empirical unit-interval criterion -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

def resolutions : Finset ℝ :=
  {1/10, 1/5, 3/10, 2/5, 1/2, 13/20, 4/5, 1, 5/4, 3/2, 7/4, 2, 5/2, 3, 4, 5, 6, 8}

def cells (n : ℕ) (c : ℝ) : ℕ := ⌈c * (n:ℝ) ^ (1/4 : ℝ)⌉₊

/-- Divide each repeated component's weight by its multiplicity. -/
def globalWeight : Weight ℝ := fun n X c =>
  let J := cells n c
  let tr := (∑ i, GeneralPilot.hatKernel J (X i) (X i)) / n
  let sq := (∑ i, splinePilot J X (X i)) / n
  let cv := (2 * tr - (n + 1 : ℝ) * sq) / (n - 1 : ℝ)
  exp (-(n * (cv + 1) + 2 * min (J : ℝ) (2 * (n : ℝ) ^ (1/4 : ℝ))) / 4) /
    (resolutions.filter fun d => cells n d = J).card

def globalScore : Score :=
  mix resolutions (fun c n => splineCrit (cells n c)) globalWeight

theorem resolution_pos {c : ℝ} (hc : c ∈ resolutions) : 0 < c := by
    simp only [resolutions, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem global_exact (single : ExactChoiceUnit) {f f' : ℝ → ℝ} (hf : UnitDensity f f') :
    Exact f globalScore := by
  have pos (n : ℕ) (X : Fin n → ℝ) (c : ℝ) (hc : c ∈ resolutions) :
      0 < globalWeight n X c := by
    have h : 0 < (resolutions.filter fun d => cells n d = cells n c).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    exact div_pos (exp_pos _) (by exact_mod_cast h)
  apply exact_mix
  · have h1 : (1:ℝ) ∈ resolutions := by simp [resolutions]
    exact fun n X => ⟨fun c hc => (pos n X c hc).le, 1, h1, pos n X 1 h1⟩
  · intro c hc
    exact single f f' c hf (resolution_pos hc)

def triangle (w j : ℕ) (x : ℝ) : ℝ :=
  let t := fun y : ℝ => max 0 (1 - |64 * y - j| / w)
  let a := ∫ y in (0:ℝ)..1, t y
  (t x - a) / √(∫ y in (0:ℝ)..1, (t y - a)^2)

def distance {n : ℕ} (m : ℕ) (X : Fin n → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (hist (1 / m) 0 X x - g x)^2

def auxiliary : Score := fun n m X =>
  exp (1/2) * distance m X (fun _ => 1) +
  ∑ w ∈ ({2,4,6,8,10} : Finset ℕ),
    let step := max 1 (w / 4)
    let centers := Finset.range (64 / step + 1)
    ∑ j ∈ centers,
      let h := triangle w (j * step)
      let a := (∑ i, h (X i)) / n
      let b := (∑ i, h (X i)^2) / n
      let cost := n * (2*b - (n + 1 : ℝ)*a^2) / (n - 1 : ℝ)
      if a * √n ≥ 4 then
        exp (-cost/4) / centers.card * distance m X (fun x => 1 + a * h x)
      else 0

def empiricalUnit : Score := fun n m X => globalScore n m X + auxiliary n m X

end OracleCount.RegularSecond.Aggregate
