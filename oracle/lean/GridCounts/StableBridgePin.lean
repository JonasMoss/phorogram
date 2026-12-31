module
public import GridCounts.JumpNear
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Subtracting the endpoint chord in a signed Gaussian window

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The pinned field on [0,r] is the increment process minus its
endpoint chord. Its fee differs by a telescoping term, including
at nonzero prices. This connects the path convention of
oracle/notes/micro-bridge.md §1 to the finite lattice.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def bridgeField (W : ℝ → ℝ) (r s : ℝ) := W s - W 0 - (W r - W 0)/r*s

theorem bridgeField_ends (W : ℝ → ℝ) (r : ℝ) :
    bridgeField W r 0 = 0 ∧ bridgeField W r r = 0 := by
  simp only [bridgeField,mul_zero,sub_self]
  by_cases h : r = 0
  · simp [h]
  simp [div_mul_cancel₀ _ h]

variable {S : Set ℝ} {l r u β : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j n : ℕ}
  {p : Path × Path}

theorem pathCost_bridgeField (W : ℝ → ℝ) (r β : ℝ) (hx : ∀ i < j, x i < x (i+1)) :
    let v := (W r - W 0)/r
    let b := fun s => v^2*s - 2*v*W s
    pathCost (fee (bridgeField W r) id β) x 0 j =
      pathCost (fee W id β) x 0 j + (b (x j) - b (x 0)) := by
  intro v b
  unfold pathCost
  rw [← sum_Ico_sub (fun i => b (x i)) (Nat.zero_le j),← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hw := sub_pos.mpr (hx i (mem_Ico.mp hi).2)
  simp only [fee,energy,bridgeField,b,v]
  generalize (W r - W 0)/r = w
  field_simp
  ring

theorem bestPath_bridgeField :
    BestPath S (fee (bridgeField W r) id β) x j ↔ BestPath S (fee W id β) x j := by
  constructor
  · intro hx
    refine ⟨hx.mem,hx.inc,?_⟩
    intro y m hl hr hm hi
    have h := hx.best y m hl hr hm hi
    rw [pathCost_bridgeField W r β hx.inc,pathCost_bridgeField W r β hi,hl,hr,
      add_le_add_iff_right] at h
    exact h
  · intro hx
    refine ⟨hx.mem,hx.inc,?_⟩
    intro y m hl hr hm hi
    rw [pathCost_bridgeField W r β hx.inc,pathCost_bridgeField W r β hi,hl,hr]
    exact add_le_add_left (hx.best y m hl hr hm hi) _

def BridgeOpt (n : ℕ) (u β : ℝ) (p : Path × Path) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  x 0 = 0 ∧ x j = u*n ∧ BestPath (latticeSites 0 u)
    (fee (bridgeField (linePath p) (u*n)) id (linePrice u β)) x j

theorem bridgeOpt_attained (hn : 0 < n) (hu : 0 < u) (β : ℝ) (p : Path × Path) :
    ∃ x, BridgeOpt n u β p x (lineBins n u β p) := by
  obtain ⟨x,hx,hx',hb⟩ := lineBins_attained hn hu β p
  exact ⟨x,hx,hx',bestPath_bridgeField.mpr hb⟩

theorem BridgeOpt.bracket (hx : BridgeOpt n u β p x j) (hn : 0 < n) (hu : 0 < u)
    {a b : ℝ} (ha : a < β) (hb : β < b) :
    lineBins n u b p ≤ j ∧ j ≤ lineBins n u a p := by
  obtain ⟨y,hy,hy',hy''⟩ := bridgeOpt_attained hn hu a p
  obtain ⟨z,hz,hz',hz''⟩ := bridgeOpt_attained hn hu b p
  exact ⟨hx.2.2.count_antitone hz'' (hx.1.trans hz.symm) (hx.2.1.trans hz'.symm)
    (mul_lt_mul_of_pos_right hb (by positivity)),
    hy''.count_antitone hx.2.2 (hy.trans hx.1.symm) (hy'.trans hx.2.1.symm)
    (mul_lt_mul_of_pos_right ha (by positivity))⟩

end OracleCount.GridCone
