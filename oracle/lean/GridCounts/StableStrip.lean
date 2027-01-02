module
public import GridCounts.StableOrderCriterion
import Mathlib.Tactic

/-! # An empty strip around a piece of a path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A strip is empty when no unused lattice site in it lies close to
the path. A nearby rival that misses every knot in this piece has
to skip the whole strip. It can then profit from a central split.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def stripHole (u H D : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j a c b : ℕ) : Prop :=
  a < c ∧ c < b ∧ b ≤ j ∧ x a+D ≤ x c ∧ x c+D ≤ x b ∧
    ∀ i, a ≤ i → i < b → i ∉ sideBins W u H x j

/-- No common knot on this piece. At each knot of either path,
the other path's chord differs in height by at most H. -/
def stripRun (H : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ i, a ≤ i → i ≤ b → ∃ n < m, y n < x i ∧ x i < y (n+1) ∧
    |W (x i) - splitChord W (x i) (y n) (y (n+1))| ≤ H) ∧
  ∀ i, a ≤ i → i < b → ∀ n ≤ m, x i < y n → y n < x (i+1) →
    |W (y n) - splitChord W (y n) (x i) (x (i+1))| ≤ H

variable {l r u H D : ℝ} {x y : ℕ → ℝ} {W : ℝ → ℝ} {a b c i j m M : ℕ}

theorem stripRun.restrict (h : stripRun H W x a b y m)
    {v z : ℕ} (hv : a ≤ v) (hz : z ≤ b) : stripRun H W x v z y m :=
  ⟨fun i hi hj => h.1 i (hv.trans hi) (hj.trans hz),
    fun i hi hj => h.2 i (hv.trans hi) (hj.trans_le hz)⟩

theorem stripHole.skip (hx : Route (latticeSites 0 u) l r x j)
    (hy : Route (latticeSites 0 u) l r y m) (hu : 0 < u)
    (hole : stripHole u H D W x j a c b) (hrun : stripRun H W x a b y m) :
    ∃ n < m, y n+D ≤ x c ∧ x c+D ≤ y (n+1) ∧
      |W (x c) - splitChord W (x c) (y n) (y (n+1))| ≤ H := by
  obtain ⟨hac,hcb,hbj,h₁,h₂,hclear⟩ := hole
  have hab := hac.trans hcb
  obtain ⟨n,hn,hl,hr,_⟩ := hrun.1 a le_rfl hab.le
  have hall (i) (ha : a ≤ i) (hb : i ≤ b) : x i < y (n+1) := by
    induction i, ha using Nat.le_induction with
    | base => exact hr
    | succ i ha ih =>
      have hl' := ih (by omega)
      rcases lt_trichotomy (x (i+1)) (y (n+1)) with h|h|h
      · exact h
      · obtain ⟨k,hk,hkl,hkr,_⟩ := hrun.1 _ (by omega : a ≤ i+1) hb
        rw [h] at hkl hkr
        have h₃ := (hy.mono.lt_iff_lt hk.le hn).mp hkl
        have h₄ := (hy.mono.lt_iff_lt hn hk).mp hkr
        omega
      have hz := hy.mem _ hn
      have hij : i < j := lt_of_lt_of_le hb hbj
      have h₃ := lattice_sep 0 hu _ (hx.mem _ hij.le) _ hz hl'
      have h₄ := lattice_sep 0 hu _ hz _ (hx.mem _ hij) h
      exact (hclear i ha hb (mem_filter.mpr ⟨mem_range.mpr hij,le_rfl,y (n+1),
        ⟨hz,by constructor <;> linarith only [h₃,h₄]⟩,hrun.2 i ha hb _ hn hl' h⟩)).elim
  have hleft := hl.trans (hx.mono (by omega : a ≤ j) (by omega : c ≤ j) hac)
  obtain ⟨k,hk,hkl,hkr,hclose⟩ := hrun.1 c hac.le hcb.le
  have h₃ := (hy.mono.lt_iff_lt hk.le hn).mp (hkl.trans (hall c hac.le hcb.le))
  have h₄ := (hy.mono.lt_iff_lt hn.le hk).mp (hleft.trans hkr)
  obtain rfl : k = n := by omega
  have hright := hall b hab.le le_rfl
  exact ⟨_,hk,by linarith only [hl,h₁],by linarith only [hright,h₂],hclose⟩

end OracleCount.GridCone
