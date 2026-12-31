module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Measurable optimality for each encoded route

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Optimality compares continuous costs against every competing route.
Encoding the successive widths preserves all vertices used in these tests.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem measurableSet_visitBridgeOpt (k : ℕ) (u β : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    MeasurableSet {p | BridgeOpt k u β p x j} := by
  let S := latticeSites 0 u
  let F (p : Path × Path) := fee (linePath p) id (linePrice u β)
  have hc (y : ℕ → ℝ) (m : ℕ) : Continuous (fun p => pathCost (F p) y 0 m) := by
    unfold pathCost F fee energy linePath
    fun_prop
  let E := ⋂ (y : ℕ → ℝ) (m : ℕ) (_ : Route S 0 (u*k) y m),
    {p | pathCost (F p) x 0 j ≤ pathCost (F p) y 0 m}
  have he : IsClosed E := isClosed_iInter fun y => isClosed_iInter fun m =>
    isClosed_iInter fun _ => isClosed_le (hc x j) (hc y m)
  refine ((MeasurableSet.const (Route S 0 (u*k) x j)).inter he.measurableSet).congr ?_
  ext p
  simp only [mem_inter_iff,mem_ofPred_eq,E,mem_iInter,BridgeOpt,bestPath_bridgeField]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx.left,hx.right,hx.mem,hx.inc,?_⟩
    intro y m hl hr hm hi
    exact h y m ⟨hl.trans hx.left,hr.trans hx.right,hm,hi⟩
  rintro ⟨hl,hr,hx⟩
  exact ⟨hx.route hl hr,fun y m hy =>
    hx.best y m (hy.left.trans hl.symm) (hy.right.trans hr.symm) hy.mem hy.inc⟩

theorem visitBridgeOpt_decode {k j : ℕ} {u β : ℝ} {p : Path × Path} {x : ℕ → ℝ}
    (hu : 0 < u) (hx : BridgeOpt k u β p x j) :
    ∃ f : Fin j → Fin k, BridgeOpt k u β p (decodeWidth u f) j ∧
      ∀ i ≤ j, x i = decodeWidth u f i := by
  obtain ⟨hl,hr,hb⟩ := hx
  obtain ⟨f,hf⟩ := encodeWidth hu (hb.route hl hr)
  have ha := hf 0 (Nat.zero_le _)
  have hz := hf j le_rfl
  refine ⟨f,⟨ha.symm.trans hl,hz.symm.trans hr,?_,?_,?_⟩,hf⟩
  · intro i hi
    rw [← hf i hi]
    exact hb.mem i hi
  · intro i hi
    rw [← hf i hi.le,← hf _ hi]
    exact hb.inc i hi
  intro y m h₀ h₁ hm hi
  refine le_trans (le_of_eq ?_) (hb.best y m (h₀.trans ha.symm) (h₁.trans hz.symm) hm hi)
  refine Finset.sum_congr rfl ?_
  intro i h
  have hj := (Finset.mem_Ico.mp h).2
  rw [hf i hj.le,hf _ hj]

end OracleCount.GridCone
