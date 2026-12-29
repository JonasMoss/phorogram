module
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Measurability of the long-detour test

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Index the comparison by pairs of finite edge sets. The statement
that a pair admits routes witnessing the imbalance is deterministic.
Only the two costs and the minimum depend on the sample.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

theorem measurableSet_best_near_pair {S : Set ℝ} {l r : ℝ} (hs : (S ∩ Icc l r).Finite)
    (P : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℕ → Prop) (d : ℝ) :
    MeasurableSet {p | ∃ x y j m, Route S l r x j ∧
      BestPath S (fee (linePath p) id 0) x j ∧ turnNear S l r d (linePath p) y m ∧
      P x y j m} := by
  let T := edgeFamily S l r (fun _ _ => True)
  have : Finite T := (edgeFamily_finite hs _).to_subtype
  let F := fun p => fee (linePath p) id 0
  let V := fun p => sInf (routeCosts S l r (fun _ _ => True) (F p))
  let C (e : T) (p : Path × Path) := ∑ z ∈ e.val, F p z.1 z.2
  let H (e f : T) := ∃ x y j m, Route S l r x j ∧ Route S l r y m ∧
    routeEdges x j = e.val ∧ routeEdges y m = f.val ∧ P x y j m
  have he (p) : (∃ x y j m, Route S l r x j ∧ BestPath S (F p) x j ∧
      turnNear S l r d (linePath p) y m ∧ P x y j m) ↔
      ∃ e f : T, H e f ∧ C e p ≤ V p ∧ C f p ≤ V p + d := by
    constructor
    · rintro ⟨x,y,j,m,hx,hb,hy,hP⟩
      refine ⟨⟨_,x,j,hx,trivial,rfl⟩,⟨_,y,m,hy.1,trivial,rfl⟩,
        ⟨x,y,j,m,hx,hy.1,rfl,rfl,hP⟩,?_,?_⟩
      · exact (hx.sum_edges (F p)).trans_le (hx.optimum_cost hs hb).le
      · exact (hy.1.sum_edges (F p)).trans_le hy.2
    · rintro ⟨e,f,⟨x,y,j,m,hx,hy,h₁,h₂,hP⟩,hc,hd⟩
      unfold C at hc hd
      rw [← h₁,hx.sum_edges] at hc
      rw [← h₂,hy.sum_edges] at hd
      refine ⟨x,y,j,m,hx,⟨hx.mem,hx.inc,?_⟩,⟨hy,hd⟩,hP⟩
      intro z n hz₀ hz₁ hm hi
      have hz : Route S l r z n := ⟨hz₀.trans hx.left,hz₁.trans hx.right,hm,hi⟩
      exact hc.trans ((hx.minimum (P := fun _ _ => True) trivial hs (F p)).2
        (mem_routeCosts.mpr ⟨z,n,hz,trivial,rfl⟩))
  have hF (a b : ℝ) : Measurable (fun p => F p a b) := by
    unfold F fee energy linePath
    fun_prop
  have hv : Measurable V := measurable_routeMinimum hs (fun a _ b _ _ => hF a b) _
  have hc (e : T) : Measurable (C e) := Finset.measurable_sum _ fun z _ => hF z.1 z.2
  change MeasurableSet {p | ∃ x y j m, Route S l r x j ∧ BestPath S (F p) x j ∧
      turnNear S l r d (linePath p) y m ∧ P x y j m}
  simp_rw [he]
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun e => ?_
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun f => (MeasurableSet.const _).inter
    ((measurableSet_le (hc e) hv).inter (measurableSet_le (hc f) (hv.add_const d)))

theorem measurableSet_farGap (k M : ℕ) {u : ℝ} (hu : 0 < u) (d b : ℝ) :
    MeasurableSet (farGap k M u d b) :=
  measurableSet_best_near_pair (sampleSites_finite 0 0 (u*k) hu)
    (fun x y j m => b < |((farKnots M x j y m).card:ℝ) - (farKnots M y m x j).card|) d

end OracleCount.GridCone
