module
public import GridCounts.StableVisitMaskCompose
public import GridCounts.StableVisitMovedSites
import Mathlib.Tactic

/-! # All partial exchanges of a single sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each height has two possible values. Compare a full exchange of one
masked sample to a second masked sample by counting exactly those
active coordinates on which the masks agree.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {u D K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}

def visitSingleton (n : Fin k) : Set (Fin k) := {n}

theorem visitSingleton_disjoint (k : ℕ) :
    Pairwise (fun l r : Fin k => Disjoint (visitSingleton l) (visitSingleton r)) :=
  fun _ _ h => Set.disjoint_singleton.mpr h

def VisitScheme.flipAt (S : VisitScheme k) (D : ℝ) (f : Fin k → Bool) :=
  (S.restrict (visitMask visitSingleton f)).swap D

theorem VisitScheme.flipAt_height (S : VisitScheme k) (D : ℝ) (f : Fin k → Bool)
    (v : Fin k → ℝ) (n : Fin k) :
    visitHeights (S.flipAt D f v) n =
      if f n then visitHeights (S.swap D v) n else visitHeights v n := by
  have h := visitMask_mem (visitSingleton_disjoint k) f (a:=n)
    (show n ∈ visitSingleton n from rfl)
  rw [flipAt,restrict_heights,swap,visitLift_heights]
  cases hf : f n <;> simp [visitExchange,h,hf]

theorem VisitScheme.flipAt_all (S : VisitScheme k) (D : ℝ) (v : Fin k → ℝ) :
    S.flipAt D (fun _ => true) v = S.swap D v := by
  apply (visitHeights_bijective k).1
  funext n
  simp [flipAt_height]

theorem VisitScheme.swap_flipAt (S : VisitScheme k) (D : ℝ) (f : Fin k → Bool)
    (v : Fin k → ℝ) :
    S.swap D (S.flipAt D f v) = S.flipAt D (fun i => !(f i)) v := by
  rw [← flipAt_all]
  unfold flipAt
  rw [swap_masks _ (visitSingleton_disjoint k)]
  simp

def VisitScheme.weight (S : VisitScheme k) (D : ℝ) (v : Fin k → ℝ) (i : Fin k) : ℝ :=
  if visitHeights v i = visitHeights (S.swap D v) i then 0 else 1

theorem VisitScheme.flipAt_distance (S : VisitScheme k) (D : ℝ) (v : Fin k → ℝ)
    (f g : Fin k → Bool) :
    ((visitChanges (S.swap D (S.flipAt D f v)) (S.flipAt D g v)).card:ℝ) =
      ∑ i, if f i = g i then S.weight D v i else 0 := by
  rw [swap_flipAt]
  unfold visitChanges
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rw [flipAt_height,flipAt_height]
  by_cases h : visitHeights v i = visitHeights (S.swap D v) i
  · simp [weight,h]
  cases f i <;> cases g i <;> simp [weight,h,Ne.symm h]

theorem VisitScheme.flipAt_weight (S : VisitScheme k) (D : ℝ) (v : Fin k → ℝ)
    (f : Fin k → Bool) :
    ∑ i, (S.weight D v i)^2 =
      ((visitChanges (S.flipAt D f v) (S.swap D (S.flipAt D f v))).card:ℝ) := by
  have he : ∀ x y : Fin k → ℝ, visitChanges x y = visitChanges y x :=
    fun _ _ => filter_congr fun _ _ => ne_comm
  rw [he,flipAt_distance]
  simp only [ite_true]
  refine sum_congr rfl fun i _ => ?_
  unfold weight
  split <;> norm_num

end OracleCount.GridCone
