module
public import GridCounts.StableVisitMask
public import GridCounts.StableVisitPayload
import Mathlib.Tactic

/-! # Reading the two strips independently in disjoint groups

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Record every contact in a group and its signed residual relative
to the appropriate chord. The exterior record and all the centers
remain fixed. A chosen group exchanges the two entire records.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι : Type*} {k : ℕ} {D u K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}
  {U : ι → Set (Fin k)}

def VisitScheme.exterior (S : VisitScheme k) (v : Fin k → ℝ) (i : Fin k) : ℝ :=
  if i ∈ S.sites then 0 else visitHeights v i

def VisitScheme.record (S : VisitScheme k) (D : ℝ) (U : Set (Fin k))
    (v : Fin k → ℝ) (i : Fin k) : Option ℝ × Option ℝ :=
  let z := visitHeights v
  if i ∈ S.sites ∩ U then (visitPayload (2*D^2) (S.left z i) (z i),
    visitPayload (2*D^2) (S.right z i) (z i)) else (none,none)

def visitMask (U : ι → Set (Fin k)) (f : ι → Bool) : Set (Fin k) :=
  {i | ∃ a, i ∈ U a ∧ f a = true}

theorem visitMask_mem (hd : Pairwise (fun a b => Disjoint (U a) (U b)))
    (f : ι → Bool) {a : ι} {i : Fin k} (hi : i ∈ U a) :
    i ∈ visitMask U f ↔ f a = true := by
  refine ⟨?_,fun h => ⟨a,hi,h⟩⟩
  rintro ⟨b,hb,h⟩
  have he : a = b := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) hi hb
  exact he.symm ▸ h

theorem VisitScheme.exterior_swap (S : VisitScheme k) (V : Set (Fin k)) (D : ℝ) (v : Fin k → ℝ) :
    S.exterior ((S.restrict V).swap D v) = S.exterior v := by
  funext i
  by_cases hi : i ∈ S.sites <;> simp [exterior,hi,restrict_heights,visitExchange]

theorem VisitScheme.fits.record_swap (h : S.fits u D K J H κ v)
    (hd : Pairwise (fun a b => Disjoint (U a) (U b))) (f : ι → Bool) (a : ι) (i : Fin k) :
    S.record D (U a) ((S.restrict (visitMask U f)).swap D v) i =
      if f a then (S.record D (U a) v i).swap else S.record D (U a) v i := by
  obtain ⟨hl,hr⟩ := S.fixed_centers (visitMask U f) D v
  by_cases hi : i ∈ S.sites ∩ U a
  · have hg := h.gap hi.1
    have hm := visitMask_mem hd f hi.2
    simp only [VisitScheme.record,hi,ite_true,hl,hr]
    simp only [S.restrict_heights,visitExchange,
      Set.mem_inter_iff,hi.1,true_and,hm,hg,and_true]
    cases hf : f a
    · simp
    simp only [ite_true]
    exact Prod.ext (visitPayload_swap hg _).1 (visitPayload_swap hg _).2
  simp [VisitScheme.record,hi]

end OracleCount.GridCone
