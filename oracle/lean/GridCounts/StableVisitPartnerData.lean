module
public import GridCounts.StableVisitListMarked
import Mathlib.Tactic

/-! # What two marked samples have in common

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A single exceptional set of marked heights works for all groups,
even groups chosen after finding the partner. Both directions use
the same exceptional sites.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {u D K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}
variable {b V : ℝ} {A : (Fin k → ℝ) → Finset (Fin k) → Prop}

variable {P R : Finset (Fin k)} {w : Fin k → ℝ}

def VisitScheme.partners (S : VisitScheme k) (D b : ℝ) (v w : Fin k → ℝ)
    (P R : Finset (Fin k)) : Prop :=
  ∃ f, S.flipAt D f v = w ∧ ((visitMiss P R f).card:ℝ) < b

theorem VisitScheme.partners.symm (h : S.partners D b v w P R) : S.partners D b w v R P := by
  obtain ⟨f,rfl,hc⟩ := h
  refine ⟨f,(S.restrict _).involutive _ _,?_⟩
  rwa [visitMiss,union_comm]

theorem VisitScheme.partners.data (h : S.partners D b v w P R)
    (hv : S.fits u D K J H κ v) :
    (∀ i ∉ S.sites, visitHeights v i = visitHeights w i) ∧
    ∃ Z : Finset (Fin k), (Z.card:ℝ) < b ∧ ∀ i ∈ P ∪ R, i ∉ Z →
      ∀ U, S.record D U w i = (S.record D U v i).swap := by
  obtain ⟨f,rfl,hc⟩ := h
  constructor
  · intro i hi
    simp [flipAt,S.restrict_heights,visitExchange,hi]
  refine ⟨_,hc,?_⟩
  intro i hi hn U
  have hf : f i = true := Bool.eq_true_of_not_eq_false (fun he => hn (mem_filter.mpr ⟨hi,he⟩))
  have hh := hv.record_swap (visitSingleton_disjoint k) f i i
  rw [ite_eq_left hf] at hh
  by_cases hm : i ∈ U
  · simpa [flipAt,record,visitSingleton,hm] using hh
  simp [record,hm]

theorem VisitScheme.has_partner (h : v ∉ S.unpaired D b A) (hp : A v P) :
    ∃ w R, A w R ∧ S.partners D b v w P R := by
  have hn : ¬ ∀ f R, A (S.flipAt D f v) R → b ≤ ((visitMiss P R f).card:ℝ) :=
    fun hh => h ⟨P,hp,hh⟩
  push Not at hn
  obtain ⟨f,R,hr,hc⟩ := hn
  exact ⟨_,R,hr,f,rfl,hc⟩

end OracleCount.GridCone
