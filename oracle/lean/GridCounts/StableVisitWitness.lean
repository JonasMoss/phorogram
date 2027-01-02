module
public import GridCounts.StableVisitPartnerEnds
import Mathlib.Tactic

/-! # Pairing sections chosen on each sample separately

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Shared exterior data determine the change of centers in a group.
The two selections need not use the same endpoints or the same price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {k : ℕ} {S : VisitScheme k} {U : ι → Set (Fin k)}
    {u D B C v T K J H κ δ σ N : ℝ} {P R : Finset (Fin k)} {z w : Fin k → ℝ}

/-- Contiguous sections of a single path indexed by the exchange groups. -/
structure VisitSections (ι : Type) where
  x : ℕ → ℝ
  j : ℕ
  a : ι → ℕ
  b : ι → ℕ

def VisitSections.total (X : VisitSections ι) : ℝ :=
  ∑ i, ((X.b i-X.a i:ℕ):ℝ)

def VisitSections.marked (X : VisitSections ι) (u D B C : ℝ)
    (U : ι → Set (Fin k)) (P : Finset (Fin k)) (A z : Fin k → ℝ) : Prop :=
  Pairwise (fun i l => Disjoint (Finset.Icc (X.a i) (X.b i)) (Finset.Icc (X.a l) (X.b l))) ∧
  ∀ i, X.a i ≤ X.b i ∧ X.b i ≤ X.j ∧ X.x (X.b i)-X.x (X.a i) ≤ B ∧
    ((X.b i-X.a i:ℕ):ℝ) ≤ C ∧
    ∀ n, X.a i ≤ n → n ≤ X.b i → ∃ l ∈ P, l ∈ U i ∧ X.x n = u*(l.val+1:ℕ) ∧
      |visitHeights z l - A l| ≤ 2*D^2

/-- The groups can contain arbitrary sites on which the center
difference is affine. Both paths are selected on this sample alone. -/
structure VisitWitness (S : VisitScheme k) (U : ι → Set (Fin k)) (u D B C v T : ℝ)
    (z : Fin k → ℝ) (P : Finset (Fin k)) where
  p : Path × Path
  left : VisitSections ι
  right : VisitSections ι
  steps : lineSteps k 0 u p = z
  affine : ∀ i, U i ⊆ S.sites ∧ ∃ e f : ℝ, ∀ l ∈ U i,
    S.left (visitHeights z) l - S.right (visitHeights z) l = e + f*(u*(l.val+1:ℕ))
  source : ∃ L, Route (latticeSites 0 u) 0 L left.x left.j
  refBest : BestPath (latticeSites 0 u) (fee (linePath p) id 0) left.x left.j
  bound : visitMeetBound u B v C T (linePath p) left.x left.j
  rival : ∃ β, |β| ≤ v ∧ BestPath (latticeSites 0 u) (fee (linePath p) id β) right.x right.j
  markLeft : left.marked u D B C U P (S.left (visitHeights z)) z
  markRight : right.marked u D B C U P (S.right (visitHeights z)) z

omit [Fintype ι] in
theorem VisitWitness.covered (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z) (i : ι) :
    S.covered u D B A.p F.p (P ∪ R) A.left.x F.right.x A.left.j F.right.j
      (A.left.a i) (A.left.b i) (F.right.a i) (F.right.b i) := by
  obtain ⟨hs,e,f,hf⟩ := A.affine i
  obtain ⟨ha,hb,hx,_,hl⟩ := A.markLeft.2 i
  obtain ⟨hc,hd,hy,_,hr⟩ := F.markRight.2 i
  have he := (S.fixed _ _ (hz.data hp).1).2
  refine ⟨ha,hb,hc,hd,hx,hy,e,f,?_,?_⟩
  · intro n hn hn'
    obtain ⟨l,hm,hu,ht,hh⟩ := hl n hn hn'
    refine ⟨l,mem_union_left _ hm,hs hu,ht,?_,Or.inl ?_⟩
    · rw [A.steps,F.steps,ht,← he,hf l hu]
    rwa [A.steps]
  intro n hn hn'
  obtain ⟨l,hm,hu,ht,hh⟩ := hr n hn hn'
  refine ⟨l,mem_union_right _ hm,hs hu,ht,?_,Or.inr ?_⟩
  · rw [A.steps,F.steps,ht,← he,hf l hu]
  rwa [F.steps]

end OracleCount.GridCone
