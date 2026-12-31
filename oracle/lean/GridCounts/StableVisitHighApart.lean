module
public import GridCounts.StableVisitHighSign
public import GridCounts.StableVisitHighTubes
public import GridCounts.StableVisitHighInterval
public import GridCounts.StableVisitHighRetain
import Mathlib.Tactic

/-! # Disjoint chord strips on the reference sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The sign test uses the partner. The affine identity at the recorded
vertices transfers its conclusion back to the reference sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {W W' : ℝ → ℝ}
    {S : Set ℝ} {L b B E G F ζ M σ A η N T : ℝ}
    {Z' : Finset ℝ} {K t ρ d : ℝ} {P : ℕ}
    {i : ι × VisitRegion Z} {U V : Finset ℕ} {D e f : ℝ}


theorem visit_edge_affine {l p r : ℝ} (hl : l < p) (hr : p < r)
    (h₁ : W' l = W l - (e + f*l)) (h₂ : W' p = W p - (e + f*p))
    (h₃ : W' r = W r - (e + f*r)) :
    W' p - splitChord W' p l r = W p - splitChord W p l r := by
  have h : 0 < r-l := sub_pos.mpr (hl.trans hr)
  unfold splitChord
  rw [h₁,h₂,h₃]
  field_simp
  ring

def visitStripsDisjoint (W : ℝ → ℝ) (D : ℝ) (X Y : VisitSections ι) (U H : Finset ℕ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, a < b → ∀ l ∈ H, ∀ r ∈ H, l < r →
    Disjoint (visitTube W D (X.x a) (X.x b)) (visitTube W D (Y.x l) (Y.x r))

theorem visit_high_apart
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (ox : BestPath S (fee W id 0) X.x X.j)
    (hj : X.b i.1 ≤ X.j) (hm : Y.b i.1 ≤ Y.j)
    (hu : U ⊆ X.piece Z i) (hv : V ⊆ Y.piece Z i)
    (hf : visitFreeEnd W' X.x Y.x X.j Y.j U V)
    (hD : ∀ a ∈ U, ∀ b ∈ U, X.x b - X.x a ≤ D) (hB : 8*D^2 ≤ B)
    (he : ∀ n ∈ U, W' (X.x n) = W (X.x n) - (e + f*X.x n))
    (he' : ∀ n ∈ V, W' (Y.x n) = W (Y.x n) - (e + f*Y.x n)) :
    visitStripsDisjoint W D X Y U (visitHigh W B X Y U V) := by
  obtain ⟨_,_,u,v,c,d,huv,hcd,rfl,rfl,hfree⟩ := hf
  intro a ha b hb hab l hl r hr hlr
  obtain ⟨hl,i,hi,hi',hp,hp',hg⟩ := mem_filter.mp hl
  obtain ⟨hr,k,hk,hk',hq,hq',hg'⟩ := mem_filter.mp hr
  have hvj := X.piece_le hj (hu (mem_Icc.mpr ⟨huv,le_rfl⟩))
  have hdm := Y.piece_le hm (hv (mem_Icc.mpr ⟨hcd,le_rfl⟩))
  have hprod := visit_high_sign hx hy hvj hdm hfree (mem_Icc.mp hl).1 hlr (mem_Icc.mp hr).2
    (mem_Icc.mp hi).1 (mem_Icc.mp hi').2 (mem_Icc.mp hk).1 (mem_Icc.mp hk').2 hp hp' hq hq'
  rw [visit_edge_affine hp hp' (he _ hi) (he' _ hl) (he _ hi'),
    visit_edge_affine hq hq' (he _ hk) (he' _ hr) (he _ hk')] at hprod
  exact visit_high_tubes hx ox hvj
    (hD u (mem_Icc.mpr ⟨le_rfl,huv⟩) v (mem_Icc.mpr ⟨huv,le_rfl⟩))
    (hy.mono (Y.piece_le hm (hv hl)) (Y.piece_le hm (hv hr)) hlr)
    (mem_Icc.mp hi).1 (mem_Icc.mp hi').2 (mem_Icc.mp hk).1 (mem_Icc.mp hk').2
    hp hp' hq hq' hg hg' hprod hB a b (mem_Icc.mp ha).1 hab (mem_Icc.mp hb).2

end OracleCount.GridCone
