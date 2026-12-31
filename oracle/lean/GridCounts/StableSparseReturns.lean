module
public import GridCounts.StableSparseSpacing
import Mathlib.Tactic

/-! # Separation of returns after pruning

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A good retained return followed by another return would force a shared knot in the ordered run. The separation is in original indices and the minimum distance between returns is in retained indices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r D F b h A s U Y z : ℝ} {W : ℝ → ℝ}
  {x y w : ℕ → ℝ} {j m n P M : ℕ} {g : ℕ → ℕ}

def sparseReturns (W : ℝ → ℝ) (h A s : ℝ) (M : ℕ) (B : Finset ℕ) (g : ℕ → ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  (range m).filter fun e => e ∉ B ∧
    (∃ i ∈ orderedKnots W h M w n x j, g e = i+1) ∧
    ∃ a < j, closeReturn W A s (x a) (y e) (x (a+1))

theorem Route.sparseReturns_count (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (hs : 0 < s) (hg : ∀ e ≤ m, g e ≤ n ∧ w (g e) = y e)
    (hmono : StrictMonoOn g (Set.Iic m)) (hd : ∀ e f : ℕ, e ≤ f → f ≤ m → f-e ≤ g f-g e) :
    let B := sparseRiseBad W D F b A s U Y z P M x j y m
    (sparseReturns W h A s M B g x j y m w n).card * M ≤ n * (P+1) := by
  intro B
  apply sparse_spacing (g:=g)
  · intro e he
    obtain ⟨_,_,⟨i,hi,hgi⟩,_⟩ := mem_filter.mp he
    rw [hgi]
    exact (mem_filter.mp hi).2.1
  intro e he f hf hef
  obtain ⟨he,hgood,⟨i,hi,hgi⟩,a,ha,hra⟩ := mem_filter.mp he
  obtain ⟨hf,_,_,c,hc,hrc⟩ := mem_filter.mp hf
  have hem := mem_range.mp he
  have hfm := mem_range.mp hf
  have hac : a ≤ c := by
    by_contra! h
    have h₁ := hx.mono.monotoneOn (show c+1 ≤ j from hc) ha.le h
    have h₂ := hy.mono hem.le hfm.le (by omega : e < f)
    linarith only [h₁,h₂,hra.1,hrc.2.1,hs]
  by_contra! h
  have hspan : f-e ≤ M := (hd e f (by omega) hfm.le).trans (by omega)
  have hr : sparseRise W D F b A s U Y z P M x j y m e := by
    by_contra h'
    exact hgood (mem_filter.mpr ⟨he,by omega,h'⟩)
  obtain ⟨k,_,hk,_,u,v,hu,huv,hv,_,_,_,_,hshare⟩ := hr
  have hp : returnPair W A s x j y m a c e f :=
    ⟨hac,hc,by omega,hfm.le,hra,hrc⟩
  obtain ⟨p,hp',heq⟩ := (hshare a c e f hp le_rfl (by omega) hspan).1
  have hum : u+1 ≤ m := by omega
  have h₁ := hmono hem.le hum (by omega : e < u+1)
  have h₂ := hmono hum hfm.le (by omega : u+1 < f)
  obtain ⟨_,_,σ,_,ho⟩ := mem_filter.mp hi
  let d := g (u+1) - g e
  have hdm : d < M := by unfold d; omega
  obtain ⟨q,hq,hleft,hright,_⟩ := (ho d hdm).1
  have hw : w (i+d+1) = x p := by
    rw [show i+d+1 = g (u+1) by unfold d; omega,(hg _ hum).2,heq]
  rw [hw] at hleft hright
  rcases le_or_gt p q with h|h
  · exact hleft.not_ge (hx.mono.monotoneOn hp' hq.le h)
  exact hright.not_ge (hx.mono.monotoneOn (show q+1 ≤ j from hq) hp' h)

end OracleCount.GridCone
