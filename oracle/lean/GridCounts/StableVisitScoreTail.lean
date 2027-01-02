module
public import GridCounts.StableVisitImageSum
public import GridCounts.StableVisitFlipTail
import Mathlib.Tactic

/-! # Concentration of a signed sum of strip scores

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Some groups may favor the opposite strip. Count every exchange mask
consistent with a large signed sum, using the sum of squared differences
at the destination. This quantity is unchanged under all the exchanges.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι : Type*} [Fintype ι] {k : ℕ} {D u K J H κ b V : ℝ}
  {U : ι → Set (Fin k)} {E : Set (Fin k → ℝ)}

theorem visit_score_tail (S : VisitScheme k) (U : ι → Set (Fin k))
    (X : (Fin k → ℝ) → ι → ℝ)
    (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H) (hb : 0 < b) (hV : 0 < V)
    (hE : MeasurableSet E) (h : ∀ v ∈ E, S.fits u D K J H κ v)
    (hx : ∀ v ∈ E, ∀ f : ι → Bool, ∀ i,
      X ((S.restrict (visitMask U f)).swap D v) i = if f i then -X v i else X v i)
    (hs : ∀ v ∈ E, b ≤ ∑ i, X v i)
    (hv : ∀ v ∈ E, (∑ i, (X v i)^2) ≤ V) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real E ≤ exp (4*J*κ*(H+κ) - b^2/(2*V)) *
      μ.real (⋃ f : ι → Bool, (S.restrict (visitMask U f)).swap D '' E) := by
  intro μ
  let T := fun f => S.restrict (visitMask U f)
  have hm (w : Fin k → ℝ) :
      ((univ.filter fun f => w ∈ (T f).swap D '' E).card:ℝ) ≤
        (2:ℝ)^Fintype.card ι * exp (-(b^2/(2*V))) := by
    apply visit_flip_tail (X w) _ hb hV
    intro f hf
    obtain ⟨v,he,rfl⟩ := (mem_filter.mp hf).2
    constructor
    · refine (hs v he).trans_eq (sum_congr rfl fun i _ => ?_)
      unfold T
      rw [hx v he f i]
      cases f i <;> simp
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hv v he)
    unfold T
    rw [hx v he f i]
    cases f i <;> simp
  have hh := visit_image_sum (D:=D) T hu hκ hH hE
    (fun f v he => (h v he).restrict (visitMask U f)) hm
  simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^Fintype.card ι by positivity)
  refine hh.trans_eq ?_
  rw [sub_eq_add_neg,Real.exp_add]
  unfold T
  ring

end OracleCount.GridCone
