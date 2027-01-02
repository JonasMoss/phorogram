module
public import GridCounts.StableVisitTransport
import Mathlib.Tactic

/-! # Comparing a common event to disjoint exchanges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the moved sample determines the choice of exchange, sum the
probabilities over all choices without paying for overlap.
-/

open Real MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem VisitScheme.measurableSet_image {k : ℕ} (S : VisitScheme k) (D : ℝ)
    {E : Set (Fin k → ℝ)} (hE : MeasurableSet E) : MeasurableSet (S.swap D '' E) := by
  have he : S.swap D '' E = S.swap D ⁻¹' E :=
    ((S.involutive D).toPerm _).image_eq_preimage_symm E
  rw [he]
  exact hE.preimage (S.preserving D).measurable

theorem visit_exchange_odds {ι : Type*} [Fintype ι] {k : ℕ} {u D K J H κ : ℝ}
    {E : Set (Fin k → ℝ)} (T : ι → VisitScheme k) (hu : 0 < u) (hκ : 0 < κ)
    (hH : 0 < H) (hE : MeasurableSet E) (h : ∀ i, ∀ v ∈ E, (T i).fits u D K J H κ v)
    (hd : ∀ i j, ∀ v ∈ E, ∀ w ∈ E, (T i).swap D v = (T j).swap D w → i = j) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    (Fintype.card ι:ℝ)*μ.real E ≤ exp (4*J*κ*(H+κ))*μ.real (⋃ i, (T i).swap D '' E) := by
  intro μ
  have hdis : Pairwise (fun i j => Disjoint ((T i).swap D '' E) ((T j).swap D '' E)) :=
    fun i j hij => Set.disjoint_image_image fun v hv w hw he => hij (hd i j v hv w hw he)
  have hs := sum_le_sum (s:=univ) fun i _ => visit_exchange_probability hu hκ hH hE (h i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    ← measureReal_iUnion_fintype hdis (fun i => (T i).measurableSet_image D hE)] at hs
  exact hs

end OracleCount.GridCone
