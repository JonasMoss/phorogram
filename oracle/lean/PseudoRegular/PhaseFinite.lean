module

public import PseudoRegular.PhaseNet
public import PseudoRegular.PhaseUnion
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

variable {m j : ℕ}

theorem phase_finite {ι : Type*} (T : Finset ι) (X : ι → (ℕ → ℝ) → ℝ) {u y : ℝ}
    (hm : ∀ r, Measurable (X r))
    (ht : ∀ r ∈ T, gaussLaw.real {g | y ≤ X r g} ≤ exp (-u)) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ T.card * exp (-u) ∧
      ∀ g ∉ E, ∀ r ∈ T, X r g ≤ y := by
  let bad := fun r => {g | y ≤ X r g}
  refine ⟨⋃ r ∈ T, bad r,T.measurableSet_biUnion (fun r _ =>
      measurableSet_le measurable_const (hm r)),?_,?_⟩
  · exact (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ ht).trans_eq (nsmul_eq_mul _ _))
  intro g hg r hr
  exact le_of_not_ge fun h => hg (Set.mem_iUnion₂.mpr ⟨r,hr,h⟩)

theorem phase_pairs (S T : Finset (ScanRun m j)) {δ V u : ℝ} (hd : 0 < δ)
    (hv : 0 < V) (hu : 0 < u) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ (S.card:ℝ)*T.card*exp (-u) ∧
      ∀ g ∉ E, ∀ r ∈ S, ∀ s ∈ T, r.distance s δ ≤ V →
        r.noise δ g - s.noise δ g ≤ 2*√(V*u)+2*10*u := by
  classical
  let U := (S ×ˢ T).filter (fun z => z.1.distance z.2 δ ≤ V)
  obtain ⟨E,hm,he,h⟩ := phase_finite U (fun z g => z.1.noise δ g - z.2.noise δ g)
    (fun z => ((z.1.noise_continuous δ).sub (z.2.noise_continuous δ)).measurable)
    (fun z hz => z.1.noise_diff_tail z.2 hd hv (Finset.mem_filter.mp hz).2 hu)
  refine ⟨E,hm,he.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le),?_⟩
  · exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product S T)
  intro g hg r hr s hs hd'
  exact h g hg (r,s) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,hs⟩,hd'⟩)

end OracleCount.PseudoRegular
