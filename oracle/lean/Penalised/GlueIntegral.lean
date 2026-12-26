module
public import Penalised.ErrorGrid
public import Penalised.BoundaryBlocks
import Mathlib.Tactic

/-! A block marked by two cuts is a disjoint union of complete bins. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem block_integral {n J : ℕ} {D : Bins} {s w : ℝ} {f : ℝ → ℝ} (X : Fin n → ℝ)
    (hd : Valid w D) (hc : HasCuts {s,s+w*J} D) (hs : 0 ≤ s) (hr : s+w*J ≤ 1)
    (hw : 0 < w) (hf : H1Density f) :
    (∑ e ∈ D.filter (fun e => s ≤ e.1 ∧ e.2 ≤ s+w*J), binLossOf f X e.1 e.2) =
      ∫ t in s..(s+w*J), (f t - histogram X D t)^2 := by
  let B := D.filter (fun e => s ≤ e.1 ∧ e.2 ≤ s+w*J)
  have hsub : B ⊆ D := Finset.filter_subset _ _
  have he : (⋃ e ∈ B, Ico e.1 e.2) = Ico s (s+w*J) := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun e he => ?_
      obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp he
      exact Ico_subset_Ico hl hu
    intro t ht
    obtain ⟨e,he,he'⟩ := hd.1.covers t (Ico_subset_Ico hs hr ht)
    refine mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,?_,?_⟩,he'⟩
    · exact (hc s (by simp) e he).resolve_left (ht.1.trans_lt he'.2).not_ge
    · exact (hc (s+w*J) (by simp) e he).resolve_right (he'.1.trans_lt ht.2).not_ge
  have hp : (↑B : Set Bin).PairwiseDisjoint (fun e => Ico e.1 e.2) :=
    fun _ h₁ _ h₂ hne => hd.1.disjoint (hsub h₁) (hsub h₂) hne
  have hi (e) (hem : e ∈ B) :
      IntegrableOn (fun t => (f t - histogram X D t)^2) (Ico e.1 e.2) volume := by
    obtain ⟨h₀,_,h₁⟩ := hd.1.proper e (hsub hem)
    rw [integrableOn_congr_fun (g := fun t => (ext f t - sampleHeight X e.1 e.2)^2)
      (fun t ht => by simp only [hd.1.histogram_eq X (hsub hem) ht,
        ext_eq (Ico_subset_Icc_self (Ico_subset_Ico h₀ h₁ ht))]) measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (((hf.dens.cont.sub continuous_const).pow 2).intervalIntegrable _ _).1
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity : 0 ≤ w*J)),
    ← integral_Ico_eq_integral_Ioc,← he,integral_biUnion_finset B
      (fun _ _ => measurableSet_Ico) hp hi]
  refine Finset.sum_congr rfl fun e hem => ?_
  rw [binLossOf,intervalIntegral.integral_of_le (hd.1.proper _ (hsub hem)).2.1.le,
    ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun t ht => by
    rw [hd.1.histogram_eq X (hsub hem) ht]

end OracleCount.Penalised.Local
