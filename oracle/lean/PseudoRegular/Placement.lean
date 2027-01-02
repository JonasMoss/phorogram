module

public import PseudoRegular.FixedFamily
import Mathlib.Tactic

/-! A lower bound on rounded widths limits the number of bins and separates
the two families of endpoint windows, even when the bins leave gaps. -/
open MeasureTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem placement_geometry {ι : Type} [Fintype ι] {T a δ : ℝ} {e g : ι → ℝ × ℝ}
    (ht : 0 < T) (ha : 0 < a) (hδ : 0 < δ) (hsmall : T*δ ≤ a/2)
    (hd : Pairwise (fun i j => Disjoint (Ico (g i).1 (g i).2) (Ico (g j).1 (g j).2)))
    (hl : ∀ i, 0 ≤ (g i).1)
    (hp : ∀ i, 0 ≤ (e i).1 ∧ (e i).2 ≤ 1 ∧ a ≤ T * width (e i) ∧
      (e i).1 - (g i).1 ∈ Ico (0:ℝ) δ ∧ (e i).2 - (g i).2 ∈ Ico (0:ℝ) δ) :
    (Fintype.card ι:ℝ) ≤ (2/a)*T ∧
    (∀ i, 0 ≤ (g i).1 ∧ (g i).1 < (g i).2 ∧ (g i).2 ≤ 1) ∧
    (∀ i, a/2 ≤ T * width (g i)) ∧
    Pairwise (fun i j => Disjoint (Ico (g i).1 (min 1 ((g i).1+δ))) (Ico (g j).1 (min 1 ((g j).1+δ)))) ∧
    Pairwise (fun i j => Disjoint (Ico (g i).2 (min 1 ((g i).2+δ))) (Ico (g j).2 (min 1 ((g j).2+δ)))) := by
  have hw (i) : a/2 ≤ T * width (g i) := by
    obtain ⟨_,_,he,⟨hu,_⟩,⟨_,hv⟩⟩ := hp i
    have h : width (e i) ≤ width (g i) + δ := by unfold width; linarith
    linarith [mul_le_mul_of_nonneg_left h ht.le]
  have hlen (i) : (g i).1 + δ ≤ (g i).2 := by
    have h := le_of_mul_le_mul_left (hsmall.trans (hw i)) ht
    unfold width at h
    linarith
  have hg (i) : 0 ≤ (g i).1 ∧ (g i).1 < (g i).2 ∧ (g i).2 ≤ 1 := by
    obtain ⟨_,hu,_,_,hv,_⟩ := hp i
    exact ⟨hl i, by linarith [hlen i], by linarith⟩
  refine ⟨?_,hg,hw,?_,?_⟩
  · let S (i : ι) := Ico (g i).1 (g i).2
    have hvol : ∑ i, width (g i) ≤ 1 := by
      have hsub : (⋃ i, S i) ⊆ Ico (0:ℝ) 1 :=
        iUnion_subset fun i => Ico_subset_Ico (hg i).1 (hg i).2.2
      have hv := measureReal_mono (μ := volume) hsub
      rw [measureReal_iUnion_fintype (f := S) hd (fun _ => measurableSet_Ico)
        (fun i => by unfold S; finiteness),volume_real_Ico] at hv
      have hv' (i) : volume.real (S i) = width (g i) := by
        unfold S; rw [volume_real_Ico,max_eq_left (sub_nonneg.mpr (hg i).2.1.le)]; rfl
      simpa only [hv',sub_zero,max_eq_left zero_le_one] using hv
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_left hvol ht.le]
  · intro i j hij
    exact (hd hij).mono (Ico_subset_Ico le_rfl ((min_le_right _ _).trans (hlen i)))
      (Ico_subset_Ico le_rfl ((min_le_right _ _).trans (hlen j)))
  · intro i j hij
    have h := Ico_disjoint_Ico.mp (hd hij)
    apply Ico_disjoint_Ico.mpr
    rcases min_le_iff.mp h with h | h
    · refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
      rcases le_max_iff.mp h with h | h
      · exact le_max_of_le_left (by linarith [hlen i])
      · exact le_max_of_le_right (by linarith [hlen j])
    · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rcases le_max_iff.mp h with h | h
      · exact le_max_of_le_left (by linarith [hlen i])
      · exact le_max_of_le_right (by linarith [hlen j])

end OracleCount.PseudoRegular
