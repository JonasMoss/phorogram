module
public import Penalised.Comparison
import Mathlib.Tactic

/-! Local penalty changes under replacement and refinement. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {B C : Bins} {w M : ℝ} {X : Fin n → ℝ}

def HeightCap (X : Fin n → ℝ) (w M : ℝ) : Prop :=
  ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → w ≤ r-l → sampleHeight X l r ≤ M

private def fee (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  sampleHeight X e.1 e.2 * (1 - sampleMass X e.1 e.2)

private theorem fee_bounds (hw : 0 < w) (hM : HeightCap X w M)
    (hb : Valid w B) {e : ℝ × ℝ} (he : e ∈ B) : 0 ≤ fee X e ∧ fee X e ≤ M := by
  have hh : 0 ≤ sampleHeight X e.1 e.2 :=
    div_nonneg (mass_bounds X _ _).1 (hw.le.trans (hb.2 _ he))
  have hp := hb.1.proper e he
  exact ⟨mul_nonneg hh (sub_nonneg.mpr (mass_bounds X _ _).2),
    (mul_le_of_le_one_right hh (sub_le_self _ (mass_bounds X _ _).1)).trans
      (hM _ _ hp.1 hp.2.2 (hb.2 _ he))⟩

theorem weight_change (hw : 0 < w) (hM : HeightCap X w M)
    (hb : Valid w B) (hc : Valid w C) :
    weight X C ≤ weight X B + (C \ B).card * M := by
  classical
  have hi : ∑ e ∈ C ∩ B, fee X e ≤ ∑ e ∈ B, fee X e :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ he _ => (fee_bounds hw hM hb he).1)
  have hj : ∑ e ∈ C \ B, fee X e ≤ (C \ B).card * M := by
    simpa using (Finset.sum_le_sum (s := C \ B) (f := fee X) (g := fun _ => M)
      fun _ he => (fee_bounds hw hM hc (Finset.mem_sdiff.mp he).1).2)
  have heq : ∑ e ∈ C, fee X e = (∑ e ∈ C ∩ B, fee X e) + ∑ e ∈ C \ B, fee X e := by
    rw [← Finset.sum_union (by simp [Finset.disjoint_left]; tauto)]
    congr 1
    ext e
    simp
  change ∑ e ∈ C, fee X e ≤ _
  rw [heq]
  exact add_le_add hi hj

theorem weight_refinement (hw : 0 < w) (hm : 0 ≤ M) (hM : HeightCap X w M)
    (hb : Valid w B) (hc : Valid w C) (hr : Refines C B) :
    weight X C ≤ weight X B + 2*M*((C.card:ℝ) - B.card) := by
  let F := fun e => fee X e - 2*M
  have hparent (b : ℝ × ℝ) (hb' : b ∈ B) : ∑ e ∈ children C b, F e ≤ F b := by
    have hl := hr.sum_width hb.1 hc.1 hb'
    by_cases hk : (children C b).card = 0
    · rw [Finset.card_eq_zero.mp hk,Finset.sum_empty] at hl
      linarith [(hb.1.proper _ hb').2.1]
    by_cases hk' : (children C b).card = 1
    · obtain ⟨e,he⟩ := Finset.card_eq_one.mp hk'
      have hem : e ∈ children C b := by simp [he]
      obtain ⟨_,hl',hr'⟩ := Finset.mem_filter.mp hem
      rw [he,Finset.sum_singleton] at hl ⊢
      have heq : e = b := Prod.ext (by linarith) (by linarith)
      exact le_of_eq (congrArg F heq)
    have hd : (2:ℝ) ≤ (children C b).card := by exact_mod_cast (show 2 ≤ (children C b).card by omega)
    calc
      _ ≤ ∑ _e ∈ children C b, -M := by
        apply Finset.sum_le_sum
        intro e he
        unfold F
        linarith [(fee_bounds hw hM hc (Finset.mem_filter.mp he).1).2]
      _ ≤ F b := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold F
        linarith [(fee_bounds hw hM hb hb').1, mul_le_mul_of_nonneg_right hd hm]
  have hs := Finset.sum_le_sum hparent
  rw [hr.sum_children hb.1 hc.1] at hs
  simp only [F,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  change (∑ e ∈ C, fee X e) ≤ (∑ e ∈ B, fee X e) + _
  linarith

end OracleCount.Penalised
