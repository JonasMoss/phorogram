module

public import PseudoRegular.LastZeroEvent
public import PseudoRegular.FirstZero
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem cut_last_zero (h : IsBrownianReal W P) (b : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂P, let Z := {x ∈ Icc (0:ℝ) 1 | W x.toNNReal ω = b}
      ∀ z, IsGreatest Z z → ∀ s : ℝ, 0 < s → δ < z-2*s → z-s ∈ Z → z-2*s ∉ Z := by
  filter_upwards [firstSafe_reverse h (-b) hδ hδ1 (first_zero_exclusion h),
    reversePair_ae h (-b) δ] with ω hf hr
  intro Z z hz s hs hd hx hy
  let f := addHeight (reversePair h (-b) δ ω)
  have he (u : unitInterval) : f u = -b + W (1-(1-δ)*u.val).toNNReal ω := hr u
  have hp := sub_pos.mpr hδ1
  have hmem (x : ℝ) (ht : δ ≤ x) (hw : x ∈ Z) : (1-x)/(1-δ) ∈ zeroTimes f := by
    let u : unitInterval := ⟨(1-x)/(1-δ),div_nonneg (sub_nonneg.mpr hw.1.2) hp.le,
      (div_le_iff₀ hp).mpr (by linarith)⟩
    refine ⟨u,?_,rfl⟩
    change f u = 0
    rw [he, show 1-(1-δ)*u.val = x by simp [u,mul_div_cancel₀ _ hp.ne'],hw.2,neg_add_cancel]
  have hl : IsLeast (zeroTimes f) ((1-z)/(1-δ)) := by
    refine ⟨hmem z (by linarith) hz.1,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    change f u = 0 at hu
    rw [he,neg_add_eq_zero,eq_comm] at hu
    have hi := mul_le_of_le_one_right hp.le u.property.2
    have h0 := mul_nonneg hp.le u.property.1
    have hh : 1-(1-δ)*u.val ≤ z := hz.2 ⟨⟨by linarith,by linarith⟩,hu⟩
    exact (div_le_iff₀ hp).mpr (by linarith)
  apply hf _ hl (s/(1-δ)) (div_pos hs hp)
  · rw [← add_div, show 1-z+s = 1-(z-s) by ring]
    exact hmem _ (by linarith) hx
  · rw [← mul_div_assoc,← add_div, show 1-z+2*s = 1-(z-2*s) by ring]
    exact hmem _ hd.le hy

/-- Almost surely no arithmetic triple of level hits ends at the last hit.
Reverse the path down to a positive rational time. The case of a triple
beginning at zero follows from the first-hit result. -/
theorem last_zero_exclusion (h : IsBrownianReal W P) (b : ℝ) :
    ∀ᵐ ω ∂P, let Z := {x ∈ Icc (0:ℝ) 1 | W x.toNNReal ω = b}
      ∀ z, IsGreatest Z z → ∀ s : ℝ, 0 < s → z-s ∈ Z → z-2*s ∉ Z := by
  have hh := ae_all_iff.mpr (fun t : {t : ℚ // 0 < (t:ℝ) ∧ (t:ℝ) < 1} =>
    cut_last_zero h b t.property.1 t.property.2)
  filter_upwards [hh,first_zero_exclusion h b] with ω hω hfirst
  intro Z z hz s hs hx hy
  rcases hy.1.1.eq_or_lt with he | he
  · have hl : IsLeast Z (z-2*s) := ⟨hy,fun _ hm => he.ge.trans hm.1.1⟩
    apply hfirst _ hl s hs
    · rwa [show z-2*s+s = z-s by ring]
    · rw [sub_add_cancel]
      exact hz.1
  obtain ⟨t,ht,hts⟩ := exists_rat_btwn he
  exact hω ⟨t,ht,hts.trans_le hy.1.2⟩ z hz s hs hts hx hy

end OracleCount.PseudoRegular
