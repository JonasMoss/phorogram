module

public import LineUpper.Consec
public import LineUpper.Greatest
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Near minimizers on the line may be compared on any interval whose end points are knots. No
end point of the line partition is prescribed: a bin that crosses the end of the interval of
interest is not touched. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C D : Bins} {a b l r τ x : ℝ} {allowed : ℝ → Prop}

theorem LineFit.isKnot (h : LineFit X B) {e : ℝ × ℝ} (he : e ∈ B) : IsKnot B e.1 ∧ IsKnot B e.2 := by
  have h1 := h.proper e he
  constructor
  · intro d hd hlt
    rcases h.sep d hd e he with h2 | h2 | h2
    · rw [h2] at hlt; exact (lt_irrefl _ hlt).elim
    · exact h2
    · linarith
  · intro d hd hlt
    have h3 := h.proper d hd
    rcases h.sep d hd e he with h2 | h2 | h2
    · rw [h2]
    · linarith
    · linarith

theorem meetBins_inside (ha : IsKnot B a) (hb : IsKnot B b) :
    meetBins X B (Ico a b) ⊆ insideBins B a b := by
  intro e he
  obtain ⟨h0, i, h1, h2⟩ := mem_meetBins.mp he
  refine Finset.mem_filter.mpr ⟨h0, not_lt.mp fun h => ?_, hb e h0 (h1.1.trans_lt h2.2)⟩
  exact (ha e h0 h).not_gt (h2.1.trans_lt h1.2)

theorem binLossOf_eq_value (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) (hlr : l < r) :
    binLossOf f X l r = binValue f X l r + ∫ x in l..r, f x ^ 2 := by
  have hw := (sub_pos.mpr hlr).ne'
  let H := sampleHeight X l r
  have h1 : IntervalIntegrable (fun x => f x ^ 2) volume l r := hf2.intervalIntegrable
  have h2 : IntervalIntegrable (fun x => 2*H*f x) volume l r := (hf.const_mul _).intervalIntegrable
  have h3 : binLossOf f X l r = (∫ x in l..r, f x ^ 2) - 2*H*(∫ x in l..r, f x) + (r-l)*H^2 := by
    rw [← intervalIntegral.integral_const_mul, ← smul_eq_mul (r-l),
      ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub h1 h2,
      ← intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const]
    unfold binLossOf
    congr 1; ext x; ring
  rw [h3, binValue, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr.le]
  simp only [H, sampleHeight]
  field_simp
  ring

theorem Patch.lossOf_eq (hC : Patch allowed a b C) (hab : a ≤ b) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (X : Fin n → ℝ) :
    lossOf f X C = ∑ e ∈ C, binValue f X e.1 e.2 + ∫ x in a..b, f x ^ 2 := by
  rw [← hC.sum_integral hab hf2.intervalIntegrable, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e he => binLossOf_eq_value hf hf2 (hC.proper e he).2.1

/-- Between two knots the bins, completed by empty bins, are optimal up to the tolerance. -/
theorem LineNear.replace (h : LineNear f X τ B) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (hab : a < b) (ha : IsKnot B a) (hb : IsKnot B b)
    (hD : Patch (fun _ => True) a b D) :
    ∃ C, Patch (fun _ => True) a b C ∧ insideBins B a b ⊆ C ∧
      lossOf f X C ≤ lossOf f X D + τ := by
  let I := insideBins B a b
  have hI {e : ℝ × ℝ} : e ∈ I ↔ e ∈ B ∧ a ≤ e.1 ∧ e.2 ≤ b := Finset.mem_filter
  obtain ⟨C, hC, hIC, hempty⟩ := fill (B := I) hab.le
    (fun e he => ⟨(hI.mp he).2.1, h.1.proper e (hI.mp he).1, (hI.mp he).2.2⟩)
    (fun e he d hd => h.1.sep e (hI.mp he).1 d (hI.mp hd).1)
  refine ⟨C, hC, hIC, ?_⟩
  have hout {e : ℝ × ℝ} (he : e ∈ B \ I) : e.2 ≤ a ∨ b ≤ e.1 := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
    by_contra! h3
    exact h2 (hI.mpr ⟨h1, not_lt.mp fun h4 => (ha e h1 h4).not_gt h3.1, hb e h1 h3.2⟩)
  have hfit : LineFit X (B \ I ∪ D) := by
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact h.1.proper e (Finset.mem_sdiff.mp he).1
      · exact (hD.proper e he).2.1
    · intro e he d hd
      rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hd with hd | hd
      · exact h.1.sep e (Finset.mem_sdiff.mp he).1 d (Finset.mem_sdiff.mp hd).1
      · have h1 := hD.proper d hd
        exact .inr ((hout he).imp (fun h => h.trans h1.1) fun h => h1.2.2.trans h)
      · have h1 := hD.proper e he
        exact .inr ((hout hd).symm.imp (fun h => h1.2.2.trans h) fun h => h.trans h1.1)
      · exact hD.sep e he d hd
    · intro k
      obtain ⟨e, he, hk⟩ := h.1.covers k
      by_cases hei : e ∈ I
      · have h1 := hI.mp hei
        obtain ⟨d, hd, hk'⟩ := hD.covers (X k) ⟨h1.2.1.trans hk.1, hk.2.trans_le h1.2.2⟩
        exact ⟨d, Finset.mem_union_right _ hd, hk'⟩
      · exact ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hei⟩), hk⟩
  have hdis : Disjoint (B \ I) D := by
    refine Finset.disjoint_left.mpr fun e he hd => ?_
    have h1 := hD.proper e hd
    rcases hout he with h2 | h2 <;> linarith
  have h1 := h.2 _ hfit
  have hs : ∑ e ∈ B, binValue f X e.1 e.2 =
      ∑ e ∈ B \ I, binValue f X e.1 e.2 + ∑ e ∈ I, binValue f X e.1 e.2 :=
    (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
  rw [h.1.loss_eq hf hf2, hfit.loss_eq hf hf2, Finset.sum_union hdis, hs] at h1
  have h2 : ∑ e ∈ C, binValue f X e.1 e.2 = ∑ e ∈ I, binValue f X e.1 e.2 := by
    refine (Finset.sum_subset hIC fun c hc hcI => ?_).symm
    have h3 : sampleMass X c.1 c.2 = 0 := by
      have h4 : ¬ 0 < sampleMass X c.1 c.2 := fun h5 => by
        obtain ⟨i, hi⟩ := sampleMass_pos.mp h5
        obtain ⟨e, he, hk⟩ := h.1.covers i
        have hc' := hC.proper c hc
        have heI : e ∈ I := meetBins_inside ha hb (mem_meetBins.mpr
          ⟨he, i, hk, hc'.1.trans hi.1, hi.2.trans_le hc'.2.2⟩)
        exact disjoint_left.mp (hempty c hc hcI e heI) hi hk
      exact le_antisymm (not_lt.mp h4) (by rw [sampleMass_card]; positivity)
    rw [binValue, h3]; simp
  rw [hC.lossOf_eq hab.le hf hf2, hD.lossOf_eq hab.le hf hf2, h2]
  linarith

/-- An increasing affine map moves patches. -/
theorem Patch.affine (hC : Patch allowed a b C) (u : ℝ) {w : ℝ} (hw : 0 < w) :
    Patch (fun _ => True) (u+w*a) (u+w*b) (C.image fun e => (u+w*e.1, u+w*e.2)) := by
  have hle {x y : ℝ} (h : x ≤ y) : u+w*x ≤ u+w*y := by gcongr
  constructor
  · intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2, h3⟩ := hC.proper d hd
    exact ⟨hle h1, by dsimp only; gcongr, hle h3⟩
  · exact fun _ _ => ⟨trivial, trivial⟩
  · intro e he e' he'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp he'
    exact (hC.sep d hd d' hd').imp (fun h => by rw [h]) (.imp hle hle)
  · intro t ht
    have e1 : t = u+w*((t-u)/w) := by field_simp; ring
    obtain ⟨d, hd, h1⟩ := hC.covers ((t-u)/w)
      ⟨by rw [le_div_iff₀ hw]; linarith [ht.1], by rw [div_lt_iff₀ hw]; linarith [ht.2]⟩
    refine ⟨_, Finset.mem_image_of_mem _ hd, ?_, ?_⟩
    · exact (hle h1.1).trans_eq e1.symm
    · refine e1.trans_lt ?_
      have := h1.2; dsimp only; gcongr

theorem affine_inj (u : ℝ) {w : ℝ} (hw : 0 < w) :
    Function.Injective fun e : ℝ × ℝ => (u+w*e.1, u+w*e.2) := by
  intro e d h
  have h1 := Prod.mk.inj h
  refine Prod.ext (mul_left_cancel₀ hw.ne' (by linarith [h1.1])) (mul_left_cancel₀ hw.ne' (by linarith [h1.2]))

end OracleCount
