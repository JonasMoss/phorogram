module
public import HaarRisk.DictBase
import Mathlib.Tactic

/-! Split locations for an exact dictionary of interior fractions. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def fractionCuts (S : Finset ℝ) (l r : ℝ) : Finset ℝ :=
  S.image fun α => l+α*(r-l)

/-- Every allowed tree is balanced, with one common parameter for the whole
dictionary. The empty dictionary also works and allows only a leaf. -/
theorem fraction_balance (S : Finset ℝ) (hs : ∀ x ∈ S, x ∈ Ioo (0:ℝ) 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ T : Tree, ∀ l r : ℝ, l < r →
      T.Allowed (fractionCuts S) l r → T.Valid η l r := by
  let F := insert 1 (S.image fun x => min x (1-x))
  have hF : F.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hη : 0 < F.min' hF := by
    rcases Finset.mem_insert.mp (F.min'_mem hF) with h|h
    · rw [h]; norm_num
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact lt_min (hs x hx).1 (sub_pos.mpr (hs x hx).2)
  refine ⟨_,hη,fun T => ?_⟩
  induction T with
  | leaf => exact fun _ _ hlr _ => hlr
  | split t L R ih jh =>
    intro l r hlr ha
    rw [Tree.Allowed] at ha
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ha.1
    have hmin : F.min' hF ≤ min x (1-x) :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
    have h₁ : F.min' hF*(r-l) ≤ t-l := by
      linarith [mul_le_mul_of_nonneg_right (le_min_iff.mp hmin).1 (sub_nonneg.mpr hlr.le)]
    have h₂ : F.min' hF*(r-l) ≤ r-t := by
      linarith [mul_le_mul_of_nonneg_right (le_min_iff.mp hmin).2 (sub_nonneg.mpr hlr.le)]
    have hpos := mul_pos hη (sub_pos.mpr hlr)
    have hlt := sub_pos.mp (hpos.trans_le h₁)
    have htr := sub_pos.mp (hpos.trans_le h₂)
    exact ⟨hlt,htr,h₁,h₂,ih l t hlt ha.2.1,jh t r htr ha.2.2⟩

/-- Nearest grid site relative to the left endpoint, ties to the right,
clamped to leave at least one grid step on either side. -/
def roundedSite (h l r α : ℝ) :=
  min (r-h) (max (l+h) (l+h*⌊α*(r-l)/h+1/2⌋₊))

def roundedCuts (S : Finset ℝ) (h l r : ℝ) : Finset ℝ :=
  if 2*h ≤ r-l then S.image (roundedSite h l r) else ∅

theorem rounded_card (S : Finset ℝ) (h l r : ℝ) :
    (roundedCuts S h l r).card ≤ S.card := by
  unfold roundedCuts
  split
  · exact Finset.card_image_le
  · simp

private theorem site_balance {α η h l r : ℝ} (hh : 0 < h) (hw : 2*h ≤ r-l)
    (he : 0 < η) (ha : η ≤ α) (hb : η ≤ 1-α) :
    η/2*(r-l) ≤ roundedSite h l r α-l ∧ η/2*(r-l) ≤ r-roundedSite h l r α := by
  have hlen : 0 < r-l := by linarith
  let x := α*(r-l)/h+1/2
  have hx : 0 ≤ x := by have := he.trans_le ha; unfold x; positivity
  have hf := mul_le_mul_of_nonneg_left (Nat.floor_le hx) hh.le
  have hg := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) hh
  have heq : h*x = α*(r-l)+h/2 := by unfold x; field_simp
  have h₁ := mul_le_mul_of_nonneg_right ha hlen.le
  have h₂ := mul_le_mul_of_nonneg_right hb hlen.le
  change η/2*(r-l) ≤ min (r-h) (max (l+h) (l+h*⌊x⌋₊))-l ∧
    η/2*(r-l) ≤ r-min (r-h) (max (l+h) (l+h*⌊x⌋₊))
  rcases le_total (l+h) (l+h*⌊x⌋₊) with H|H
  · rw [max_eq_right H]; constructor <;> rcases le_total (r-h) (l+h*⌊x⌋₊) with h'|h'
    all_goals first | rw [min_eq_left h']; linarith | rw [min_eq_right h']; linarith
  · rw [max_eq_left H,min_eq_right (by linarith : l+h ≤ r-h)]
    constructor <;> linarith

theorem rounded_balance (S : Finset ℝ) (hs : ∀ x ∈ S, x ∈ Ioo (0:ℝ) 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → ∀ T : Tree, ∀ l r : ℝ, l < r →
      T.Allowed (roundedCuts S h) l r → T.Valid η l r := by
  obtain ⟨η,hη,hv⟩ := fraction_balance S hs
  refine ⟨η/2,half_pos hη,fun h hh T => ?_⟩
  induction T with
  | leaf => exact fun _ _ hlr _ => hlr
  | split t L R ih jh =>
    intro l r hlr ha
    rw [Tree.Allowed] at ha
    have ht := ha.1
    unfold roundedCuts at ht
    split at ht
    · rename_i hw
      obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp ht
      have h₀ := hv (.split α .leaf .leaf) 0 1 zero_lt_one
        ⟨Finset.mem_image.mpr ⟨α,hα,by ring⟩,trivial,trivial⟩
      rw [Tree.Valid] at h₀
      obtain ⟨h₁,h₂⟩ := site_balance hh hw hη (show η ≤ α by linarith [h₀.2.2.1])
        (by linarith [h₀.2.2.2.1])
      have hp := mul_pos (half_pos hη) (sub_pos.mpr hlr)
      have hlt := sub_pos.mp (hp.trans_le h₁)
      have htr := sub_pos.mp (hp.trans_le h₂)
      exact ⟨hlt,htr,h₁,h₂,ih l _ hlt ha.2.1,jh _ r htr ha.2.2⟩
    · simp at ht

end OracleCount.HaarRisk
