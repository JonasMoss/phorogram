module

public import TameBins.WindowImage
public import TameBins.CriticalInterface
import Mathlib.Tactic

/-!
# Block D: cuts at the ends of a window, with the cut cost

`cut_in`: one more knot at `v`, paid by the cut cost of the bin around `v`. The new bins lie inside
bins of the old fit, so a bound for intervals inside the bins of the old fit holds for the new fit
(`cutIn_mono`). `image_in` is `NearD.image` with `CutIn` in place of `CutOK`: a bin with both ends
of the window is cut first at `u + w`, and the piece is then cut at `u`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.CritD
open OracleCount OracleCount.LineCount
open OracleCount.LineCount (number number_split)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {B : Bins} {u w q v τ κ : ℝ}

/-- `CutIn` passes to a fit whose bins lie inside bins of the old fit. -/
theorem cutIn_mono {B' : Bins} (h : CutIn f X B v κ)
    (hB : ∀ e ∈ B', ∃ b ∈ B, b.1 ≤ e.1 ∧ e.2 ≤ b.2) : CutIn f X B' v κ := by
  intro e he l r h1 h2 h3 h4
  obtain ⟨b, hb, b1, b2⟩ := hB e he
  exact h b hb l r (b1.trans h1) h2 h3 (h4.trans b2)

/-- **One more knot** at `v ∈ D`, paid by the cut cost. -/
theorem cut_in (hB : FitD D X B) (hvD : v ∈ D) (hκ : 0 ≤ κ) (hv : CutIn f X B v κ) :
    ∃ B', FitD D X B' ∧ IsKnot B' v ∧ (∀ x, IsKnot B x → IsKnot B' x) ∧
      (∀ x, x ≠ v → IsKnot B' x → IsKnot B x) ∧
      ∑ e ∈ B', binValue f X e.1 e.2 ≤ ∑ e ∈ B, binValue f X e.1 e.2 + κ ∧
      (∀ e, e.2 ≤ v ∨ v ≤ e.1 → e ∈ B → e ∈ B') ∧
      (∀ p : ℝ × ℝ → Prop, number p B' ≤ number p B + 2 ∧ number p B ≤ number p B' + 2) ∧
      ∀ e ∈ B', ∃ b ∈ B, b.1 ≤ e.1 ∧ e.2 ≤ b.2 := by
  by_cases h : IsKnot B v
  · exact ⟨B, hB, h, fun _ h => h, fun _ _ h => h, by linarith,
      fun e _ he => he, fun p => ⟨by omega, by omega⟩, fun e he => ⟨e, he, le_rfl, le_rfl⟩⟩
  unfold IsKnot at h
  push Not at h
  obtain ⟨⟨l, r⟩, he, hl, hr⟩ := h
  dsimp only at hl hr
  have hfit := hB.1.split he hl hr
  refine ⟨splitBin B l v r, ⟨hfit, fun e he' => ?_⟩, ?_, fun x hx => ?_, fun x hxv hx => ?_,
    ?_, fun e h he' => ?_, fun p => number_split p B l v r, fun e he' => ?_⟩
  · simp only [splitBin, Finset.mem_insert] at he'
    rcases he' with rfl | rfl | h
    · exact ⟨(hB.2 (l,r) he).1, hvD⟩
    · exact ⟨hvD, (hB.2 (l,r) he).2⟩
    · exact hB.2 e (Finset.mem_erase.mp h).2
  · exact (hfit.isKnot (show (l,v) ∈ _ by simp [splitBin])).2
  · intro e he' hlt
    simp only [splitBin, Finset.mem_insert] at he'
    rcases he' with rfl | rfl | h
    · exact hr.le.trans (hx (l,r) he hlt)
    · exact hx (l,r) he (hl.trans hlt)
    · exact hx e (Finset.mem_erase.mp h).2 hlt
  · intro e he' hlt
    by_contra! hlt'
    by_cases h : e = (l,r)
    · subst h
      rcases lt_or_gt_of_ne hxv with h1 | h1
      · exact (hx (l,v) (by simp [splitBin]) hlt).not_gt h1
      · exact (hx (v,r) (by simp [splitBin]) h1).not_gt hlt'
    · exact (hx e (by simp [splitBin, h, he']) hlt).not_gt hlt'
  · rw [split_sum hB.1 he hl hr]
    have h1 := hv (l,r) he l r le_rfl hl hr le_rfl
    unfold cutCost at h1
    linarith
  · have : e ≠ (l,r) := by
      rintro rfl
      rcases h with h | h <;> dsimp only at h <;> linarith
    simp [splitBin, this, he']
  · simp only [splitBin, Finset.mem_insert] at he'
    rcases he' with rfl | rfl | h
    · exact ⟨(l,r), he, le_rfl, hr.le⟩
    · exact ⟨(l,r), he, hl.le, le_rfl⟩
    · exact ⟨e, (Finset.mem_erase.mp h).2, le_rfl, le_rfl⟩

open scoped Classical in
/-- **Cutting at both ends** with the cut cost, and the image of the bins of the window. -/
theorem image_in (hB : NearD D f X τ B) (hD : D.OrdConnected) (hf : Density f)
    (h : Win f u w q) (huD : u ∈ D) (hvD : u+w ∈ D) (hκ : 0 ≤ κ) (hu : CutIn f X B u κ)
    (hv : CutIn f X B (u+w) κ) :
    ∃ P, FreePartition P ∧
      (∀ C, Patch (fun _ => True) u (u+w) C →
        lossOf f X (onLine u w P) ≤ lossOf f X C + (τ+2*κ)) ∧
      (∀ a, 0 < a → a < 1 → OracleCount.IsKnot P a → OracleCount.IsKnot B (u+w*a)) ∧
      insideBins B u (u+w) ⊆ onLine u w P ∧
      ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        |(number p (insideBins B u (u+w)) : ℝ) - number p (onLine u w P)| ≤ 4 := by
  have hw := h.hw
  obtain ⟨B₁, b1, b2, b3, b4, b5, b6, b7, b8⟩ := cut_in hB.1 hvD hκ hv
  obtain ⟨B₂, c1, c2, c3, c4, c5, c6, c7, -⟩ := cut_in b1 huD hκ (cutIn_mono hu b8)
  have hv2 : OracleCount.IsKnot B₂ (u+w) := c3 _ b2
  have hnear : NearD D f X (τ+2*κ) B₂ := ⟨c1, fun C hC => by linarith [hB.2 C hC]⟩
  obtain ⟨C, hC, hBC⟩ := exists_patch c1.1 (show u ≤ u+w by linarith)
  obtain ⟨P, hP, rfl⟩ := exists_unit hw hC
  have hsub : insideBins B u (u+w) ⊆ insideBins B₂ u (u+w) := fun e he => by
    obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨c6 e (.inr g2) (b6 e (.inl g3) g1), g2, g3⟩
  refine ⟨P, hP, fun E hE => hnear.replace_loss hD hf.integrable (by linarith) (win_sq h) huD hvD
    c2 hv2 hC hBC hE, fun a ha0 ha1 ha => ?_, hsub.trans hBC, fun p hp => ?_⟩
  · have e1 : u < u+w*a := by have := mul_pos hw ha0; linarith
    have e2 : u+w*a < u+w := by nlinarith
    exact b4 _ e2.ne (c4 _ e1.ne' (knot_of_patch c2 hv2 hBC e1 e2 (knot_onLine hw ha)))
  · have g1 : number p (onLine u w P) = number p (insideBins B₂ u (u+w)) := by
      unfold number
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨x, y⟩ => ⟨(occupied_patch c1.1 c2 hv2 hC hBC (hp e y)).mp x, y⟩,
        fun ⟨x, y⟩ => ⟨hBC x, y⟩⟩
    have g2 : number p (insideBins B u (u+w)) ≤ number p (insideBins B₂ u (u+w)) :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have g3 : number p (insideBins B₂ u (u+w)) ≤ number p (insideBins B u (u+w)) + 4 := by
      have k1 := (b7 fun e => e ∉ B).1
      have k2 := (c7 fun e => e ∉ B₁).1
      have z (A : Bins) : number (fun e => e ∉ A) A = 0 := by simp [number]
      rw [z] at k1 k2
      have k3 : number p (insideBins B₂ u (u+w)) ≤ (((insideBins B u (u+w)).filter p) ∪
          (B₁.filter (fun e => e ∉ B) ∪ B₂.filter fun e => e ∉ B₁)).card := by
        unfold number
        refine le_trans (le_of_eq (by congr!)) (Finset.card_le_card
          (s := {e ∈ insideBins B₂ u (u+w) | p e}) fun e he => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
        simp only [Finset.mem_union, Finset.mem_filter, insideBins]
        by_cases h5 : e ∈ B₁ <;> by_cases h6 : e ∈ B <;> simp [h2, h3, h4, h5, h6]
      have k4 := Finset.card_union_le ((insideBins B u (u+w)).filter p)
        (B₁.filter (fun e => e ∉ B) ∪ B₂.filter fun e => e ∉ B₁)
      have k5 := Finset.card_union_le (B₁.filter (fun e => e ∉ B)) (B₂.filter fun e => e ∉ B₁)
      have e1 : (B₁.filter (fun e => e ∉ B)).card = number (fun e => e ∉ B) B₁ := by
        unfold number; congr!
      have e2 : (B₂.filter (fun e => e ∉ B₁)).card = number (fun e => e ∉ B₁) B₂ := by
        unfold number; congr!
      have e3 : ((insideBins B u (u+w)).filter p).card = number p (insideBins B u (u+w)) := by
        unfold number; congr!
      omega
    rw [g1]
    have g2' : (number p (insideBins B u (u+w)) : ℝ) ≤ number p (insideBins B₂ u (u+w)) := by
      exact_mod_cast g2
    have g3' : (number p (insideBins B₂ u (u+w)) : ℝ) ≤ number p (insideBins B u (u+w)) + 4 := by
      exact_mod_cast g3
    rw [abs_le]; constructor <;> linarith

end TameBins.Profile.Tails.CritD
