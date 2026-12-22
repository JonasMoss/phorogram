module

public import BorelCounts.Marked
import Mathlib.Tactic

/-! Forced contact. If the fitted distribution function meets the empirical count inside an
occupied bin, a nearby split lowers the loss. So the ranks where they meet occur at knots. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ}
  {σ : ℝ → Bool} {l x y r τ δ : ℝ}

/-- The fitted distribution function on the bin `[l,r]`. -/
def markedFit (X : Fin n → ℝ) (σ : ℝ → Bool) (l r x : ℝ) : ℝ :=
  markedCDF X σ l + (x - l) * (markedMass X σ (l, r) / (r - l))

theorem markedFit_left (X : Fin n → ℝ) (σ : ℝ → Bool) (l r : ℝ) :
    markedFit X σ l r l = markedCDF X σ l := by simp [markedFit]

theorem markedFit_right (X : Fin n → ℝ) (σ : ℝ → Bool) (h : l < r) :
    markedFit X σ l r r = markedCDF X σ r := by
  rw [markedFit, mul_div_cancel₀ _ (sub_pos.mpr h).ne', markedMass]; simp

/-- With left counts at both knots this is the fitted curve of an ordinary partition. -/
theorem markedFit_eq (h₁ : σ l = false) (h₂ : σ r = false) (hlr : l ≤ r) :
    markedFit X σ l r x = fittedCDF X l r x := by
  simp [markedFit, fittedCDF, sampleHeight, markedMass, markedCDF, h₁, h₂, sampleMass_eq X hlr]

/-- Effect on the loss of a new knot at a point without observations. -/
theorem marked_split_loss (hf : SquareInt f) (h : FreePartition B) (he : (l, r) ∈ B)
    (hly : l < y) (hyr : y < r) (hy : rightCDF X y = leftCDF X y) :
    markedLoss f X σ B - markedLoss f X σ (splitBin B l y r) =
      (r - l) * (markedFit X σ l r y - leftCDF X y) *
        (2 * fitTilt f l y r - (markedFit X σ l r y - leftCDF X y)) / ((y - l) * (r - y)) := by
  have hm : markedCDF X σ y = leftCDF X y := by unfold markedCDF; split_ifs <;> simp [hy]
  have hz : splitGap (y - l) (r - y) (markedMass X σ (l, r)) (markedMass X σ (l, y)) =
      markedFit X σ l r y - leftCDF X y := by
    rw [splitGap, show y - l + (r - y) = r - l by ring, markedFit, mul_div_assoc]
    simp only [markedMass, hm]; ring
  have hs := fitLoss_split hf hly hyr (markedMass X σ (l, r)) (markedMass X σ (l, y))
  rw [hz, show markedMass X σ (l, r) - markedMass X σ (l, y) = markedMass X σ (y, r) by
    simp only [markedMass]; ring] at hs
  rw [← hs, markedLoss, markedLoss, h.split_sum he hly hyr]
  ring

theorem MarkedMin.gap_sign (h : MarkedMin f X σ B) (hf : SquareInt f) (he : (l, r) ∈ B)
    (hly : l < y) (hyr : y < r) (hy : rightCDF X y = leftCDF X y) :
    (markedFit X σ l r y - leftCDF X y) *
      (2 * fitTilt f l y r - (markedFit X σ l r y - leftCDF X y)) ≤ 0 := by
  by_contra! hpos
  have h₁ := marked_split_loss (σ := σ) hf h.valid he hly hyr hy
  have h₂ := h.le_marked hf (h.valid.split he hly hyr trivial) h.zero h.one
  have ha := sub_pos.mpr hly
  have hb := sub_pos.mpr hyr
  have : 0 < (r - l) * (markedFit X σ l r y - leftCDF X y) *
      (2 * fitTilt f l y r - (markedFit X σ l r y - leftCDF X y)) / ((y - l) * (r - y)) := by
    rw [mul_assoc]
    exact div_pos (mul_pos (sub_pos.mpr (hly.trans hyr)) hpos) (mul_pos ha hb)
  linarith

theorem continuous_fitTilt (hf : SquareInt f) (l r : ℝ) : Continuous fun x => fitTilt f l x r := by
  unfold fitTilt
  exact (((continuous_id.sub continuous_const).mul continuous_const).div_const _).sub
    (intervalIntegral.continuous_primitive hf.one l)

theorem continuous_markedFit (X : Fin n → ℝ) (σ : ℝ → Bool) (l r : ℝ) :
    Continuous (markedFit X σ l r) := by unfold markedFit; fun_prop

/-- **No contact inside an occupied bin**, for positive tilt. Here `x` may be an observation,
and the fitted curve is compared with the count including it. -/
theorem MarkedMin.no_contact (h : MarkedMin f X σ B) (hf : SquareInt f) (he : (l, r) ∈ B)
    (hp : 0 < markedMass X σ (l, r)) (hlx : l < x) (hxr : x < r) (ht : 0 < fitTilt f l x r) :
    markedFit X σ l r x ≠ rightCDF X x := by
  intro hc
  have hH : 0 < markedMass X σ (l, r) / (r - l) := div_pos hp (sub_pos.mpr (hlx.trans hxr))
  have hcont : ContinuousAt (fun y => 2 * fitTilt f l y r - (markedFit X σ l r y - rightCDF X x)) x :=
    (((continuous_fitTilt hf l r).const_mul 2).sub
      ((continuous_markedFit X σ l r).sub continuous_const)).continuousAt
  have hpos : ∀ᶠ y in 𝓝[>] x, 0 < 2 * fitTilt f l y r - (markedFit X σ l r y - rightCDF X x) :=
    nhdsWithin_le_nhds (hcont.eventually_const_lt (by simp only [hc, sub_self]; linarith))
  obtain ⟨y, h₁, h₂, h₃⟩ := (hpos.and ((leftCDF_after X x).and (Ioo_mem_nhdsGT hxr))).exists
  have hz : 0 < markedFit X σ l r y - rightCDF X x := by
    rw [← hc]
    unfold markedFit
    linarith [mul_lt_mul_of_pos_right (sub_lt_sub_right h₃.1 l) hH]
  have := h.gap_sign hf he (hlx.trans h₃.1) h₃.2 (h₂.2.trans h₂.1.symm)
  rw [h₂.1] at this
  exact this.not_gt (mul_pos hz h₁)

/-- For negative tilt a split just before the contact lowers the loss. -/
theorem MarkedMin.no_contact_neg (h : MarkedMin f X σ B) (hf : SquareInt f) (he : (l, r) ∈ B)
    (hp : 0 < markedMass X σ (l, r)) (hlx : l < x) (hxr : x < r) (ht : fitTilt f l x r < 0) :
    markedFit X σ l r x ≠ leftCDF X x := by
  intro hc
  have hH : 0 < markedMass X σ (l, r) / (r - l) := div_pos hp (sub_pos.mpr (hlx.trans hxr))
  have hcont : ContinuousAt (fun y => 2 * fitTilt f l y r - (markedFit X σ l r y - leftCDF X x)) x :=
    (((continuous_fitTilt hf l r).const_mul 2).sub
      ((continuous_markedFit X σ l r).sub continuous_const)).continuousAt
  have hneg : ∀ᶠ y in 𝓝[<] x, 2 * fitTilt f l y r - (markedFit X σ l r y - leftCDF X x) < 0 :=
    nhdsWithin_le_nhds (hcont.eventually_lt_const (by simp only [hc, sub_self]; linarith))
  have hcount : ∀ᶠ y in 𝓝[<] x, leftCDF X y = leftCDF X x ∧ rightCDF X y = leftCDF X x := by
    have hle : 𝓝[<] x ≤ 𝓝[≤] x := nhdsWithin_mono _ Iio_subset_Iic_self
    filter_upwards [hle (leftCDF_before X x), self_mem_nhdsWithin] with y hy hyx
    exact ⟨hy, le_antisymm (rightCDF_le_leftCDF X hyx) (hy ▸ leftCDF_le_rightCDF X y)⟩
  obtain ⟨y, h₁, h₂, h₃⟩ := (hneg.and (hcount.and (Ioo_mem_nhdsLT hlx))).exists
  have hz : markedFit X σ l r y - leftCDF X x < 0 := by
    rw [← hc]
    unfold markedFit
    linarith [mul_lt_mul_of_pos_right (sub_lt_sub_right h₃.2 l) hH]
  have := h.gap_sign hf he h₃.1 (h₃.2.trans hxr) (h₂.2.trans h₂.1.symm)
  rw [h₂.1] at this
  exact this.not_gt (mul_pos_of_neg_of_neg hz h₁)

/-- **Forced contact.** Let the density be strictly increasing. Whenever the fitted curve of
a limiting minimizer equals the empirical distribution function at `x`, the left knot of the
bin containing `x` already has this rank. -/
theorem MarkedMin.contact_rank (h : MarkedMin f X σ B) (hf : SquareInt f)
    (hm : StrictMonoOn f (Icc 0 1)) (he : (l, r) ∈ B) (hx : x ∈ Ico l r)
    (hc : markedFit X σ l r x = rightCDF X x) : markedCDF X σ l = rightCDF X x := by
  rcases hx.1.eq_or_lt with rfl | hlx
  · rw [← hc, markedFit_left]
  obtain ⟨h0, hlr, h1⟩ := h.valid.proper _ he
  rcases (markedMass_nonneg (X := X) (σ := σ) hlr).eq_or_lt with hp | hp
  · rw [← hc, markedFit, ← hp]; simp
  · exact (h.no_contact hf he hp hlx hx.2 (fitTilt_pos hf (hm.mono (Icc_subset_Icc h0 h1))
      hlx hx.2) hc).elim

/-- Forced contact for `f(x) = 1/2 + x`. -/
theorem MarkedMin.contact_rank_linear (h : MarkedMin density X σ B) (he : (l, r) ∈ B)
    (hx : x ∈ Ico l r) (hc : markedFit X σ l r x = rightCDF X x) :
    markedCDF X σ l = rightCDF X x :=
  h.contact_rank density_squareInt (fun _ _ _ _ hab => add_lt_add_right hab _) he hx hc

/-- **Quantitative contact for ordinary partitions.** If the fitted curve meets the count at
`x` in an occupied bin and no observation lies in `(x, x+δ]`, a split at `x+δ` gains at least
`δ/(2n)` for small `δ`. So the partition is not within less than `δ/(2n)` of optimal. -/
theorem NearFit.contact_gap (h : NearFit X (fun _ => True) B τ) (hn : 0 < n)
    (he : (l, r) ∈ B) (hp : 0 < sampleMass X l r) (hlx : l < x) (hδ : 0 < δ) (hxr : x + δ < r)
    (hsmall : 2 * (δ * sampleHeight X l r) ≤ (x - l) * (r - x - δ))
    (hc : fittedCDF X l r x = rightCDF X x) (hgap : ∀ i, X i ∉ Ioc x (x + δ)) :
    δ / (2 * n) ≤ τ := by
  have hy : leftCDF X (x + δ) = rightCDF X x := by
    unfold leftCDF rightCDF
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : X i < x + δ ↔ X i ≤ x := by
      constructor
      · intro h'
        by_contra! h''
        exact hgap i ⟨h'', h'.le⟩
      · intro h'; linarith
    simp only [this]
  have hly : l < x + δ := by linarith
  have hw : 0 < r - l := by linarith
  have hz : fittedCDF X l r (x + δ) - leftCDF X (x + δ) = δ * sampleHeight X l r := by
    rw [hy, ← hc]; unfold fittedCDF; ring
  have hg := sampleGain_eq X hly hxr
  rw [hz] at hg
  have hH : 0 < sampleHeight X l r := div_pos hp hw
  have h₁ := gain_of_le_half (a := x + δ - l) (b := r - (x + δ)) (sub_pos.mpr hly)
    (sub_pos.mpr hxr) (mul_pos hδ hH).le (hsmall.trans (by nlinarith))
  rw [← hg, ← h.valid.split_loss he hly hxr X] at h₁
  have h₂ := h.bound _ (h.valid.split he hly hxr trivial)
  have h₃ : (x + δ - l + (r - (x + δ))) * (δ * sampleHeight X l r) / 2 =
      δ * sampleMass X l r / 2 := by
    unfold sampleHeight
    field_simp
    ring
  rw [h₃] at h₁
  have h₄ := sampleMass_lower hn hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₅ : δ / (2 * n) ≤ δ * sampleMass X l r / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

end OracleCount
