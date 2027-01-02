module
public import GridCounts.StableRampChord
public import GridCounts.StableSurplus
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Matching a long bin under a bound on the interpolated height gap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A site near the chord and far from both endpoints would save more than
the cost allowance by splitting the bin. Apply this first to rival knots
in a long bin, then to the two endpoints in the opposite direction.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {r γ H D b p : ℝ} {x y : ℕ → ℝ} {j m i : ℕ} {W : ℝ → ℝ}

theorem turnNear.ramp_exclude (hf : (S ∩ Icc 0 r).Finite) (hy : turnNear S 0 r γ W y m)
    (hi : i < m) (hb : 0 < b) (hD : 4*b ≤ D) (hw : D ≤ y (i+1)-y i)
    (hH : 8*H ≤ b*D) (hγ : 32*γ < b*D^2) (hp : p ∈ S) (hl : y i+b ≤ p)
    (hr : p+b ≤ y (i+1)) : H < |W p - rampHeight W y m p| := by
  have h₀ : 0 ∈ S := hy.1.left ▸ hy.1.mem 0 (Nat.zero_le _)
  have hm := hy.1.inc i hi
  have hₗ : y i ≤ p := by linarith only [hb,hl]
  have hᵣ : p ≤ y (i+1) := by linarith only [hb,hr]
  have hd : 0 < D := by linarith only [hb,hD]
  rw [hy.1.rampHeight_chord W hi hₗ hᵣ]
  by_contra! h
  have hrad : b*D/4 ≤ splitRadius p (y i) (y (i+1)) := by
    have hl' : 0 ≤ p-y i-b := by linarith only [hl]
    have hr' : 0 ≤ y (i+1)-p-b := by linarith only [hr]
    unfold splitRadius
    linarith only [mul_nonneg hl' hr',mul_le_mul_of_nonneg_left hw hb.le,
      mul_le_mul_of_nonneg_left hD hb.le,sq_nonneg b]
  have hdif : b*D/8 ≤ -splitSurplus W (y i) (y (i+1)) p := by
    unfold splitSurplus
    linarith only [hH,h,hrad]
  have hsum := hy.1.edgeExcess_bound hf (fee W id 0) (I:={i}) (by simpa using hi)
  rw [Finset.sum_singleton] at hsum
  have he := hsum.trans (sub_le_iff_le_add'.mpr hy.2)
  have ha := splitSurplus_abs (W:=W) hf h₀ (hy.1.site hi.le) (hy.1.site hi) hm ⟨hp,hₗ,hᵣ⟩
  simp only [Nat.succ_eq_add_one] at ha
  have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (splitSurplus W (y i) (y (i+1)) p))
    (sub_nonneg.mpr hm.le)
  have hprod := mul_le_mul hw hdif (by positivity) (sub_nonneg.mpr hm.le)
  linarith only [hγ,he,ha,hneg,hprod,mul_nonneg hb.le (sq_nonneg D)]

private theorem Route.ramp_bracket (hx : Route S 0 r x j) (hl : 0 ≤ p) (hr : p < r) :
    ∃ v < j, x v ≤ p ∧ p < x (v+1) := by
  have h : p < x j := hx.right ▸ hr
  have ht : ∃ k, p < x k := ⟨j,h⟩
  have hj := Nat.find_min' ht h
  have hk := Nat.find_spec ht
  generalize he : Nat.find ht = k at hj hk
  cases k with
  | zero => exact (hk.not_ge (hx.left.trans_le hl)).elim
  | succ v => exact ⟨v,hj,le_of_not_gt (Nat.find_min ht (show v < Nat.find ht by omega)),hk⟩

theorem turnNear.ramp_match (hf : (S ∩ Icc 0 r).Finite) (hx : turnNear S 0 r γ W x j)
    (hy : turnNear S 0 r γ W y m) (hi : i < m) (hb : 0 < b) (hD : 4*b ≤ D)
    (hw : D ≤ y (i+1)-y i) (hH : 8*H ≤ b*D) (hγ : 32*γ < b*D^2)
    (he : ∀ z ∈ Icc (y i) (y (i+1)), |rampHeight W x j z - rampHeight W y m z| ≤ H) :
    ∃ v < j, |x v - y i| ≤ b ∧ |x (v+1) - y (i+1)| ≤ b := by
  have hm := hy.1.inc i hi
  obtain ⟨v,hv,hl,hr⟩ := hx.1.ramp_bracket (add_nonneg (hy.1.site hi.le).2.1 hb.le)
    (by linarith only [hw,hD,hb,(hy.1.site hi).2.2])
  have hright : y (i+1) ≤ x (v+1)+b := by
    by_contra! h
    have he' := he (x (v+1)) ⟨by linarith only [hb,hr],by linarith only [hb,h]⟩
    rw [hx.1.rampHeight_knot W hv] at he'
    exact (hy.ramp_exclude hf hi hb hD hw hH hγ (hx.1.mem _ hv) hr.le h.le).not_ge he'
  refine ⟨v,hv,abs_le.mpr ⟨?_,by linarith only [hl]⟩,abs_le.mpr ⟨by linarith only [hright],?_⟩⟩
  · by_contra! h
    have he' := he _ ⟨le_rfl,hm.le⟩
    rw [hy.1.rampHeight_knot W hi.le,abs_sub_comm] at he'
    exact (hx.ramp_exclude hf hv hb hD (by linarith only [h,hright,hw]) hH hγ (hy.1.mem _ hi.le)
      (by linarith only [h]) hr.le).not_ge he'
  by_contra! h
  have he' := he _ ⟨hm.le,le_rfl⟩
  rw [hy.1.rampHeight_knot W hi,abs_sub_comm] at he'
  exact (hx.ramp_exclude hf hv hb hD (by linarith only [hl,h,hw]) hH hγ (hy.1.mem _ hi)
    (by linarith only [hl,hD,hw,hb]) (by linarith only [h])).not_ge he'

end OracleCount.GridCone
