module
public import GridCounts.ConeTube

/-!
# Extending the tip event to the outer path

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The two outer
paths are measured from opposite endpoints of the short central
interval. Each is required to stay within c of the same fixed profile.
The 2c rise at the endpoints pays for that approximation and the
width c² of the middle part of the cone.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Displacement at distance d outwards from a central endpoint.
Rise linearly to 7 by distance 10⁻¹², stay there until 1/2 − 2·10⁻¹²,
then descend linearly to the flat buffer over a distance 10⁻¹². -/
def wing (d : ℝ) : ℝ :=
  max (-(1005/10^8)) (min 7 (min (7 * 10^12 * d)
    ((7 + 1005/10^8) * 10^12 * (1/2 - 1/10^12 - d) - 1005/10^8)))

theorem wing_cont : Continuous wing := by unfold wing; fun_prop

theorem wing_zero : wing 0 = 0 := by norm_num [wing]

private theorem wing_bounds (d : ℝ) : -(1005/10^8) ≤ wing d ∧ wing d ≤ 7 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem wing_flat {d : ℝ} (h : 1/2 - 1/10^12 ≤ d) : wing d = -(1005/10^8) := by
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  linarith

private theorem wing_wall {d : ℝ} (hl : 1/10^12 ≤ d) (hr : d ≤ 1/2 - 2/10^12) :
    7 ≤ wing d := by
  refine le_max_of_le_right (le_min le_rfl (le_min ?_ ?_)) <;> linarith

private theorem wing_cone {d : ℝ} (hl : 0 ≤ d) (hr : d ≤ 1/10^11) :
    600002 * d ≤ wing d := by
  refine le_max_of_le_right (le_min ?_ (le_min ?_ ?_)) <;> linarith

/-- Gluing the two translated copies of the profile to a short central
path preserves all the margins required to sample the event on a grid. -/
theorem wings_strict {c A B t : ℝ} {Y : ℝ → ℝ}
    (hc : 0 < c) (hu : c ≤ 1/10^25) (hA : A ≤ -256) (hB : 257 ≤ B)
    (ht : t ∈ Icc (1/2) (1/2+c^2))
    (hl : ∀ z ∈ Icc A (1/2), |Y z - Y (1/2) - wing (1/2-z)| ≤ c)
    (hr : ∀ z ∈ Icc (1/2+c^2) B, |Y z - Y (1/2+c^2) - wing (z-(1/2+c^2))| ≤ c)
    (h0 : |Y (1/2) - 1005/10^8| ≤ c)
    (hm : ∀ z ∈ Icc (1/2) (1/2+c^2), |Y z-Y (1/2)| ≤ 1000*c)
    (hmin : ∀ z ∈ Icc (1/2) (1/2+c^2), Y t+600002*|z-t| ≤ Y z)
    (hL : Y t+2*c ≤ Y (1/2))
    (hR : Y t+2*c ≤ Y (1/2+c^2)) :
    StrictTube (Icc A B) Y t := by
  have hsq : 600002*c^2 ≤ c := by nlinarith [mul_le_mul_of_nonneg_left hu hc.le]
  have cs := sq_nonneg c
  have left := abs_le.mp h0
  have right := abs_le.mp (hm (1/2+c^2) ⟨by linarith, le_rfl⟩)
  have mid := abs_le.mp (hm t ht)
  have bounds (z : ℝ) (hz : z ∈ Icc A B) : -(1/10^7) ≤ Y z ∧ Y z ≤ 8 := by
    rcases le_total z (1/2) with h|h
    · have he := abs_le.mp (hl z ⟨hz.1,h⟩)
      constructor <;> linarith only [hu,left,he,wing_bounds (1/2-z)]
    rcases le_total z (1/2+c^2) with h'|h'
    · constructor <;> linarith only [hu,left,abs_le.mp (hm z ⟨h,h'⟩)]
    · have he := abs_le.mp (hr z ⟨h',hz.2⟩)
      constructor <;> linarith only [hu,left,right,he,wing_bounds (z-(1/2+c^2))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · linarith only [hu,mid,left]
  · linarith only [hu,mid,left]
  · intro z hz
    rcases hz with hz|hz
    · have he := hl z ⟨hA.trans hz.1, by linarith [hz.2]⟩
      rw [wing_flat (by linarith [hz.2])] at he
      apply abs_le.mpr
      constructor <;> linarith only [hu,left,abs_le.mp he]
    · have he := hr z ⟨by linarith [hz.1], hz.2.trans hB⟩
      rw [wing_flat (by linarith [hz.1])] at he
      apply abs_le.mpr
      constructor <;> linarith only [hu,left,right,abs_le.mp he]
  · intro z hz
    exact (bounds z ⟨hA.trans hz.1, hz.2.trans hB⟩).1
  · intro z hz hz'
    by_cases h : |z-1/2| ≤ 1/10^11
    · exact Or.inl h
    refine Or.inr ?_
    rw [abs_le, not_and_or] at h
    rcases h with h|h
    · have he := abs_le.mp (hl z ⟨by linarith, by linarith⟩)
      have hw := wing_wall (d := 1/2-z) (by linarith) (by linarith)
      linarith only [hu,left,he,hw]
    · have he := abs_le.mp (hr z ⟨by linarith, by linarith⟩)
      have hw := wing_wall (d := z-(1/2+c^2)) (by linarith) (by linarith)
      linarith only [hu,left,right,he,hw]
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
    rcases le_total z (1/2) with h|h
    · have he := abs_le.mp (hl z ⟨by linarith,h⟩)
      have hw := wing_cone (d := 1/2-z) (by linarith) (by linarith)
      rw [abs_of_nonpos (by linarith [ht.1] : z-t ≤ 0)]
      linarith only [ht.2,hsq,hL,he,hw]
    rcases le_total z (1/2+c^2) with h'|h'
    · exact hmin z ⟨h,h'⟩
    · have he := abs_le.mp (hr z ⟨h', by linarith⟩)
      have hw := wing_cone (d := z-(1/2+c^2)) (by linarith) (by linarith)
      rw [abs_of_nonneg (by linarith [ht.2] : 0 ≤ z-t)]
      linarith only [ht.1,hsq,hR,he,hw]
  · intro r hr' z hz
    have hrb : r ∈ Icc A B := by
      rcases hr' with h|h <;> constructor <;> linarith [abs_le.mp h]
    apply abs_le.mpr
    constructor <;> linarith only [bounds r hrb, bounds z hz, abs_nonneg (z-r)]

end OracleCount.GridCone
