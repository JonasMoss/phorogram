module
public import GridCounts.StableVisitRough
import Mathlib.Tactic

/-! # Increments next to selected knots and interior contacts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Within a single lattice step the chord contributes at most the slope
bound times the mesh. Splitting at a contact adds at most the height
allowance, even if one of the pieces has length exactly one step.
-/

open Set (Icc)
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem visitSmooth_edge {u H C b c A : ℝ} {W : ℝ → ℝ}
    (hu : 0 < u) (hH : 0 < H) (hA : 0 ≤ A) (hbc : b+u ≤ c)
    (hs : |W c-W b| ≤ C*(c-b)+A) (he : ¬visitEnd u H W b c) :
    |W (b+u) - W b| ≤ H+C*u+A ∧ |W c - W (c-u)| ≤ H+C*u+A := by
  have hd : 0 < c-b := by linarith
  have h : |u/(c-b)*(W c-W b)| ≤ C*u+A := by
    rw [abs_mul,abs_of_pos (div_pos hu hd)]
    refine (mul_le_mul_of_nonneg_left hs (div_pos hu hd).le).trans ?_
    rw [mul_add,show u/(c-b)*(C*(c-b)) = C*u by field_simp]
    exact add_le_add le_rfl (mul_le_of_le_one_left hA ((div_le_iff₀ hd).mpr (by linarith)))
  rcases hbc.eq_or_lt with hbc|hbc
  · rw [← hbc,add_sub_cancel_left,div_self hu.ne',one_mul] at h
    rw [← hbc,add_sub_cancel_right]
    exact ⟨by linarith only [h,hH],by linarith only [h,hH]⟩
  have hl : |W (b+u) - splitChord W (b+u) b c| ≤ H :=
    le_of_not_gt fun hg => he ⟨hbc,Or.inl hg⟩
  have hr : |W (c-u) - splitChord W (c-u) b c| ≤ H :=
    le_of_not_gt fun hg => he ⟨hbc,Or.inr hg⟩
  have h₁ : |splitChord W (b+u) b c - W b| ≤ C*u+A := by
    simpa only [splitChord,add_sub_cancel_left] using h
  have h₂ : |W c - splitChord W (c-u) b c| ≤ C*u+A := by
    rw [show W c - splitChord W (c-u) b c = u/(c-b)*(W c-W b) by
      unfold splitChord
      field_simp
      ring]
    exact h
  rw [abs_sub_comm] at hr
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add hl h₁).trans_eq (by ring))
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ hr).trans_eq (by ring))

theorem visitSmooth_knot {u H C a b c : ℝ} {W : ℝ → ℝ} (hu : 0 < u) (hH : 0 < H)
    (h₁ : a+u ≤ b) (h₂ : b+u ≤ c) (ha : |W b-W a| ≤ C*|b-a|)
    (hb : |W c-W b| ≤ C*|c-b|) (he : ¬visitEnd u H W a b) (hf : ¬visitEnd u H W b c) :
    visitSmooth u (H+C*u) W b := by
  rw [abs_of_pos (by linarith : 0 < b-a)] at ha
  rw [abs_of_pos (by linarith : 0 < c-b)] at hb
  constructor
  · simpa only [add_zero] using
      (visitSmooth_edge (C:=C) hu hH le_rfl h₁ (by simpa using ha) he).2
  simpa only [add_zero] using
    (visitSmooth_edge (C:=C) hu hH le_rfl h₂ (by simpa using hb) hf).1

theorem visitSmooth_contact {u H C b c z D A : ℝ} {W : ℝ → ℝ} (hu : 0 < u) (hH : 0 < H)
    (h₁ : z ∈ latticeSites 0 u ∩ Icc (b+u) (c-u)) (h₂ : c-b ≤ D)
    (hs : |W c-W b| ≤ C*|c-b|) (hz : |W z - splitChord W z b c| ≤ A)
    (he : ¬visitRough u D A H W b c) : visitSmooth u (H+C*u+A) W z := by
  have hl := h₁.2.1
  have hr : z+u ≤ c := by linarith only [h₁.2.2]
  have hd : 0 < c-b := by linarith
  have hA := (abs_nonneg _).trans hz
  rw [abs_of_pos hd] at hs
  have hbound {d : ℝ} (hp : 0 < d) : |d/(c-b)*(W c-W b)| ≤ C*d := by
    rw [abs_mul,abs_of_pos (div_pos hp hd)]
    exact (mul_le_mul_of_nonneg_left hs (div_pos hp hd).le).trans_eq (by field_simp)
  have h₃ : |splitChord W z b c - W b| ≤ C*(z-b) := by
    rw [splitChord,add_sub_cancel_left]
    exact hbound (by linarith)
  have h₄ : |W c - splitChord W z b c| ≤ C*(c-z) := by
    rw [show W c - splitChord W z b c = (c-z)/(c-b)*(W c-W b) by
      unfold splitChord
      field_simp
      ring]
    exact hbound (by linarith)
  have h₅ : |W z-W b| ≤ C*(z-b)+A :=
    (abs_sub_le _ _ _).trans ((add_le_add hz h₃).trans_eq (add_comm _ _))
  have h₆ : |W c-W z| ≤ C*(c-z)+A :=
    (abs_sub_le _ _ _).trans (add_le_add h₄ ((abs_sub_comm _ _).trans_le hz))
  exact ⟨(visitSmooth_edge hu hH hA hl h₅ (fun h => he ⟨h₂,z,h₁,hz,.inl h⟩)).2,
    (visitSmooth_edge hu hH hA hr h₆ (fun h => he ⟨h₂,z,h₁,hz,.inr h⟩)).1⟩

end OracleCount.GridCone
