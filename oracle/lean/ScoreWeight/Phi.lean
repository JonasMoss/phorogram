module

public import GridGeneral

/-! # Two-sided bounds for the excess of a mesh, for all r > 0

A bound on φ(r) - `sharpC` for large r extends to all r > 0 at the price of a shift by M in the
lower bound (`excess_low`) and of a term K/r² in the upper bound (`excess_up`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk
variable {κ r₀ : ℝ}

/-- On bounded sets of r the excess of a mesh is bounded below. -/
theorem excess_gap (b : ℝ) :
    ∃ γ > 0, ∀ r, 0 < r → r ≤ b → γ ≤ GridGeneral.phi r - sharpC := by
  let a : ℝ := min 1 (1/(12*(sharpC+1)))
  have hC0 := sharpC_nonneg
  have ha : 0 < a := lt_min one_pos (by positivity)
  have hsmall (r : ℝ) (hr : 0 < r) (hra : r < a) : 1 ≤ GridGeneral.phi r - sharpC := by
    rw [le_sub_iff_add_le']
    refine le_trans ?_ (phi_ge hr)
    have h1 : r < 1 := hra.trans_le (min_le_left _ _)
    have h2 : r < 1/(12*(sharpC+1)) := hra.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ (by positivity)]
    have h4 : r^2 ≤ r := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 12*(sharpC+1) by positivity)
    linarith
  rcases (Icc a b).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun r hr hrb => hsmall r hr ?_⟩
    by_contra h
    have : r ∈ Icc a b := ⟨not_lt.1 h, hrb⟩
    rw [he] at this; exact this
  · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne
      (phi_cont.mono fun x (hx : x ∈ Icc a b) => ha.trans_le hx.1)
    refine ⟨min 1 (GridGeneral.phi x - sharpC),
      lt_min one_pos (sub_pos.2 (sharpC_lt_phi (ha.trans_le hx.1))), fun r hr hrb => ?_⟩
    rcases lt_or_ge r a with h | h
    · exact (min_le_left _ _).trans (hsmall r hr h)
    · exact (min_le_right _ _).trans
        (sub_le_sub_right (hmin (show r ∈ Icc a b from ⟨h, hrb⟩)) _)

/-- The lower bound for all r > 0. -/
theorem excess_low (hκ : 0 ≤ κ)
    (h : ∀ r, 0 < r → r₀ ≤ r → κ/√r ≤ GridGeneral.phi r - sharpC) :
    ∃ M, 0 ≤ M ∧ ∀ r, 0 < r → κ/√(r+M) ≤ GridGeneral.phi r - sharpC := by
  obtain ⟨γ, hγ, hg⟩ := excess_gap r₀
  refine ⟨((κ+1)/γ)^2, by positivity, fun r hr => ?_⟩
  rcases le_total r₀ r with h1 | h1
  · refine le_trans (div_le_div_of_nonneg_left hκ (Real.sqrt_pos.2 hr) ?_) (h r hr h1)
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (hg r hr h1)
    have h2 : (κ+1)/γ ≤ √(r + ((κ+1)/γ)^2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hr.le)
    have h3 : 0 < (κ+1)/γ := by positivity
    rw [div_le_iff₀ (h3.trans_le h2)]
    have h4 := mul_le_mul_of_nonneg_left h2 hγ.le
    rw [mul_div_cancel₀ _ hγ.ne'] at h4
    linarith

/-- The upper bound for all r > 0. -/
theorem excess_up (hκ : 0 ≤ κ)
    (h : ∀ r, 0 < r → r₀ ≤ r → GridGeneral.phi r - sharpC ≤ κ/√r) :
    ∃ K, 0 ≤ K ∧ ∀ r, 0 < r → GridGeneral.phi r - sharpC ≤ κ/√r + K/r^2 := by
  refine ⟨|r₀|^3 + 1, by positivity, fun r hr => ?_⟩
  have h0 : 0 ≤ (|r₀|^3+1)/r^2 := by positivity
  have h0' : 0 ≤ κ/√r := by positivity
  rcases le_total r₀ r with h1 | h1
  · linarith [h r hr h1]
  · have h2 : GridGeneral.phi r ≤ (|r₀|^3+1)/r^2 := by
      refine (phi_le hr).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have h3 : r^3 ≤ |r₀|^3 := pow_le_pow_left₀ hr.le (h1.trans (le_abs_self _)) 3
      have e : (r + 1/(12*r^2)) * r^2 = r^3 + 1/12 := by field_simp
      rw [e]; linarith
    linarith [sharpC_nonneg]

end OracleCount.ScoreWeight
