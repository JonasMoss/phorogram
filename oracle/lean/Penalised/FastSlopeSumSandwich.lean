module
public import Penalised.FastSlopeSumLongMean
import Mathlib.Tactic

/-! Comparing short-bin counts of two selectors at distinct surcharges
on a common retained set. See oracle/notes/response-profile.md,
Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSandwich
open MeasureTheory SlopeSumSelector SlopeSumMeshTrim SlopeSumFit

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ}
  {α γ w h L K p v q r x δ η : ℝ} {F G : (Fin n → ℝ) → Bins}

theorem relax (hF : Pick μ f α γ w h L K p v q x δ F) (hd : δ ≤ 1) :
    Pick μ f α γ w h L K p v q x 1 F :=
  ⟨hF.coded,hF.near.mono fun _ h =>
    ⟨h.feasible,fun B hB => (h.bound B hB).trans (add_le_add le_rfl hd)⟩⟩

theorem fine [SFinite μ] (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K) (q : ℝ) :
    ∃ F, Pick μ f α γ w h L K p v q x (1/L) F := by
  have hL : 0 < L := by linarith only [J.safe.level]
  exact selector J hk q (by positivity)

variable [IsProbabilityMeasure μ]

/-- The two secants refer to the same retained sample set. Neither selector
has to attain the optimum, and the two tolerances may differ. -/
theorem counts (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K)
    (E : Set (Fin n → ℝ)) (hqr : q < r)
    (hF : Pick μ f α γ w h L K p v q x δ F) (hG : Pick μ f α γ w h L K p v r x η G)
    (hd : δ ≤ 1) (he : η ≤ 1) :
    trimmed μ E h L G ≤ trimmed μ E h L F + 2/((r-q)*L^4) := by
  have hp := sub_pos.mpr hqr
  have hL : 0 < L := by linarith only [J.safe.level]
  have hcancel : (r-q)*(2/((r-q)*L^4)) = 2*(1/L^4) := by field_simp
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,hcancel]
  linarith only [SlopeSumMeshTrim.unit E (relax hF hd) J hk r,
    SlopeSumMeshTrim.unit E (relax hG he) J hk q]

theorem scaled (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K)
    (E : Set (Fin n → ℝ)) (hqr : q < r)
    (hF : Pick μ f α γ w h L K p v q x δ F) (hG : Pick μ f α γ w h L K p v r x η G)
    (hd : δ ≤ 1) (he : η ≤ 1) :
    L*trimmed μ E h L G ≤ L*trimmed μ E h L F + 2/((r-q)*L^3) := by
  have hp := sub_pos.mpr hqr
  have hL : 0 < L := by linarith only [J.safe.level]
  refine (mul_le_mul_of_nonneg_left (counts J hk E hqr hF hG hd he) hL.le).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

end OracleCount.Penalised.Extreme.Fast.SlopeSumSandwich
