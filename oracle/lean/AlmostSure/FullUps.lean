module

public import AlmostSure.Costs
import Mathlib.Tactic

/-! # Full partitions have no contacts

For a sample without ties a full partition has exactly one up-crossing in each occupied bin, so its
number of occupied bins is its number of up-crossings. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- An occupied full bin has no zero of the gap in its interior. -/
theorem full_gap_ne (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) {e : ℝ × ℝ} (he : e ∈ B)
    (hF : Full (draw n X) e.1 e.2) (ho : 0 < sampleMass X e.1 e.2) {y : ℝ} (hy : y ∈ Ioo e.1 e.2) :
    gap X B y ≠ 0 := by
  intro h0
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampleMass] at ho
    · exact hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlr := (hB.proper e he).2.1
  have hw := sub_pos.mpr hlr
  have h1 := gap_bin hB hX he (Ioo_subset_Icc_self hy)
  rw [h0, binCount, eq_comm, sub_eq_zero] at h1
  have hN : (0:ℝ) < cnt (draw n X) e.1 e.2 := by rw [cnt_draw]; positivity
  have h2 : (cnt (draw n X) e.1 y : ℝ) = (y-e.1)*(cnt (draw n X) e.1 e.2/(e.2-e.1)) := by
    rw [cnt_draw, cnt_draw, mul_sampleMass X hy.1.le, h1, sampleHeight]; ring
  set N := cnt (draw n X) e.1 e.2 with hNd
  set k := cnt (draw n X) e.1 y with hk
  have hy1 := sub_pos.mpr hy.1
  have h3 : (0:ℝ) < k := by rw [h2]; positivity
  have h4 : (k:ℝ) < N := by
    rw [h2, ← mul_div_assoc, div_lt_iff₀ hw, mul_comm (N:ℝ)]
    exact mul_lt_mul_of_pos_right (by linarith [hy.2]) hN
  refine hF k (by exact_mod_cast h3) (by exact_mod_cast h4) ?_
  rw [← hNd]
  have h5 : e.1 + k*((e.2-e.1)/N) = y := by rw [h2]; field_simp; ring
  rw [h5]

theorem full_no_contact (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i)
    (hF : ∀ e ∈ B, Full (draw n X) e.1 e.2) : contacts X B = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ ⟨e, he, ho, hy, h0⟩ =>
    full_gap_ne hB hX he (hF e he) ho hy h0

/-- Full partitions have one up-crossing in each occupied bin. -/
theorem full_ups (hB : FreePartition B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (hF : ∀ e ∈ B, Full (draw n X) e.1 e.2) :
    occupied X B = ups X B univ :=
  noContact_card hB hX hi (full_no_contact hB (fun i => (hX i).1.le) hF)

theorem occupied_eq (hn : 0 < n) (X : Fin n → ℝ) (B : Bins) :
    occupied X B = (occ (draw n X) B).card := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [occupied, occ]
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  rw [← Nat.cast_pos (α := ℝ), cnt_draw]
  exact ⟨fun h => by positivity, fun h => pos_of_mul_pos_right h hn'.le⟩

end OracleCount.AlmostSure
