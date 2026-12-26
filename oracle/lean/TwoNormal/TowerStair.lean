module

public import TwoNormal.TowerRise
import Mathlib.Tactic

/-!
# A staircase with smooth steps

[0,1] has `M` cells of length `1/M`. `stair M τ C` rises by `1/M` at the left end of each cell
`m ∈ C`, on the part `τ` of the cell. It is constant elsewhere. Where all cells belong to `C` it is
close to `x` (`stair_tilt`).
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins

variable {M m : ℕ} {τ x y : ℝ} {C : Finset ℕ}

/-- The step in the cell `m`. -/
def riser (M : ℕ) (τ : ℝ) (m : ℕ) (x : ℝ) : ℝ := rise ((x * M - m) / τ)

theorem riser_zero (hτ : 0 < τ) (h : x * M ≤ m) : riser M τ m x = 0 :=
  rise_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)

theorem riser_one (hτ : 0 < τ) (h : m + τ ≤ x * M) : riser M τ m x = 1 :=
  rise_one ((one_le_div hτ).2 (by linarith))

theorem riser_nonneg : 0 ≤ riser M τ m x := rise_nonneg _

theorem riser_le : riser M τ m x ≤ 1 := rise_le _

theorem riser_mono (hτ : 0 < τ) (h : x ≤ y) : riser M τ m x ≤ riser M τ m y :=
  rise_mono (by gcongr)

theorem riser_smooth : ContDiff ℝ ∞ (riser M τ m) :=
  rise_smooth.comp (((contDiff_id.mul contDiff_const).sub contDiff_const).div_const _)

theorem foot_deriv (x : ℝ) :
    HasDerivAt (riser M τ m) (hump ((x * M - m) / τ) / humpMass * (M / τ)) x := by
  have h := (((hasDerivAt_id x).mul_const (M : ℝ)).sub_const (m : ℝ)).div_const τ
  rw [one_mul] at h
  exact HasDerivAt.comp x (rise_deriv _) h

/-- The staircase. -/
def stair (M : ℕ) (τ : ℝ) (C : Finset ℕ) (x : ℝ) : ℝ := (∑ m ∈ C, riser M τ m x) / M

theorem stair_smooth : ContDiff ℝ ∞ (stair M τ C) :=
  (ContDiff.sum fun _ _ => riser_smooth).div_const _

theorem stair_nonneg : 0 ≤ stair M τ C x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => riser_nonneg) (Nat.cast_nonneg _)

theorem stair_le (hM : 0 < M) (hC : C ⊆ Finset.range M) : stair M τ C x ≤ 1 := by
  rw [stair, div_le_one (by exact_mod_cast hM)]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => riser_le).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card hC).trans_eq (Finset.card_range M)

/-- The staircase has the same value at two places with no step between them. -/
theorem stair_same (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h : ∀ m ∈ C,
    ((m : ℝ) + 1 ≤ x * M ∧ (m : ℝ) + 1 ≤ y * M) ∨ (x * M ≤ m ∧ y * M ≤ m)) :
    stair M τ C x = stair M τ C y := by
  unfold stair
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rcases h m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [riser_one hτ (by linarith), riser_one hτ (by linarith)]
  · rw [riser_zero hτ h1, riser_zero hτ h2]

/-- In the cell `m ∈ C` only one step moves. -/
theorem stair_cell (hM : 0 < M) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hm : m ∈ C) (hx : (m : ℝ) ≤ x * M)
    (hx' : x * M ≤ m + 1) : stair M τ C x = stair M τ C (m / M) + riser M τ m x / M := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (m : ℝ) / M * M = m := by field_simp
  have h1 := stair_same (M := M) (C := C.erase m) (x := x) (y := m / M) hτ hτ1 fun m' hm' => by
    rw [e]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm') with h | h
    · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact .inl ⟨this.trans hx, this⟩
    · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
      exact .inr ⟨hx'.trans this, by linarith⟩
  have h2 (z : ℝ) : stair M τ C z = stair M τ (C.erase m) z + riser M τ m z / M := by
    rw [stair, stair, ← Finset.sum_erase_add _ _ hm, add_div]
  rw [h2, h2 (m / M), h1, riser_zero (m := m) hτ e.le]; ring

/-- The staircase with all steps is close to `x`. -/
theorem full_near (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |∑ m ∈ Finset.range M, riser M τ m x - x * M| ≤ 1 := by
  set k := ⌊x * M⌋₊ with hk
  have k1 : (k : ℝ) ≤ x * M := Nat.floor_le (by positivity)
  have k2 : x * M < k + 1 := Nat.lt_floor_add_one _
  have k3 : k ≤ M := by
    have : (k : ℝ) ≤ M := k1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)
    exact_mod_cast this
  have a1 : (k : ℝ) ≤ ∑ m ∈ Finset.range M, riser M τ m x := by
    calc (k : ℝ) = ∑ m ∈ Finset.range k, riser M τ m x := by
          refine ((Finset.sum_congr rfl fun m hm => riser_one hτ ?_).trans (by simp)).symm
          have : (m : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hm
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono k3)
          fun _ _ _ => riser_nonneg
  have a2 : ∑ m ∈ Finset.range M, riser M τ m x ≤ k + 1 := by
    calc _ ≤ ∑ m ∈ Finset.range M, if m < k + 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs with h
          · exact riser_le
          · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast not_lt.1 h
            exact (riser_zero hτ (by linarith)).le
      _ = ((Finset.range M).filter fun m => m < k + 1).card := by rw [Finset.sum_boole]
      _ ≤ ((Finset.range (k + 1)).card : ℕ) := by
          exact_mod_cast Finset.card_le_card fun m hm => Finset.mem_range.2 (Finset.mem_filter.1 hm).2
      _ = k + 1 := by simp
  rw [abs_le]; constructor <;> linarith

/-- **The tilt.** Between two places with all steps the staircase is close to a line of slope 1. -/
theorem stair_tilt (hM : 0 < M) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : C ⊆ Finset.range M) (h0 : 0 ≤ x)
    (hxy : x ≤ y) (h1 : y ≤ 1) (h : ∀ m < M, m ∉ C → ¬ (x * M ≤ m ∧ (m : ℝ) + 1 ≤ y * M)) :
    |stair M τ C y - stair M τ C x - (y - x)| ≤ 4 / M := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have a1 := abs_le.1 (full_near (M := M) hτ hτ1 h0 (hxy.trans h1))
  have a2 := abs_le.1 (full_near (M := M) hτ hτ1 (h0.trans hxy) h1)
  set D := Finset.range M \ C
  have e (z : ℝ) : ∑ m ∈ C, riser M τ m z =
      ∑ m ∈ Finset.range M, riser M τ m z - ∑ m ∈ D, riser M τ m z := by
    rw [← Finset.sum_sdiff hC]; ring
  have b1 : ∑ m ∈ D, riser M τ m x ≤ ∑ m ∈ D, riser M τ m y :=
    Finset.sum_le_sum fun m _ => riser_mono hτ hxy
  have b2 : ∑ m ∈ D, (riser M τ m y - riser M τ m x) ≤ 2 := by
    calc _ ≤ ∑ m ∈ D, if m ∈ ({⌊x * M⌋₊, ⌊y * M⌋₊} : Finset ℕ) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨m1, m2⟩ := Finset.mem_sdiff.1 hm
          split_ifs with h2
          · linarith [riser_le (M := M) (τ := τ) (m := m) (x := y),
              riser_nonneg (M := M) (τ := τ) (m := m) (x := x)]
          · by_cases c1 : y * M ≤ m
            · rw [riser_zero hτ c1]; linarith [riser_nonneg (M := M) (τ := τ) (m := m) (x := x)]
            by_cases c2 : (m : ℝ) + 1 ≤ x * M
            · rw [riser_one hτ (by linarith : (m : ℝ) + τ ≤ x * M)]
              linarith [riser_le (M := M) (τ := τ) (m := m) (x := y)]
            refine absurd ?_ h2
            rw [Finset.mem_insert, Finset.mem_singleton]
            have hxM : 0 ≤ x * M := by positivity
            have hyM : 0 ≤ y * M := mul_nonneg (h0.trans hxy) hM'.le
            by_cases c3 : x * M ≤ m
            · right
              have c4 : y * M < m + 1 := not_le.1 fun c4 =>
                h m (Finset.mem_range.1 m1) m2 ⟨c3, c4⟩
              exact ((Nat.floor_eq_iff hyM).2 ⟨(not_le.1 c1).le, c4⟩).symm
            · left
              exact ((Nat.floor_eq_iff hxM).2 ⟨(not_le.1 c3).le, not_le.1 c2⟩).symm
      _ = (D.filter fun m => m ∈ ({⌊x * M⌋₊, ⌊y * M⌋₊} : Finset ℕ)).card := by
          rw [Finset.sum_boole]
      _ ≤ (({⌊x * M⌋₊, ⌊y * M⌋₊} : Finset ℕ).card : ℕ) := by
          exact_mod_cast Finset.card_le_card fun m hm => (Finset.mem_filter.1 hm).2
      _ ≤ 2 := by exact_mod_cast Finset.card_le_two
  rw [Finset.sum_sub_distrib] at b2
  have e2 : stair M τ C y - stair M τ C x - (y - x) = ((∑ m ∈ C, riser M τ m y) -
      (∑ m ∈ C, riser M τ m x) - (y * M - x * M)) / M := by unfold stair; field_simp
  rw [e2, abs_div, abs_of_pos hM', e, e]
  gcongr
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The slope is 0 off the steps. -/
theorem stair_deriv (hτ : 0 < τ) (h : ∀ m ∈ C, x * M ∉ Ioo (m : ℝ) (m + τ)) :
    deriv (stair M τ C) x = 0 := by
  have h1 : HasDerivAt (stair M τ C)
      ((∑ m ∈ C, hump ((x * M - m) / τ) / humpMass * (M / τ)) / M) x :=
    (HasDerivAt.fun_sum fun m _ => foot_deriv x).div_const _
  rw [h1.deriv, Finset.sum_eq_zero, zero_div]
  intro m hm
  rw [hump_zero, zero_div, zero_mul]
  intro h2
  have h3 := (div_pos_iff_of_pos_right hτ).1 h2.1
  have h4 := (div_lt_one hτ).1 h2.2
  exact h m hm ⟨by linarith, by linarith⟩

/-- The places with a slope have small measure. -/
theorem stair_active (hM : 0 < M) (hτ : 0 < τ) (hC : C ⊆ Finset.range M) :
    volume {x | deriv (stair M τ C) x ≠ 0} ≠ ⊤ ∧
      volume.real {x | deriv (stair M τ C) x ≠ 0} ≤ τ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : {x | deriv (stair M τ C) x ≠ 0} ⊆ ⋃ m ∈ C, Ioo ((m : ℝ) / M) ((m + τ) / M) := by
    intro x hx
    by_contra h2
    refine hx (stair_deriv hτ fun m hm h3 => h2 (mem_iUnion₂.2 ⟨m, hm, ?_⟩))
    exact ⟨(div_lt_iff₀ hM').2 h3.1, (lt_div_iff₀ hM').2 h3.2⟩
  have h3 : volume (⋃ m ∈ C, Ioo ((m : ℝ) / M) ((m + τ) / M)) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun m _ => by simp)).ne
  refine ⟨((measure_mono h1).trans_lt h3.lt_top).ne, (measureReal_mono h1 h3).trans ?_⟩
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h4 (m : ℕ) : volume.real (Ioo ((m : ℝ) / M) ((m + τ) / M)) = τ / M := by
    rw [Real.volume_real_Ioo_of_le (by gcongr; linarith)]; ring
  simp only [h4, Finset.sum_const, nsmul_eq_mul]
  have h5 : (C.card : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_le_card hC).trans_eq (Finset.card_range M)
  calc (C.card : ℝ) * (τ / M) ≤ M * (τ / M) := by gcongr
    _ = τ := by field_simp

/-- All derivatives of the staircase are bounded. -/
theorem stair_bounded (hM : 0 < M) (hτ : 0 < τ) (hC : C ⊆ Finset.range M) (i : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (stair M τ C) x‖ ≤ B := by
  rcases i with _ | i
  · refine ⟨1, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg stair_nonneg]; exact stair_le hM hC
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : HasCompactSupport (deriv (stair M τ C)) :=
    HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := (M + τ) / M)) fun x hx => by
      refine stair_deriv hτ fun m hm h => hx ?_
      have h1 : (m : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.1 (hC hm)).le
      have h2 : 0 < x * M := (Nat.cast_nonneg m).trans_lt h.1
      exact ⟨(pos_of_mul_pos_left h2 hM'.le).le, (le_div_iff₀ hM').2 (by linarith [h.2])⟩
  have hd : ContDiff ℝ ∞ (deriv (stair M τ C)) := (contDiff_infty_iff_deriv.1 stair_smooth).2
  obtain ⟨B, hB⟩ := (hd.continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hs.iteratedFDeriv i)
  refine ⟨B, fun x => ?_⟩
  have := hB x
  rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at this

end TwoNormal
