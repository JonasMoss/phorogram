module

public import TwoNormal.TowerDens
public import TwoNormal.TowerStair
import Mathlib.Tactic

/-!
# Small steps on the flat intervals

`steps U M τ δ` is `δ` times a staircase with one step in each of the `M` cells of [0,1] where `U`
is constant, minus its mean. It is constant where `U` has no flat interval, and close to a line of
slope `δ` on each flat interval. The flat intervals of `U + steps U M τ δ` are short, since `U` or
the staircase moves in each cell.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open CantorBins.Bumps (dens dens_eq dens_zero)

variable {U V : ℝ → ℝ} {M m : ℕ} {τ δ x y a b c : ℝ} {S : Set ℝ}

open Classical in
/-- The cells where `U` is constant. -/
def cells (U : ℝ → ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun m => ∃ c, ∀ x ∈ Ioo ((m : ℝ) / M) ((m + 1) / M), U x = c

theorem mem_cells : m ∈ cells U M ↔ m < M ∧
    ∃ c, ∀ x ∈ Ioo ((m : ℝ) / M) ((m + 1) / M), U x = c := by
  classical
  rw [cells, Finset.mem_filter, Finset.mem_range]

theorem cells_sub (U : ℝ → ℝ) (M : ℕ) : cells U M ⊆ Finset.range M :=
  fun _ h => Finset.mem_range.2 (mem_cells.1 h).1

/-- The steps, with mean 0. -/
def steps (U : ℝ → ℝ) (M : ℕ) (τ δ x : ℝ) : ℝ :=
  δ * (stair M τ (cells U M) x - ∫ t in (0 : ℝ)..1, stair M τ (cells U M) t)

theorem steps_smooth : ContDiff ℝ ∞ (steps U M τ δ) :=
  contDiff_const.mul (stair_smooth.sub contDiff_const)

theorem steps_mean : ∫ t in (0 : ℝ)..1, steps U M τ δ t = 0 := by
  simp only [steps]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (stair_smooth.continuous.intervalIntegrable _ _) (by simp)]
  simp

theorem steps_same (h : stair M τ (cells U M) x = stair M τ (cells U M) y) :
    steps U M τ δ x = steps U M τ δ y := by simp only [steps, h]

theorem steps_deriv (x : ℝ) : deriv (steps U M τ δ) x = δ * deriv (stair M τ (cells U M)) x := by
  unfold steps
  rw [deriv_const_mul _ ((stair_smooth.differentiable (by simp) x).sub_const _), deriv_sub_const]

theorem steps_active (hM : 0 < M) (hτ : 0 < τ) :
    volume.real {x ∈ Ioo (0 : ℝ) 1 | deriv (steps U M τ δ) x ≠ 0} ≤ τ := by
  obtain ⟨h1, h2⟩ := stair_active hM hτ (cells_sub U M)
  refine (measureReal_mono (fun x hx => ?_) h1).trans h2
  exact fun h => hx.2 (by rw [steps_deriv, h, mul_zero])

/-- **The steps are as small as we like**, with finitely many derivatives. -/
theorem steps_small (hM : 0 < M) (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (steps U M τ δ) x‖ ≤ ε := by
  set I := ∫ t in (0 : ℝ)..1, stair M τ (cells U M) t
  let g : ℝ → ℝ := fun x => stair M τ (cells U M) x - I
  have hg : ContDiff ℝ ∞ g := stair_smooth.sub contDiff_const
  have h1 (i : ℕ) : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ B := by
    rcases i with _ | i
    · refine ⟨1 + |I|, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (by
        gcongr; rw [abs_of_nonneg stair_nonneg]; exact stair_le hM (cells_sub U M))
    · obtain ⟨B, hB⟩ := stair_bounded (τ := τ) hM hτ (cells_sub U M) (i + 1)
      refine ⟨B, fun x => ?_⟩
      have := hB x
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ'] at this ⊢
      rwa [show deriv g = deriv (stair M τ (cells U M)) from funext fun x => deriv_sub_const _]
  choose B hB using h1
  set T := ∑ i ∈ Finset.range (k + 1), |B i| + 1
  have hT : 0 < T := by positivity
  refine ⟨ε / T, by positivity, fun δ h0 hδ i hi x => ?_⟩
  have e : steps U M τ δ = δ • g := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hg.of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, Real.norm_of_nonneg h0.le]
  have h2 := Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  calc δ * ‖iteratedFDeriv ℝ i g x‖ ≤ ε / T * T := by
        gcongr; linarith [hB i x, le_abs_self (B i)]
    _ = ε := by field_simp

/-- **No steps where `U` has no flat interval.** -/
theorem Mild.steps_free (h : Mild U) (hM : 0 < M) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hf : Free U a b) :
    ∃ c, ∀ x ∈ Ioo a b, steps U M τ δ x = c := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨steps U M τ δ ((a + b) / 2), fun x hx => steps_same (stair_same hτ hτ1 fun m hm => ?_)⟩
  obtain ⟨hm1, c, hc⟩ := mem_cells.1 hm
  have h1 : (m : ℝ) / M < (m + 1) / M := by gcongr; linarith
  have h2 : ((m : ℝ) + 1) / M ≤ 1 := by
    rw [div_le_one hM']; exact_mod_cast hm1
  have h3 := hf _ (h.flat_of_const (by positivity) h1 h2 hc)
  have hab : a < b := hx.1.trans hx.2
  rw [Ioo_disjoint_Ioo, min_le_iff] at h3
  rcases h3 with h3 | h3
  · left
    have h4 : (m + 1 : ℝ) / M ≤ a := (le_max_iff.1 h3).resolve_left (not_le.2 h1)
    rw [div_le_iff₀ hM'] at h4
    constructor <;> nlinarith [hx.1]
  · right
    have h4 : b ≤ (m : ℝ) / M := (le_max_iff.1 h3).resolve_right (not_le.2 hab)
    rw [le_div_iff₀ hM'] at h4
    constructor <;> nlinarith [hx.2]

/-- **The steps are a tilt** on each flat interval. -/
theorem Mild.steps_tilt (h : Mild U) (hM : 0 < M) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ)
    (hS : IsFlat (dens U) S) : ∃ κ, ∀ x ∈ S, |steps U M τ δ x - (κ + δ * x)| ≤ δ * (4 / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨h1, c, hc⟩ := h.flat_const hS
  obtain ⟨z, hz⟩ := hS.nonempty
  have key {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) :
      |stair M τ (cells U M) y - stair M τ (cells U M) x - (y - x)| ≤ 4 / M := by
    refine stair_tilt hM hτ hτ1 (cells_sub U M) (h1 hx).1.le hxy (h1 hy).2.le
      fun m hm hmC h2 => hmC (mem_cells.2 ⟨hm, c, fun t ht => hc t (hS.interval.out hx hy ?_)⟩)
    exact ⟨((le_div_iff₀ hM').2 h2.1).trans ht.1.le, ht.2.le.trans ((div_le_iff₀ hM').2 h2.2)⟩
  refine ⟨steps U M τ δ z - δ * z, fun x hx => ?_⟩
  have e : steps U M τ δ x - (steps U M τ δ z - δ * z + δ * x) =
      δ * (stair M τ (cells U M) x - stair M τ (cells U M) z - (x - z)) := by
    unfold steps; ring
  rw [e, abs_mul, abs_of_pos hδ]
  gcongr
  rcases le_total z x with h2 | h2
  · exact key hz hx h2
  · have := key hx hz h2
    rwa [← abs_neg, show -(stair M τ (cells U M) x - stair M τ (cells U M) z - (x - z)) =
      stair M τ (cells U M) z - stair M τ (cells U M) x - (z - x) by ring]

/-- In a cell where `U` is not constant there are no steps. -/
theorem steps_off (hM : 0 < M) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hm : m ∉ cells U M)
    (hx : x ∈ Icc ((m : ℝ) / M) ((m + 1) / M)) : steps U M τ δ x = steps U M τ δ (m / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine steps_same (stair_same hτ hτ1 fun m' hm' => ?_)
  have h1 := (div_le_iff₀ hM').1 hx.1
  have h2 := (le_div_iff₀ hM').1 hx.2
  have e : (m : ℝ) / M * M = m := by field_simp
  rw [e]
  rcases lt_or_gt_of_ne (fun h => hm (h ▸ hm') : m' ≠ m) with h | h
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact .inl ⟨this.trans h1, this⟩
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
    exact .inr ⟨h2.trans this, by linarith⟩

/-- **The flat intervals with steps are short.** -/
theorem Mild.steps_short (h : Mild U) (hV : Mild fun x => U x + steps U M τ δ x) (hM : 0 < M)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hS : IsFlat (dens fun x => U x + steps U M τ δ x) S)
    (hx : x ∈ S) (hy : y ∈ S) : y - x ≤ 2 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  by_contra! hlt
  obtain ⟨h1, c, hc⟩ := hV.flat_const hS
  rw [div_lt_iff₀ hM'] at hlt
  set m := ⌈x * M⌉₊
  have a1 : x * M ≤ m := Nat.le_ceil _
  have a2 : (m : ℝ) < x * M + 1 := Nat.ceil_lt_add_one (mul_nonneg (h1 hx).1.le hM'.le)
  have a3 : (m : ℝ) + 1 < y * M := by nlinarith
  have sub : Icc ((m : ℝ) / M) ((m + 1) / M) ⊆ S := fun t ht => hS.interval.out hx hy
    ⟨((le_div_iff₀ hM').2 a1).trans ht.1, ht.2.trans ((div_le_iff₀ hM').2 a3.le)⟩
  have a4 : (m : ℝ) / M < (m + 1) / M := by gcongr; linarith
  have l1 := left_mem_Icc.2 a4.le
  have r1 := right_mem_Icc.2 a4.le
  by_cases hm : m ∈ cells U M
  · obtain ⟨-, d, hd⟩ := mem_cells.1 hm
    have h2 : EqOn U (fun _ => d) (Icc ((m : ℝ) / M) ((m + 1) / M)) := by
      rw [← closure_Ioo a4.ne]
      exact EqOn.closure hd h.smooth.continuous continuous_const
    have e : ((m : ℝ) + 1) / M * M = m + 1 := by field_simp
    have h3 := stair_cell (C := cells U M) (x := (m + 1) / M) hM hτ hτ1 hm (by rw [e]; linarith)
      e.le
    rw [riser_one hτ (by rw [e]; linarith)] at h3
    have h4 := hc _ (sub l1)
    have h5 := hc _ (sub r1)
    rw [h2 l1] at h4
    rw [h2 r1] at h5
    have h6 : steps U M τ δ ((m + 1) / M) - steps U M τ δ (m / M) = δ * (1 / M) := by
      unfold steps; rw [h3]; ring
    have : 0 < δ * (1 / M) := by positivity
    linarith
  · refine hm (mem_cells.2 ⟨?_, c - steps U M τ δ (m / M), fun t ht => ?_⟩)
    · have : (m : ℝ) + 1 < M := a3.trans_le (mul_le_of_le_one_left hM'.le (h1 hy).2.le)
      exact_mod_cast (lt_add_one (m : ℝ)).trans this
    · have ht' := Ioo_subset_Icc_self ht
      have h2 := hc _ (sub ht')
      rw [steps_off hM hτ hτ1 hm ht'] at h2
      linarith

end TwoNormal
