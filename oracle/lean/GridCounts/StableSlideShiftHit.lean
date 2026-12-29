module
public import GridCounts.StableSlideHit
public import GridCounts.StableCellBudget
import Mathlib.Tactic

/-! # Forced visits to overlapping intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Group starting positions into blocks of N shifts. A visit in one
cell can account for starts in its own block and the previous block.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {h L γ : ℝ} {N : ℕ}

private theorem slide_index {i : ℕ} {z : ℝ} (hh : 0 < h) (hN : 0 < N)
    (hL : L = N*h) (hl : i*h < z) (hr : z < i*h+L) :
    i+N ∈ Ico (⌊z/L⌋₊*N) (⌊z/L⌋₊*N+2*N) := by
  have hp : 0 < L := by rw [hL]; positivity
  have hz : 0 < z := lt_of_le_of_lt (by positivity) hl
  have h₀ := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hz.le hp.le))
  have h₁ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (z/L))
  have ha : ⌊z/L⌋₊*N < i+N := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ hh.le
    rw [Nat.cast_mul,Nat.cast_add,mul_assoc,add_mul,← hL]
    exact h₀.trans_lt hr
  have hb : i < ⌊z/L⌋₊*N+N := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ hh.le
    rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,← hL]
    rw [add_mul,one_mul] at h₁
    exact hl.trans h₁
  exact mem_Ico.mpr ⟨ha.le,by omega⟩

theorem slideHit_shift_card {T : Set ℝ} {r : ℝ} {w : Path × Path} {y : ℕ → ℝ} {m : ℕ}
    (hy : turnNear T 0 r γ (linePath w) y m) (hh : 0 < h) (hN : 0 < N)
    (hL : L = N*h) (J : Finset ℕ) :
    (J.filter fun i : ℕ => slideHit T r (i*h) (i*h+L) γ w).card ≤
      2*N*(occupiedCells L y m).card := by
  let A := occupiedCells L y m
  let U (j : ℕ) := Ico (j*N) (j*N+2*N)
  have hc : (A.biUnion U).card ≤ 2*N*A.card := by
    refine card_biUnion_le.trans ?_
    simp only [U,Nat.card_Ico,Nat.add_sub_cancel_left,sum_const,smul_eq_mul]
    exact (Nat.mul_comm _ _).le
  refine le_trans (card_le_card_of_injOn (fun i => i+N) ?_ ?_) hc
  · intro i hi
    obtain ⟨n,hn,hl,hr⟩ := (mem_filter.mp hi).2 hy
    have hn' : ⌊y n/L⌋₊ ∈ A :=
      mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hn),rfl⟩
    exact mem_biUnion.mpr ⟨_,hn',slide_index hh hN hL hl hr⟩
  · exact fun _ _ _ _ he => Nat.add_right_cancel he

theorem stable_slide_shift_hit {R : ℝ} (hR : 1 ≤ R) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {h L γ : ℝ} {N : ℕ}, 0 < h → 0 < N → L = N*h → L ≤ 1 → 0 ≤ γ → ∀ J : Finset ℕ,
        ∑ i ∈ J, lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w} ≤
          K*N/√L := by
  obtain ⟨C,hC,hc⟩ := stable_cell_mean hR
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with u hc hu k hk hl hr h L γ N hh hN hL hL' hγ J
  change 0 < u at hu
  have hp : 0 < L := by rw [hL]; positivity
  obtain ⟨V,hi,he,ha⟩ := hc k hk hl hr L hp (by linarith only [hR,hL'])
  have hf := sampleSites_finite 0 0 (u*k) hu
  let E (i : ℕ) := {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w}
  let f (i : ℕ) := (E i).indicator fun _ => (1:ℝ)
  have hm (i : ℕ) : MeasurableSet (E i) := measurableSet_slideHit hf _ _ _
  have hj (i) (_ : i ∈ J) : Integrable (f i) lineLaw := (integrable_const _).indicator (hm i)
  have hb : ∀ᵐ w ∂lineLaw, ∑ i ∈ J, f i w ≤ 2*N*V w := by
    filter_upwards [ha] with w hw
    obtain ⟨x,h₀,h₁,hx⟩ := lineBins_attained hk hu 0 w
    rw [show linePrice u 0 = 0 by simp [linePrice]] at hx
    have hr := hx.route h₀ h₁
    have hbound := (Nat.cast_le (α := ℝ)).mpr
      (slideHit_shift_card (hr.turnNear_of_best hf hx hγ) hh hN hL J)
    push_cast at hbound
    simp only [f,E,Set.indicator,sum_boole]
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (hw.2 (hr.turnNear_of_best hf hx (by norm_num))) (by positivity))
  have hsum := integral_mono_ae (integrable_finsetSum _ hj) (hi.const_mul _) hb
  rw [integral_finsetSum _ hj,integral_const_mul] at hsum
  refine (sum_congr rfl fun i _ =>
    (integral_indicator_one (μ := lineLaw) (hm i)).symm).trans_le (hsum.trans ?_)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(N:ℝ))).trans_eq (by ring)

end OracleCount.GridCone
