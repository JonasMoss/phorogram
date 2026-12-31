module
public import GridCounts.StableSlideHit
public import GridCounts.StableCellBudget
public import GridCounts.StableCharge
import Mathlib.Tactic

/-! # Forced visits to overlapping intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Group starting positions into blocks of N shifts. A visit in one
cell can account for starts in its own block and the previous block.
Bound the occupied cells by truncated widths on coarse scales and by
the number of knots on fine scales.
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

theorem stable_slide_shift_hit_max {R : ℝ} (hR : 1 ≤ R) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {h L γ : ℝ} {N : ℕ}, 0 < h → 0 < N → L = N*h → L ≤ 1 → 0 ≤ γ → ∀ J : Finset ℕ,
        ∑ i ∈ J, lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w} ≤
          K*N/max (√L) (1/((1/u)^((1:ℝ)/5))) := by
  obtain ⟨C,hC,hc⟩ := stable_cell_mean hR
  obtain ⟨B,hB,hb⟩ := stable_mean
  have hR₀ := zero_lt_one.trans_le hR
  refine ⟨2*(C+B*R),by positivity,?_⟩
  filter_upwards [hc,hb,self_mem_nhdsWithin] with u hc hb hu k hk hl hr h L γ N hh hN hL hL' hγ J
  change 0 < u at hu
  have hp : 0 < L := by rw [hL]; positivity
  obtain ⟨V,hi,he,ha⟩ := hc k hk hl hr L hp (by linarith only [hR,hL'])
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  let W (p : Path × Path) := (lineBins k u 0 p:ℝ)+1
  have hw : Integrable W lineLaw := (integrable_lineBins hk hu 0).add (integrable_const _)
  have hw' : (∫ p, W p ∂lineLaw) ≤ B*R*t := by
    unfold W
    rw [integral_add (integrable_lineBins hk hu _) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    exact (hb k hk hl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr hB.le) ht.le)
  let U (p : Path × Path) := min (V p) (W p)
  have hi' : Integrable U lineLaw := hi.inf hw
  have he' : (∫ p, U p ∂lineLaw) ≤ (C+B*R)/max (√L) (1/t) := by
    rcases le_total (1/t) (√L) with hh|hh
    · rw [max_eq_left hh]
      exact (integral_mono hi' hi (fun _ => min_le_left _ _)).trans (he.trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sqrt_nonneg _)))
    rw [max_eq_right hh,one_div,div_inv_eq_mul]
    exact (integral_mono hi' hw (fun _ => min_le_right _ _)).trans (hw'.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) ht.le))
  have hf := sampleSites_finite 0 0 (u*k) hu
  let E (i : ℕ) := {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w}
  let f (i : ℕ) := (E i).indicator fun _ => (1:ℝ)
  have hm (i : ℕ) : MeasurableSet (E i) := measurableSet_slideHit hf _ _ _
  have hj (i) (_ : i ∈ J) : Integrable (f i) lineLaw := (integrable_const _).indicator (hm i)
  have hb : ∀ᵐ w ∂lineLaw, ∑ i ∈ J, f i w ≤ 2*N*U w := by
    filter_upwards [ha] with w hw
    obtain ⟨x,h₀,h₁,hx⟩ := lineBins_attained hk hu 0 w
    rw [show linePrice u 0 = 0 by simp [linePrice]] at hx
    have hr := hx.route h₀ h₁
    have hbound := (Nat.cast_le (α := ℝ)).mpr
      (slideHit_shift_card (hr.turnNear_of_best hf hx hγ) hh hN hL J)
    push_cast at hbound
    simp only [f,E,Set.indicator,sum_boole]
    refine hbound.trans (mul_le_mul_of_nonneg_left
      (le_min (hw.2 (hr.turnNear_of_best hf hx (by norm_num))) ?_) (by positivity))
    have hcount : (occupiedCells L x (lineBins k u 0 w)).card ≤ lineBins k u 0 w + 1 :=
      card_image_le.trans_eq (card_range _)
    unfold W
    exact_mod_cast hcount
  have hsum := integral_mono_ae (integrable_finsetSum _ hj) (hi'.const_mul _) hb
  rw [integral_finsetSum _ hj,integral_const_mul] at hsum
  refine (sum_congr rfl fun i _ =>
    (integral_indicator_one (μ := lineLaw) (hm i)).symm).trans_le (hsum.trans ?_)
  exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2*(N:ℝ))).trans_eq (by unfold t; ring)

theorem stable_slide_shift_hit {R : ℝ} (hR : 1 ≤ R) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {h L γ : ℝ} {N : ℕ}, 0 < h → 0 < N → L = N*h → L ≤ 1 → 0 ≤ γ → ∀ J : Finset ℕ,
        ∑ i ∈ J, lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w} ≤
          K*N/√L := by
  obtain ⟨K,hK,h⟩ := stable_slide_shift_hit_max hR
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with u hu k hk hl hr h L γ N hh hN hL hL' hγ J
  have hp : 0 < L := by rw [hL]; positivity
  exact (hu k hk hl hr hh hN hL hL' hγ J).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_left _ _))

end OracleCount.GridCone
