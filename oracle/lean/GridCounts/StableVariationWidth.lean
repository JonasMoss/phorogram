module
public import GridCounts.StableWidth
import Mathlib.Tactic

/-! # Total width after truncating every bin

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Charge T to bins longer than T/4, then repeat at threshold T/4.
The mean charges decrease geometrically and the recursion ends
below the lattice spacing, uniformly for the entire route family.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real Filter OracleCount.Penalised.Local
open scoped Topology

private theorem width_step {S : Set ℝ} {x : ℕ → ℝ} {j : ℕ} {l r T : ℝ}
    (hx : Route S l r x j) (hT : 0 < T) :
    (∑ i ∈ Finset.range j, min T (x (i+1)-x i)) ≤
      T*((longBins x j (T/4)).card:ℝ) +
        ∑ i ∈ Finset.range j, min (T/4) (x (i+1)-x i) := by
  have he : T*((longBins x j (T/4)).card:ℝ) = ∑ _i ∈ longBins x j (T/4), T := by
    simp [mul_comm]
  rw [he,longBins,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h
  · have hp := sub_pos.mpr (hx.inc _ (Finset.mem_range.mp hi))
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min (by positivity) hp.le))
  · rw [zero_add,min_eq_right (le_of_not_gt h)]
    exact min_le_right _ _

theorem stable_variation_width (R : ℝ) (hR : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ T : ℝ, 0 < T → T ≤ 1 →
      ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧ (∫ p, V p ∂lineLaw) ≤ C * √T ∧
        ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          (∑ i ∈ Finset.range j, min T (x (i+1)-x i)) ≤ V p := by
  obtain ⟨C,hC,hw⟩ := stable_width R hR
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw' hu k hk _ hkR T hT hT'
  change 0 < u at hu
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hu hT) (by norm_num : (1:ℝ)/4 < 1)
  replace hn := (lt_div_iff₀ hT).mp hn
  induction n generalizing T with
  | zero =>
    rw [pow_zero,one_mul] at hn
    obtain ⟨U,hi,he,ha⟩ := hw' k hk hkR T hT (hT'.trans hR)
    refine ⟨fun p => T*U p,hi.const_mul _,?_,?_⟩
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left he hT.le).trans ?_
      have h : T*(C/√T) = C*√T := by
        field_simp
        rw [sq_sqrt hT.le]
      rw [h]
      nlinarith [mul_pos hC (sqrt_pos.mpr hT)]
    · filter_upwards [ha] with p hp
      refine ⟨mul_nonneg hT.le hp.1,?_⟩
      intro x j hx
      have hall : longBins x j T = Finset.range j := by
        refine Finset.filter_true_of_mem ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact hn.trans_le (lattice_sep 0 hu _ (hx.1.mem i hi'.le)
          _ (hx.1.mem _ hi') (hx.1.inc i hi'))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.2 hx) hT.le)
      rw [hall]
      exact (Finset.sum_le_sum fun i _ => min_le_left T (x (i+1)-x i)).trans_eq
        (by simp [mul_comm])
  | succ n ih =>
    have hq : T/4 ≤ 1 := by linarith
    obtain ⟨U,hi,he,ha⟩ := hw' k hk hkR (T/4) (by positivity) (hq.trans hR)
    obtain ⟨V,hj,hf,hb⟩ := ih (T/4) (by positivity) hq
      (by rw [pow_succ] at hn; linarith only [hn])
    refine ⟨fun p => T*U p + V p,(hi.const_mul _).add hj,?_,?_⟩
    · rw [integral_add (hi.const_mul _) hj,integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left he hT.le) hf).trans_eq ?_
      rw [sqrt_div hT.le,show √(4:ℝ) = 2 by norm_num]
      field_simp
      rw [sq_sqrt hT.le]
      ring
    · filter_upwards [ha,hb] with p hp hp'
      refine ⟨add_nonneg (mul_nonneg hT.le hp.1) hp'.1,?_⟩
      intro x j hx
      exact (width_step hx.1 hT).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hp.2 hx) hT.le) (hp'.2 hx))

end OracleCount.GridCone
