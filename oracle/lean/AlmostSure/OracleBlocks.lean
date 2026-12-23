module

public import AlmostSure.Regular
public import AlmostSure.Scale
import Mathlib.Tactic

/-! # The oracle loss is nearly the sum of the block values (Corollary 6) -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {v q : ℝ} {f g : ℝ → ℝ} {n K : ℕ} {z : ℕ → ℝ}

/-- The regular event depends on the density on [0,1] only. -/
theorem prim_ext {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim (ext f) x = prim f x := by
  refine intervalIntegral.integral_congr fun t ht => ext_eq ?_
  rw [uIcc_of_le hx.1] at ht
  exact ⟨ht.1, ht.2.trans hx.2⟩

theorem RegAt.ext (hv : 0 ≤ v) (hR : RegAt f n v q w) : RegAt (ext f) n v q w := by
  intro l r hl hr hlr
  rw [prim_ext ⟨by linarith, hr⟩, prim_ext ⟨hl, by linarith⟩]
  exact hR l r hl hr hlr

/-- The lower side, from Lemma 1. -/
theorem sum_val_le (hf : Continuous f) (hn : 0 < n) (hz : IsBlocks K z v) (hv : 0 < v)
    (X : Fin n → ℝ) :
    ∑ J ∈ Finset.range K, val f n 0 noCount K z J (draw n X) ≤ n * oracleLoss f X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : Nonempty {C : Bins // FreePartition C} :=
    ⟨⟨{(0,1)}, PartOn.free.mp (.single one_pos)⟩⟩
  rw [← div_le_iff₀' hn']
  refine le_ciInf fun B => ?_
  rw [div_le_iff₀' hn', ← cost_eq hf hn X B.2]
  obtain ⟨Q, h1, h2, -, -, h3⟩ := complete (PartOn.free.mpr B.2) (draw n X)
  have h4 := cut (A := noCount) hf n hz hv le_rfl (fun J _ => IsCount.zero _ _)
    (PartOn.free.mp h1) h2
  rw [h3 f n hf] at h4
  simpa using h4

/-- The upper side, from Lemma 5. -/
theorem oracle_le_sum (h : Dens f g) (hn : 0 < n) (hz : IsBlocks K z (4*v)) (hv : 0 < v)
    (hq : 0 ≤ q) (X : Fin n → ℝ) (hR : RegAt f n v q (draw n X)) :
    n * oracleLoss f X ≤ ∑ J ∈ Finset.range K, val f n 0 noCount K z J (draw n X) + 1 +
      3 * K * q + 16 * n * v^2 * ∫ x in Ioc 0 1 ∩ edges K z (2*v), g x ^ 2 := by
  have hK : (0:ℝ) < K := by exact_mod_cast hz.pos
  have hs (J : ℕ) : ∃ s, J < K → IsState (draw n X) (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) s ∧
      stateCost f n (draw n X) (z J) (z (J+1)) s ≤ val f n 0 noCount K z J (draw n X) + 1/K := by
    by_cases hJ : J < K
    · have hlt := hz.lt (by linarith) hJ
      have : Nonempty {s // IsState (draw n X) (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) s} :=
        let ⟨s, hs⟩ := exists_state (draw n X) hlt _ _; ⟨⟨s, hs⟩⟩
      obtain ⟨s, h1⟩ := exists_lt_of_ciInf_lt (f := fun s : {s // IsState (draw n X) (z J) (z (J+1))
        (J ≠ 0) (J+1 ≠ K) s} => stateVal f n 0 (noCount J) (draw n X) (z J) (z (J+1)) s.1)
        (lt_add_of_pos_right _ (one_div_pos.mpr hK))
      refine ⟨s.1, fun _ => ⟨s.2, ?_⟩⟩
      rw [stateVal, zero_mul, sub_zero] at h1
      exact h1.le
    · exact ⟨⟨0, 0, ∅⟩, fun h' => (hJ h').elim⟩
  choose s hs using hs
  obtain ⟨B, h1, h2, -⟩ := paste (E := ∅) h hn hz hv hq hR (fun J hJ => (hs J hJ).1) (by simp)
  have h3 : ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (s J) ≤
      ∑ J ∈ Finset.range K, val f n 0 noCount K z J (draw n X) + 1 := by
    refine (Finset.sum_le_sum fun J hJ => (hs J (Finset.mem_range.mp hJ)).2).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one_div_cancel hK.ne']
  have h4 := mul_le_mul_of_nonneg_left (oracleLoss_le f X h1) n.cast_nonneg
  rw [← cost_eq h.cont hn X h1] at h4
  linarith

/-- **Corollary 6.** -/
theorem oracle_blocks (h : H1Density f) : ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, RegSample f n (draw n X) →
      |n * oracleLoss f X - ∑ J ∈ Finset.range (blockNum n),
        val (ext f) n 0 noCount (blockNum n) (ends n) J (draw n X)| ≤ ρ n * (n:ℝ)^(1/3:ℝ) := by
  have hD := h.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  refine ⟨fun n => (n:ℝ)^(-(1/3):ℝ) + 3 * ((blockNum n : ℝ) * (n:ℝ)^(1/75 - 1/3:ℝ)) +
    16 * ∫ x in Ioc 0 1 ∩ edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2, ?_, ?_⟩
  · have := ((pow_tendsto_zero (a := -(1/3)) (by norm_num)).add
      ((blockNum_mul_tendsto (a := 1/75-1/3) (by norm_num)).const_mul 3)).add
      ((edges_tendsto hD).const_mul 16)
    simpa using this
  filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn X hR
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < (n:ℝ)^(-(1/3):ℝ) := by positivity
  have h1 := sum_val_le hD.cont hn hz (by linarith) X
  have h2 := oracle_le_sum hD hn hz hv (by positivity) X (RegAt.ext hv.le hR)
  rw [oracleLoss_ext] at h1 h2
  have e1 : (n:ℝ)^(-(1/3):ℝ) * (n:ℝ)^(1/3:ℝ) = 1 := by rw [← Real.rpow_add hn']; norm_num
  have e2 : (n:ℝ)^(1/75-1/3:ℝ) * (n:ℝ)^(1/3:ℝ) = (n:ℝ)^(1/75:ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  rw [abs_of_nonneg (by linarith)]
  rw [mul_assoc 16, mul_sq_third hn] at h2
  set I := ∫ x in Ioc 0 1 ∩ edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2
  calc _ ≤ 1 + 3 * blockNum n * (n:ℝ)^(1/75:ℝ) + 16 * (n:ℝ)^(1/3:ℝ) * I := by linarith
    _ = _ := by linear_combination -e1 - 3 * (blockNum n : ℝ) * e2

end OracleCount.AlmostSure
