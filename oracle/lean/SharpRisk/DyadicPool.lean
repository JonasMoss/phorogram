module

public import SharpRisk.Pooled
public import GeneralPilot.Regular

/-! # Pooling whole families on dyadic levels

A fixed finite number of families can compete at every level in the
spline rule. The choice includes the original sharp spline candidates.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {α : Type} [Fintype α] {F : α → ℕ → ℝ → ℝ → ℝ}

/-- The common levels are 1, 2, ..., 2^(top n + b), in powers of two. -/
def dyadicPool (F : α → ℕ → ℝ → ℝ → ℝ) (b n : ℕ) (j : α × Fin (top n + b + 1)) :=
  F j.1 (2^(j.2 : ℕ))

theorem dyadic_small (α : Type) [Fintype α] (b : ℕ) :
    Tendsto (fun n => (Fintype.card (α × Fin (top n + b + 1)):ℝ) / (n:ℝ)^(1/3:ℝ))
      atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have h2 : Tendsto (fun m : ℕ => (1 / 2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (((h1.add (h2.const_mul ((b:ℝ)+1))).comp top_tendsto).const_mul (Fintype.card α : ℝ))
  simp only [add_zero, mul_zero, Function.comp_apply, pow_one, one_div, inv_pow] at h3
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  have h := top_le hn
  push_cast at h
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans_eq (by ring)

theorem relaxColumn {K : ℝ → ℝ → ℝ} {A D D' : ℝ}
    (h : GoodKernel A D K) (hle : D ≤ D') : GoodKernel A D' K :=
  ⟨h.meas, h.op, h.adj, h.col_memLp, fun t ht => (h.col t ht).trans hle⟩

/-- The quadratic bound allows up to order J² Bernstein cells at level J. -/
theorem dyadic_ok (b : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (good : ∀ a (J : ℕ), 0 < J → GoodKernel 1 (D * (J:ℝ)^2) (F a J))
    (cols : ∀ a (J : ℕ), 0 < J → ∀ t, MemLp (fun x => F a J x t) 2 unitVol) :
    MenuOK (dyadicPool F b) where
  meas _ j := (good j.1 _ (by positivity)).meas
  cols _ j := cols j.1 _ (by positivity)
  small := dyadic_small α b
  good := by
    refine ⟨1,D * ((2^b : ℕ):ℝ)^2, fun n hn j => ?_⟩
    have h := good j.1 (2^(j.2 : ℕ)) (by positivity)
    have he : ((2^(j.2:ℕ) : ℕ):ℝ) ≤ (2^(top n + b) : ℕ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp j.2.2))
    have hT : ((n:ℝ)^(1/3:ℝ))^2 ≤ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      calc
        _ ≤ (n:ℝ)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        _ = _ := Real.rpow_one _
    conv_rhs at he => rw [add_comm (top n), pow_add, Nat.cast_mul]
    have hle := he.trans (mul_le_mul_of_nonneg_left (top_le (by omega)) (by positivity))
    have hs := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow] at hs
    refine relaxColumn h ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left hT (sq_nonneg _))) hD

/-- The original spline grid at b = 0, or b extra levels. -/
def poolGrid (b n : ℕ) : ℕ := (top n + b + 1) * 2^(top n + b)

theorem poolGrid_fine (b : ℕ) :
    Tendsto (fun n => (poolGrid b n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  have h : Tendsto (fun n => (top n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp top_tendsto
  refine tendsto_atTop_mono' atTop ?_ (h.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity), poolGrid, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((2^top n : ℕ):ℝ) ≤ (2^(top n + b) : ℕ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (top n:ℝ) ≤ ((top n + b : ℕ):ℝ) + 1 := by push_cast; linarith
  exact (show (top n:ℝ) / 2 * (n:ℝ)^(1/3:ℝ) ≤ top n * ((2^top n : ℕ):ℝ) by
    linarith only [mul_le_mul_of_nonneg_left (lt_top n).le (Nat.cast_nonneg (α := ℝ) (top n))]).trans
      (mul_le_mul h2 h1 (by positivity) (by positivity))

theorem dyadic_sharp {b : ℕ} (hk : MenuOK (dyadicPool F b)) (a : α) (ha : F a = hatKernel) :
    ∃ s B, SharpPooledRule (dyadicPool F b) (poolGrid b) s B := by
  refine hk.sharp (fun n j => ⟨(a,⟨j, by omega⟩), ?_⟩)
    (fun n => by unfold poolGrid; positivity) (poolGrid_fine b)
  simp only [dyadicPool, ha, cand]

def splineOrRegular (a : Bool) := if a then hatKernel else regular

/-- One CV competition between linear spline and regular histogram
projections at all levels, followed by an exact fit on the common grid. -/
theorem spline_regular_sharp (b : ℕ) :
    ∃ s B, SharpPooledRule (dyadicPool splineOrRegular b) (poolGrid b) s B := by
  apply dyadic_sharp _ true rfl
  refine dyadic_ok b (D := 4) (by norm_num) ?_ ?_
  · intro a J hJ
    have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
    cases a
    · exact relaxColumn (regular_good hJ) (by nlinarith)
    · exact relaxColumn (hatKernel_good' hJ) (by nlinarith)
  · intro a J _ t
    cases a
    · exact regular_col J t
    · exact hatSum_memLp J _

end OracleCount.SharpRisk
