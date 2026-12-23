module

public import Intrinsic.Rates

open Filter Finset MeasureTheory Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic

variable {n : ℕ}

theorem root_cube (n : ℕ) : ((n:ℝ)^(1/3:ℝ))^3 = n := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Growth condition in the upstream grid_sharp_risk theorem. -/
theorem fine_growth :
    Tendsto (fun n : ℕ => (cells n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop atTop := by
  have h : Tendsto (fun n => K n / cells n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨small_mesh, Eventually.of_forall fun n =>
      div_pos (Kpos n) (by exact_mod_cast cells_pos n)⟩
  refine tendsto_atTop_mono' _ ?_ h.inv_tendsto_nhdsGT_zero
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.inv_apply, inv_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (Kpos n).le (by decide : 3 ≠ 0)).mp
  rw [root_cube]
  exact cube n

theorem oracle_scale {Y : ℕ → ℝ} (hy : ∀ n, 0 ≤ Y n)
    (hl : Tendsto (fun n => n / K n * Y n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * Y n) atTop (𝓝 0) := by
  have hu := hl.const_mul 2
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => mul_nonneg (by positivity) (hy n)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp := Kpos n
  have h : K n ≤ 2 * (n:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,root_cube]
    norm_num
    exact cube_upper hn
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hy n)
  rw [← mul_div_assoc, le_div_iff₀ hp]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hn' : (0:ℝ) < n := by positivity
  rw [mul_left_comm, ← Real.rpow_add hn', show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one]

def dim (i : Scale n) : ℝ := 2 ^ depth i
def angle (i : Scale n) : ℝ := 1 / 2 ^ split i

variable {f g : ℝ → ℝ} (h : Density f g)
    (s : ∀ n, Sample n → Scale n) (hs : ∀ n, Wins (s n))

include hs in
theorem geometry_limits :
    Tendsto (fun n => (h.law n).expect (fun x => dim (s n x)) / K n) atTop (𝓝 0) ∧
    Tendsto (fun n => (h.law n).expect (fun x => angle (s n x)^2)) atTop (𝓝 0) := by
  let D := fun n => (h.law n).expect (fun x => dim (s n x)) / K n
  let A := fun n => (h.law n).expect (fun x => angle (s n x)^2)
  have hD (n) : 0 ≤ D n := by
    apply div_nonneg _ (Kpos n).le
    rw [← (h.law n).expect_const (n := n) 0]
    apply CellLaw.expect_mono
    intro x; unfold dim; positivity
  have hA (n) : 0 ≤ A n := by
    unfold A
    rw [← (h.law n).expect_const (n := n) 0]
    exact CellLaw.expect_mono _ fun _ => sq_nonneg _
  have hu := (resolution_limit h s hs).const_mul 4
  rw [mul_zero] at hu
  have H : ∀ᶠ n in atTop, D n ^ 2 + A n ≤ 4 * scaled (h.law n) f (s n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have B := (h.law n).selected_geometry hn (Kpos n)
      (fun x => (layout (s n x)).k) (fun x => Real.sqrt ((layout (s n x)).risk (h.law n) f))
      (fun x => dim (s n x)) (fun x => angle (s n x))
      (fun x => (mandatory _).2.2.1) (fun x => (mandatory _).2.2.2)
    simp only [Real.sq_sqrt (Layout.risk_nonneg _ _ _)] at B
    unfold scaled
    rw [← mul_assoc, ← mul_div_assoc]
    exact B
  have hd : Tendsto (fun n => D n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sq_nonneg _) (H.mono fun n hn =>
        (le_add_of_nonneg_right (hA n)).trans hn)
  constructor
  · simpa only [Real.sqrt_sq (hD _), Real.sqrt_zero] using hd.sqrt
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall hA) (H.mono fun n hn =>
        (le_add_of_nonneg_left (sq_nonneg _)).trans hn)

end OracleCount.Intrinsic.Dyadic
