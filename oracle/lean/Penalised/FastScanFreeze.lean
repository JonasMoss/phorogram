module
public import Penalised.FastScanClock
import Mathlib.Tactic

/-! Deterministic error bounds when replacing the weighted bridge
on a tile by a linear correction to the same Wiener path. The sign
of the orientation may be absorbed into the choice of weight. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanFreeze
open MeasureTheory Set Real ScanClock OracleCount.Penalised.Local

def bridge (G : Weight) (τ : ℝ) (W : Path) (t : ℝ) :=
  Z G W t - time G t * Z G W τ

def scaled (G : Weight) (c : ℝ) : Weight where
  g := fun t => c * G.g t
  d := fun t => c * G.d t
  deriv := fun t => (G.deriv t).const_mul c
  cont := continuous_const.mul G.cont

theorem scale_Z (G : Weight) (c : ℝ) (W : Path) (t : ℝ) :
    Z (scaled G c) W t = c * Z G W t := by
  simp only [Z,scaled,ContinuousMap.coe_mk,mul_assoc,intervalIntegral.integral_const_mul]
  ring

structure Bounds (G : Weight) (W : Path) (τ σ k ε R : ℝ) : Prop where
  positive : 0 < τ
  start : W 0 = 0
  sign : |σ| = 1
  close : ∀ t ∈ Icc 0 τ, |σ*k*G.g t - 1| ≤ ε
  slow : ∀ t ∈ Icc 0 τ, |k*G.d t| ≤ ε
  bounded : ∀ t ∈ Icc 0 τ, |W t| ≤ R

variable {G : Weight} {W : Path} {τ σ k ε R s t M η : ℝ}

theorem Bounds.nonneg (h : Bounds G W τ σ k ε R) : 0 ≤ ε ∧ 0 ≤ R :=
  ⟨(abs_nonneg _).trans (h.close τ ⟨h.positive.le,le_rfl⟩),
   (abs_nonneg _).trans (h.bounded τ ⟨h.positive.le,le_rfl⟩)⟩

theorem weighted_increment (h : Bounds G W τ σ k ε R) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ τ) {D : ℝ} (hw : ∀ u ∈ Icc s t, |W u - W s| ≤ D) :
    |σ*k*(Z G W t - Z G W s) - (W t - W s)| ≤ ε*|W t - W s| + ε*(t-s)*D := by
  have hi := Icc_subset_Icc hs ht
  have hd (u : ℝ) (hu : u ∈ Icc s t) : |(scaled G (σ*k)).d u| ≤ ε := by
    change |σ*k*G.d u| ≤ ε
    rw [mul_assoc,abs_mul,h.sign,one_mul]
    exact h.slow _ (hi hu)
  have he := increment_bound (scaled G (σ*k)) W hst (h.close _ (hi ⟨hst,le_rfl⟩)) hd hw
  rw [scale_Z,scale_Z,one_mul,← mul_sub] at he
  exact he

theorem weighted_level (h : Bounds G W τ σ k ε R) (ht : t ∈ Icc 0 τ) :
    |σ*k*Z G W t - W t| ≤ ε*(1+τ)*R := by
  have hw (u : ℝ) (hu : u ∈ Icc 0 t) : |W u - W 0| ≤ R := by
    rw [h.start,sub_zero]
    exact h.bounded _ ⟨hu.1,hu.2.trans ht.2⟩
  have he := weighted_increment h le_rfl ht.1 ht.2 hw
  rw [Z_zero,h.start,sub_zero,sub_zero,sub_zero] at he
  obtain ⟨hε,hR⟩ := h.nonneg
  refine he.trans ?_
  calc
    _ ≤ ε*R + ε*τ*R := add_le_add (mul_le_mul_of_nonneg_left (h.bounded t ht) hε)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hε) hR)
    _ = _ := by ring

theorem time_increment (hst : s ≤ t) (hd : ∀ u ∈ Icc s t, G.g u ^ 2 ≤ M) :
    |time G t - time G s| ≤ M * (t-s) := by
  have hh : Continuous (fun u => G.g u ^ 2) := G.cont_g.pow 2
  rw [time,time,intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _)]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun u => G.g u ^ 2) (C := M) (by
      intro u hu
      rw [uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hd _ (Ioc_subset_Icc_self hu))
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at he


/-- Bounding the deviation from the uniform clock by a bound on
its derivative is convenient when G is the square root of a density. -/
theorem time_error (G : Weight) (ht : t ∈ Icc 0 τ)
    (hd : ∀ u ∈ Icc 0 τ, |G.g u ^ 2 - 1/τ| ≤ η) :
    |time G t - t/τ| ≤ η*t := by
  have hh : Continuous (fun u => G.g u ^ 2) := G.cont_g.pow 2
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun u => G.g u ^ 2 - 1/τ) (C := η) (by
      intro u hu
      rw [uIoc_of_le ht.1] at hu
      rw [Real.norm_eq_abs]
      exact hd _ ⟨hu.1.le,hu.2.trans ht.2⟩)
  rw [intervalIntegral.integral_sub (hh.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,← mul_div_assoc,mul_one,
    Real.norm_eq_abs,abs_of_nonneg ht.1] at he
  exact he

/-- A bound for the cumulative bridge error on the entire tile. -/
theorem cumulative (h : Bounds G W τ σ k ε R) (hτ : time G τ = 1)
    (ht : t ∈ Icc 0 τ) (hj : |time G t - t/τ| ≤ η) (ξ : ℝ) :
    |σ*k*bridge G τ W t + ξ*time G t - (W t + t*(ξ-W τ)/τ)| ≤
      2*ε*(1+τ)*R + η*(|ξ|+R) := by
  have hT : τ ∈ Icc 0 τ := ⟨h.positive.le,le_rfl⟩
  have he : σ*k*bridge G τ W t + ξ*time G t - (W t + t*(ξ-W τ)/τ) =
      (σ*k*Z G W t - W t) - time G t * (σ*k*Z G W τ - W τ)
        + (time G t - t/τ)*(ξ-W τ) := by unfold bridge;ring
  have hc : |time G t| ≤ 1 := by
    rw [abs_of_nonneg (time_nonneg G ht.1)]
    exact (time_mono G ht.2).trans_eq hτ
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans ?_) ?_)
  · have hx := mul_le_mul hc (weighted_level h hT) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hx
    exact (add_le_add (weighted_level h ht) hx).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul hj ((abs_sub ..).trans (add_le_add le_rfl (h.bounded _ hT)))
    (abs_nonneg _) ((abs_nonneg _).trans hj)

/-- Bound on the cost per unit length from the smooth corrections. -/
def cost (τ ε R M ξ : ℝ) :=
  2*ε*R + M*(|ξ| + (1+ε*(1+τ))*R)

theorem terminal_bound (h : Bounds G W τ σ k ε R) (ξ : ℝ) :
    |ξ-σ*k*Z G W τ| ≤ |ξ| + (1+ε*(1+τ))*R := by
  have hT : τ ∈ Icc 0 τ := ⟨h.positive.le,le_rfl⟩
  refine (abs_sub ..).trans (add_le_add le_rfl ?_)
  calc
    _ = |(σ*k*Z G W τ - W τ) + W τ| := by rw [sub_add_cancel]
    _ ≤ ε*(1+τ)*R + R := (abs_add_le ..).trans
      (add_le_add (weighted_level h hT) (h.bounded _ hT))
    _ = _ := by ring

theorem increment (h : Bounds G W τ σ k ε R)
    (hd : ∀ u ∈ Icc 0 τ, G.g u ^ 2 ≤ M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) (ξ : ℝ) :
    |σ*k*(bridge G τ W t - bridge G τ W s) +
      ξ*(time G t-time G s) - (W t-W s)| ≤
        ε*|W t-W s| + (t-s)*cost τ ε R M ξ := by
  have he : σ*k*(bridge G τ W t - bridge G τ W s) +
      ξ*(time G t-time G s) - (W t-W s) =
      (σ*k*(Z G W t - Z G W s) - (W t-W s)) +
      (time G t-time G s)*(ξ-σ*k*Z G W τ) := by unfold bridge;ring
  have hw (u : ℝ) (hu : u ∈ Icc s t) : |W u-W s| ≤ 2*R :=
    (abs_sub ..).trans ((add_le_add (h.bounded _ (Icc_subset_Icc hs ht hu))
      (h.bounded s ⟨hs,hst.trans ht⟩)).trans_eq (by ring))
  have hj := time_increment (G := G) hst (M := M)
    (fun u hu => hd u (Icc_subset_Icc hs ht hu))
  have hx := mul_le_mul hj (terminal_bound h ξ) (abs_nonneg _) ((abs_nonneg _).trans hj)
  rw [← abs_mul] at hx
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add (weighted_increment h hs hst ht hw) hx).trans_eq
    (by unfold cost;ring))


/-- The smooth correction becomes proportional to the square root of
the maximal short length after standardising the increment. -/
theorem standardised (h : Bounds G W τ σ k ε R)
    (hd : ∀ u ∈ Icc 0 τ, G.g u ^ 2 ≤ M)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ τ) {D K : ℝ}
    (hD : t-s ≤ D) (hw : |(W t-W s)/√(t-s)| ≤ K) (ξ : ℝ) :
    |(σ*k*(bridge G τ W t - bridge G τ W s) +
      ξ*(time G t-time G s))/√(t-s) - (W t-W s)/√(t-s)| ≤
        ε*K + √D*cost τ ε R M ξ := by
  have hx := sub_pos.mpr hst
  have hy := sqrt_pos.mpr hx
  have hM := (sq_nonneg _).trans (hd τ ⟨h.positive.le,le_rfl⟩)
  obtain ⟨hε,hR⟩ := h.nonneg
  have hτ := h.positive
  have hc : 0 ≤ cost τ ε R M ξ := by unfold cost;positivity
  rw [← sub_div,abs_div,abs_of_pos hy]
  refine (div_le_div_of_nonneg_right (increment h hd hs hst.le ht ξ) hy.le).trans ?_
  rw [add_div,mul_div_assoc,mul_div_right_comm (t-s),
    show (t-s)/√(t-s) = √(t-s) by rw [div_eq_iff hy.ne',← sq,sq_sqrt hx.le]]
  rw [abs_div,abs_of_pos hy] at hw
  exact add_le_add (mul_le_mul_of_nonneg_left hw hε)
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hD) hc)

end OracleCount.Penalised.Extreme.Fast.ScanFreeze
