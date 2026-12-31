import MenuOrder.Mean

/-! # Variation and energy of the cell means -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ}

theorem two_cells (N : ℕ) {g : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable g volume a b) (hg : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, 1 < x → g x = 0) :
    ∑ l ∈ Finset.range N, ∫ x in gp N l..gp N (l+2), g x ≤ 2 * ∫ x in (0:ℝ)..1, g x := by
  set P : ℝ → ℝ := fun y => ∫ x in (0:ℝ)..y, g x with hP
  have hm : Monotone P := fun a b hab => by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab hg
    rw [← intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)] at this
    exact sub_nonneg.1 this
  have h2 : ∀ y, P y ≤ P 1 := fun y => by
    rcases le_total y 1 with h | h
    · exact hm h
    · have h3 : ∫ x in (1:ℝ)..y, g x = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
        refine ae_of_all _ fun x hx => ?_
        rw [uIoc_of_le h] at hx
        exact h1 x hx.1
      have := intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 y)
      rw [h3, add_zero] at this
      exact this.ge
  have h0 : ∀ l, 0 ≤ P (gp N l) := fun l => by
    have := hm (gp_nonneg N l)
    simpa [hP] using this
  have e : ∀ l ∈ Finset.range N, ∫ x in gp N l..gp N (l+2), g x =
      (P (gp N (l+1)) + P (gp N (l+1+1))) - (P (gp N l) + P (gp N (l+1))) := fun l _ => by
    rw [← intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _)]
    change P (gp N (l+2)) - P (gp N l) = _
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun l => P (gp N l) + P (gp N (l+1)))]
  have := h0 0; have := h0 (0+1); have := h2 (gp N N); have := h2 (gp N (N+1))
  linarith

theorem lev_step (hD : Dens f f') (hN : 0 < N) (l : ℕ) {S : ℝ}
    (h : ∀ x ∈ Icc (gp N l) (gp N (l+1)), |f (x + 1/N) - f x| ≤ S) :
    |lev f n N (l+1) - lev f n N l| ≤ nu n N * S := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e1 (l : ℕ) : gp N (l+1) = gp N l + 1/N := by unfold gp; push_cast; ring
  have hc := hD.cont
  have e2 : prim f (gp N (l+1+1)) - prim f (gp N (l+1)) - (prim f (gp N (l+1)) - prim f (gp N l)) =
      ∫ x in gp N l..gp N (l+1), (f (x + 1/N) - f x) := by
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right (fun x => f x), prim_sub hc,
      prim_sub hc, ← e1, ← e1]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := gp N l) (b := gp N (l+1)) (C := S)
    (f := fun x => f (x + 1/N) - f x) fun x hx => by
      rw [uIoc_of_le (gp_mono N l.le_succ)] at hx
      rw [Real.norm_eq_abs]; exact h x ⟨hx.1.le, hx.2⟩
  rw [← e2, Real.norm_eq_abs, e1 l, add_sub_cancel_left, abs_of_pos (show (0:ℝ) < 1/N by positivity),
    ← e1] at h1
  have hν : 0 ≤ nu n N := Real.sqrt_nonneg _
  unfold lev
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hν, abs_of_pos hN']
  refine mul_le_mul_of_nonneg_left ?_ hν
  calc _ ≤ N * (S * (1/N)) := mul_le_mul_of_nonneg_left h1 hN'.le
    _ = S := by field_simp

theorem dens_abs_int (hD : Dens f f') (a b : ℝ) : IntervalIntegrable (fun x => |f' x|) volume a b :=
  (hD.int a b).abs

/-- **Variation of the cell means.** -/
theorem var_lev (hD : Dens f f') (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) :
    var (lev f n N) N ≤ 2 * top f' * nu n N := by
  have hν : 0 ≤ nu n N := Real.sqrt_nonneg _
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e1 (l : ℕ) : gp N (l+1) = gp N l + 1/N := by unfold gp; push_cast; ring
  have h2 : var (lev f n N) N ≤ ∑ l ∈ Finset.range N, nu n N * ∫ x in gp N l..gp N (l+2), |f' x| := by
    refine Finset.sum_le_sum fun l _ => lev_step hD hN l fun x hx => ?_
    have hp : (0:ℝ) < 1/N := by positivity
    rw [hD.ftc]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    refine intervalIntegral.integral_mono_interval hx.1 (by linarith) ?_
      (ae_of_all _ fun x => abs_nonneg _) (dens_abs_int hD _ _)
    rw [show l+2 = l+1+1 by ring, e1 (l+1)]; linarith [hx.2]
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  have h3 := two_cells N (dens_abs_int hD) (fun x => abs_nonneg _) fun x hx => by rw [h1 x hx, abs_zero]
  have h4 : ∫ x in (0:ℝ)..1, |f' x| ≤ top f' := by
    have h5 := intervalIntegral.integral_mono_on zero_le_one (dens_abs_int hD 0 1)
      ((intervalIntegrable_const (c := (1:ℝ))).add (hD.sq 0 1)) fun x _ => show |f' x| ≤ 1 + f' x ^ 2 by
        rw [← sq_abs]; nlinarith [sq_nonneg (|f' x| - 1), abs_nonneg (f' x)]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hD.sq 0 1)] at h5
    simp at h5
    unfold top; linarith
  calc _ ≤ nu n N * (2 * top f') := mul_le_mul_of_nonneg_left (by linarith) hν
    _ = _ := by ring

/-- **Energy of the cell means.** -/
theorem energy_lev (hD : Dens f f') (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) :
    energy (lev f n N) N ≤ 2 * top f' * (nu n N ^ 2 / N) := by
  have hν : 0 ≤ nu n N := Real.sqrt_nonneg _
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e1 (l : ℕ) : gp N (l+1) = gp N l + 1/N := by unfold gp; push_cast; ring
  have h2 : energy (lev f n N) N ≤ ∑ l ∈ Finset.range N, nu n N ^ 2 / N *
      ∫ x in gp N l..gp N (l+2), f' x ^ 2 := by
    refine Finset.sum_le_sum fun l _ => ?_
    have h0 : 0 ≤ ∫ x in gp N l..gp N (l+2), f' x ^ 2 :=
      intervalIntegral.integral_nonneg (gp_mono N (by omega)) fun _ _ => sq_nonneg _
    have h3 := lev_step (n := n) hD hN l (S := √(1/N * ∫ x in gp N l..gp N (l+2), f' x ^ 2)) fun x hx => by
      have hp : (0:ℝ) < 1/N := by positivity
      refine Real.abs_le_sqrt ?_
      have h4 := incr_sq hD (show x + 1/N ∈ Icc x (x + 1/N) from ⟨by linarith, le_rfl⟩) ⟨le_rfl, by linarith⟩
      rw [add_sub_cancel_left] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
      refine intervalIntegral.integral_mono_interval hx.1 (by linarith) ?_
        (ae_of_all _ fun x => sq_nonneg _) (hD.sq _ _)
      rw [show l+2 = l+1+1 by ring, e1 (l+1)]; linarith [hx.2]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h4
    exact h4.trans_eq (by ring)
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  have h3 := two_cells N hD.sq (fun x => sq_nonneg _) fun x hx => by rw [h1 x hx]; norm_num
  have h5 : ∫ x in (0:ℝ)..1, f' x ^ 2 ≤ top f' := by unfold top; linarith
  calc _ ≤ nu n N ^ 2 / N * (2 * top f') := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end OracleCount.MenuOrder
