module

public import Count.Majorant

/-! Choose the number of blocks so that its fourth power is comparable
to the total length. Exponential tails absorb the conditioning cost. -/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

private theorem pack_error {q : ℝ} (hq : 0 < q) (C W : ℝ) :
    Tendsto (fun m : ℝ => C * (16*W)^3 * m^12 *
      (2*exp (-m) + m^3*exp (-(q/4)*m))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m : ℝ => m^12 * exp (-m)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (12:ℕ) 1 zero_lt_one
  have h₂ : Tendsto (fun m : ℝ => m^15 * exp (-(q/4)*m)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15:ℕ) (q/4) (by positivity)
  have h := ((h₁.const_mul 2).add h₂).const_mul (C * (16*W)^3)
  simp only [mul_zero, add_zero] at h
  exact h.congr fun m => by ring

private theorem pack_boundary {T m W : ℝ} (ht : 1 ≤ T) (hm : 1 ≤ m) (hw : 0 < W)
    (hl : 8192 ≤ W*m) (hu : T ≤ 16*W*m^4) :
    2*(√(2*T*m) + 2*(1/T)*m/3) ≤ W*m^3/4 := by
  have hm0 := zero_lt_one.trans_le hm
  have ht0 := zero_lt_one.trans_le ht
  have hs : √(2*T*m) ≤ W*m^3/16 := by
    rw [← sqrt_sq (by positivity : 0 ≤ W*m^3/16)]
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_right hu hm0.le,
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ W*m^5)]
  have he : 1/T ≤ 1 := (div_le_one ht0).mpr ht
  have hu' : 8192*m ≤ W*m^3 := by
    linarith only [mul_le_mul_of_nonneg_right hl hm0.le,
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ W*m^2)]
  linarith only [hs, mul_le_mul_of_nonneg_right he hm0.le, hu', hm0]

theorem pack_scale {W q C δ : ℝ} (hW : 0 < W) (hq : 0 < q) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let T := (n:ℝ)^(1/3:ℝ)
      ∃ m : ℕ, 0 < m ∧ W*(m:ℝ)^4 ≤ T ∧ T ≤ 16*W*(m:ℝ)^4 ∧
        2*(√(2*T*(m:ℝ)) + 2*(1/T)*m/3) ≤ W*(m:ℝ)^3/4 ∧
        C*√(n:ℝ)*(2*exp (-(m:ℝ)) + (m:ℝ)^3*exp (-(q/4)*(m:ℝ))) ≤ δ := by
  let T (n : ℕ) := (n:ℝ)^(1/3:ℝ)
  let r (n : ℕ) := (T n / W)^(1/4:ℝ)
  let m (n : ℕ) := ⌊r n⌋₊
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp (ht.atTop_div_const hW)
  have hm : Tendsto (fun n => (m n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [hr.eventually_ge_atTop (x+1)] with n hn
    exact le_of_lt (by linarith [show r n < (m n:ℝ) + 1 from Nat.lt_floor_add_one _])
  have he := ((pack_error hq C W).comp hm).eventually (Iio_mem_nhds hδ)
  filter_upwards [ht.eventually_ge_atTop 1, hm.eventually_ge_atTop 1,
    hm.eventually_ge_atTop (8192/W), he] with n ht1 hm1 hm2 he'
  have ht0 := zero_lt_one.trans_le ht1
  have hn : (n:ℝ) = T n ^ 3 := (cube_scale n).2.1
  have hpow : W * r n ^ 4 = T n := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    field_simp
  have hfloor : (m n:ℝ) ≤ r n := Nat.floor_le (by unfold r; positivity)
  have hr' : r n ≤ 2*(m n:ℝ) := by
    linarith [show r n < (m n:ℝ) + 1 from Nat.lt_floor_add_one _]
  have hlo : W*(m n:ℝ)^4 ≤ T n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfloor 4) hW.le).trans_eq hpow
  have hhi : T n ≤ 16*W*(m n:ℝ)^4 := by
    refine hpow.symm.trans_le ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr' 4) hW.le).trans_eq ?_
    ring
  have hm0 : 0 < m n := by exact_mod_cast (zero_lt_one.trans_le hm1)
  refine ⟨m n, hm0, hlo, hhi, pack_boundary ht1 hm1 hW ((div_le_iff₀' hW).mp hm2) hhi, ?_⟩
  have hs : √(n:ℝ) ≤ (16*W)^3 * (m n:ℝ)^12 := by
    have hn1 : 1 ≤ (n:ℝ) := hn.symm ▸ one_le_pow₀ ht1
    have hsn : √(n:ℝ) ≤ n := by
      simpa only [sqrt_sq (by positivity : (0:ℝ) ≤ n)] using
        sqrt_le_sqrt (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    refine hsn.trans (hn.trans_le ?_)
    refine (pow_le_pow_left₀ ht0.le hhi 3).trans_eq ?_
    ring
  have hh : C * √(n:ℝ) ≤ C * (16*W)^3 * (m n:ℝ)^12 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hC.le
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (le_of_lt he')

end OracleCount
