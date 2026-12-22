module

public import Count.Atoms

/-! Poisson mass on intervals of the standardized count. A likelihood
ratio compares each atom with the atom at its own mean. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

private theorem atom_tilt {r : ℝ≥0} {k : ℕ} (hr : 0 < (r:ℝ)) (hk : 0 < k) :
    exp (-(((k:ℝ)-r)^2 / r)) * (poissonMeasure (k:ℝ≥0)).real {k} ≤
      (poissonMeasure r).real {k} := by
  have hl := one_sub_inv_le_log_of_pos (by positivity : 0 < (r:ℝ)/k)
  rw [inv_div] at hl
  have hb : -(((k:ℝ)-r)^2 / r) ≤ (k:ℝ) - r + k*log ((r:ℝ)/k) := by
    calc
      _ = (k:ℝ) - r + k*(1 - (k:ℝ)/r) := by field_simp; ring
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) measureReal_nonneg).trans_eq ?_
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast, poissonMeasure_real_singleton,
    ← mul_div_assoc, ← mul_assoc, ← exp_add, show (k:ℝ) - r + k*log ((r:ℝ)/k) + -(k:ℝ) =
      -(r:ℝ) + k*log ((r:ℝ)/k) by ring, exp_add, exp_natCast_mul, exp_log (by positivity),
    div_pow]
  field_simp

private theorem atom_near {B C : ℝ} (hC : 0 < C)
    (hc : ∀ k : ℕ, 0 < k → 1 ≤ C * √k * (poissonMeasure (k:ℝ≥0)).real {k})
    {r : ℝ≥0} (hr : 0 < (r:ℝ)) (hB : B < √(r:ℝ))
    {k : ℕ} (hd : |(k:ℝ) - r| ≤ B * √(r:ℝ)) :
    exp (-(B^2)) / (2*C) / √(r:ℝ) ≤ (poissonMeasure r).real {k} := by
  have hs : B * √(r:ℝ) < r := by
    simpa only [mul_self_sqrt hr.le] using mul_lt_mul_of_pos_right hB (sqrt_pos.mpr hr)
  have hk : 0 < k := by
    exact_mod_cast (show (0:ℝ) < k by linarith [(abs_le.mp hd).1])
  have hu : √k ≤ 2 * √(r:ℝ) := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (by linarith [(abs_le.mp hd).2])
  have hsq : ((k:ℝ)-r)^2 / r ≤ B^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rwa [sq_abs, mul_pow, sq_sqrt hr.le, ← div_le_iff₀ hr] at h
  refine le_trans ?_ (atom_tilt hr hk)
  have hm : 1 / (2*C*√(r:ℝ)) ≤ (poissonMeasure (k:ℝ≥0)).real {k} := by
    rw [div_le_iff₀' (by positivity)]
    refine (hc k hk).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    linarith [mul_le_mul_of_nonneg_left hu hC.le]
  simpa only [mul_one_div, div_div] using mul_le_mul (exp_le_exp.mpr (neg_le_neg hsq)) hm (by positivity) (by positivity)

private theorem band_card {r y δ : ℝ} (hr : 0 < r)
    (hl : 0 ≤ r + (y-δ)*√r) (hd : 1 ≤ δ*√r) :
    ∃ s : Finset ℕ, δ*√r ≤ s.card ∧ ∀ k ∈ s, |((k:ℝ)-r)/√r - y| ≤ δ := by
  let N := ⌈r + (y-δ)*√r⌉₊
  let m := ⌈δ*√r⌉₊
  refine ⟨(Finset.range m).image (fun i => N+i), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun i j h => Nat.add_left_cancel h), Finset.card_range]
    exact Nat.le_ceil _
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  have hi' : (i:ℝ) < δ*√r := Nat.lt_ceil.mp (Finset.mem_range.mp hi)
  have hlo : r + (y-δ)*√r ≤ (N:ℝ) := Nat.le_ceil _
  have hhi : (N:ℝ) < r + (y-δ)*√r + 1 := Nat.ceil_lt_add_one hl
  rw [Nat.cast_add, abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ (sqrt_pos.mpr hr), div_le_iff₀ (sqrt_pos.mpr hr)]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

/-- The lower bound is linear in the radius. The rate threshold can depend
on that radius, but the proportionality constant depends only on M. -/
theorem tube_mass {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ R : ℝ, ∀ (r : ℝ≥0) (y : ℝ),
      R ≤ (r:ℝ) → |y| ≤ M →
      c*δ ≤ (poissonMeasure r).real {k : ℕ | |((k:ℝ)-(r:ℝ))/√(r:ℝ) - y| ≤ δ} := by
  obtain ⟨C,hC,hcent⟩ := poisson_atom_bounds
  have hC' := zero_lt_one.trans_le hC
  let c := exp (-((M+1)^2)) / (2*C)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro δ hd hd'
  refine ⟨(M+1+1/δ)^2, ?_⟩
  intro r y hr hy
  have hs : M+1+1/δ ≤ √(r:ℝ) := by
    simpa only [sqrt_sq (by positivity : 0 ≤ M+1+1/δ)] using sqrt_le_sqrt hr
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have hB : M+1 < √(r:ℝ) := by linarith [show 0 < 1/δ by positivity]
  have hw : 1 ≤ δ * √(r:ℝ) := (div_le_iff₀' hd).mp (by linarith)
  have hl : 0 ≤ (r:ℝ) + (y-δ)*√(r:ℝ) := by
    have hlo : 0 ≤ √(r:ℝ) + (y-δ) := by linarith [(abs_le.mp hy).1]
    simpa only [add_mul, mul_self_sqrt hr'.le] using mul_nonneg hlo (sqrt_nonneg (r:ℝ))
  obtain ⟨s,hsize,hmem⟩ := band_card hr' hl hw
  calc
    c*δ = δ * √(r:ℝ) * (c/√(r:ℝ)) := by field_simp
    _ ≤ (s.card:ℝ) * (c/√(r:ℝ)) := mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = ∑ _ ∈ s, (c/√(r:ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ s, (poissonMeasure r).real {k} := by
      refine Finset.sum_le_sum fun k hk => ?_
      apply atom_near hC' (fun j hj => (hcent j hj).1) hr' hB
      have hh := (abs_sub_abs_le_abs_sub _ _).trans (hmem k hk)
      have h : |((k:ℝ)-r)/√(r:ℝ)| ≤ M+1 := by linarith
      rwa [abs_div, abs_of_pos (sqrt_pos.mpr hr'), div_le_iff₀ (sqrt_pos.mpr hr')] at h
    _ ≤ _ := by
      rw [sum_measureReal_singleton]
      exact measureReal_mono (fun k hk => hmem k hk)

end OracleCount
