module

public import RegularSecond.Noise.GridForm

/-! # Covariances of the grid forms as integrals -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f : ℝ → ℝ} {F v : ℝ} {K n m m' M : ℕ} {a : ℕ → ℝ}

theorem floor_ucell {k : ℕ} (hM : 0 < M) : ∀ᵐ x : ℝ, x ∈ ucell M k → ⌊(M:ℝ) * x⌋₊ = k := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hne : ∀ᵐ x : ℝ, x ≠ ((k:ℝ) + 1) / M := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with x hx hxk
  obtain ⟨h2, h3⟩ := (mem_ucell M k x).mp hxk
  have h3 := h3.lt_of_ne hx
  rw [div_lt_iff₀ hM'] at h2
  rw [lt_div_iff₀ hM'] at h3
  exact (Nat.floor_eq_iff (by nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)])).mpr
    ⟨by linarith, by linarith⟩

/-- Integrals of step functions against the density. -/
theorem integral_steps (hf : Flat f F) (hM : 0 < M) (H : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, H ⌊(M:ℝ) * x⌋₊ * f x = ∑ k ∈ Finset.range M, H k * pr f M k := by
  have hfi : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_const (c := F)).mono_fun hf.meas.aestronglyMeasurable
      (.of_forall fun x => (hf.bdd x).trans (le_abs_self F))
  have hm : Measurable fun x : ℝ => H ⌊(M:ℝ) * x⌋₊ :=
    (measurable_of_countable H).comp (Nat.measurable_floor.comp (measurable_id.const_mul _))
  have hb (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      |H ⌊(M:ℝ) * x⌋₊| ≤ ∑ k ∈ Finset.range (M + 1), |H k| := by
    refine Finset.single_le_sum (f := fun k => |H k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr ?_)
    have : (M:ℝ) * x ≤ M := by nlinarith [hx.2, (M.cast_nonneg : (0:ℝ) ≤ M)]
    have := Nat.floor_le_of_le this
    omega
  have hi : IntervalIntegrable (fun x => H ⌊(M:ℝ) * x⌋₊ * f x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hfi ⊢
    refine hfi.bdd_mul (c := ∑ k ∈ Finset.range (M + 1), |H k|) hm.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx => hb x hx)
  rw [integral_ucells hM hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_congr_ae (g := fun x => H k * f x) (measurableSet_ucell M k)
    ((floor_ucell hM).mono fun x hx h => by rw [hx h]), integral_const_mul]
  rfl

theorem floor_coarse (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) (x : ℝ) :
    ⌊(m:ℝ) * x⌋₊ = ⌊(M:ℝ) * x⌋₊ / (M / m) := by
  obtain ⟨r, rfl⟩ := hd
  have hr : 0 < r := Nat.pos_of_mul_pos_left hM
  have hr' : (r:ℝ) ≠ 0 := by positivity
  rw [Nat.mul_div_cancel_left r hm, ← Nat.floor_div_natCast]
  congr 1
  push_cast; field_simp

/-- `quadJ` as a double sum. -/
theorem quadJ_sum (hf : Flat f F) (hm : 0 < m) (hm' : 0 < m') (hM : 0 < M) (hd : m ∣ M)
    (hd' : m' ∣ M) : quadJ K a f m m' = m * ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range M,
      coef K a m (k / (M / m)) (k' / (M / m)) * coef K a m' (k / (M / m')) (k' / (M / m')) *
        pr f M k * pr f M k' := by
  unfold quadJ
  congr 1
  let c (k k' : ℕ) := coef K a m (k / (M / m)) (k' / (M / m)) *
    coef K a m' (k / (M / m')) (k' / (M / m'))
  have h1 (x : ℝ) : ∫ y in (0:ℝ)..1, ker K a m x y * ker K a m' x y * f x * f y =
      (∑ k' ∈ Finset.range M, c ⌊(M:ℝ) * x⌋₊ k' * pr f M k') * f x := by
    rw [← integral_steps hf hM (c ⌊(M:ℝ) * x⌋₊), ← intervalIntegral.integral_mul_const]
    congr 1; ext y
    simp only [ker, c]
    rw [floor_coarse hm hM hd x, floor_coarse hm hM hd y, floor_coarse hm' hM hd' x,
      floor_coarse hm' hM hd' y]
    ring
  simp only [h1]
  rw [integral_steps hf hM fun k => ∑ k' ∈ Finset.range M, c k k' * pr f M k']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k' _ => by simp only [c]; ring

theorem avg_floor (f : ℝ → ℝ) (hm : 0 < m) :
    ∀ᵐ x : ℝ, x ∈ Ioc (0:ℝ) 1 → avg f (1 / m) 0 x = m * pr f m ⌊(m:ℝ) * x⌋₊ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  filter_upwards [ae_all_iff.mpr fun k => floor_ucell (k := k) hm] with x hx h01
  have h0 : 0 < (m:ℝ) * x := mul_pos hm' h01.1
  have h2 : 0 < ⌈(m:ℝ) * x⌉₊ := Nat.ceil_pos.mpr h0
  have h3 := Nat.ceil_lt_add_one h0.le
  have h4 := Nat.le_ceil ((m:ℝ) * x)
  have h5 : x ∈ ucell m (⌈(m:ℝ) * x⌉₊ - 1) := by
    rw [mem_ucell, Nat.cast_sub h2, div_lt_iff₀ hm', le_div_iff₀ hm']
    push_cast
    constructor <;> linarith
  rw [hx _ h5, avg_ucell hm h5]; rfl

/-- The integrals that involve one grid only. -/
def oneGrid (f : ℝ → ℝ) (m : ℕ) : ℝ := ∫ x in (0:ℝ)..1, avg f (1 / m) 0 x * f x * f x

theorem avg_bdd (hf : Flat f F) (hm : 0 < m) : ∀ᵐ x : ℝ, x ∈ Ioc (0:ℝ) 1 →
    |avg f (1 / m) 0 x| ≤ F := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  filter_upwards [avg_floor f hm] with x hx h01
  have := norm_setIntegral_le_of_norm_le_const (C := F) (f := f)
    (volume_ucell_ne m ⌊(m:ℝ) * x⌋₊).lt_top fun x _ => hf.bdd x
  rw [volume_ucell hm] at this
  rw [hx h01, abs_mul, abs_of_pos hm']
  calc _ ≤ m * (F * (1 / m)) := by gcongr; exact this
    _ = F := by field_simp

theorem linSum (hf : Flat f F) (hm : 0 < m) (hm' : 0 < m') (hM : 0 < M) (hd : m ∣ M)
    (hd' : m' ∣ M) : ∑ k ∈ Finset.range M, (m * pr f m (k / (M / m))) * (m' * pr f m' (k / (M / m')))
      * pr f M k = linJ f m m' / (m * m') + oneGrid f m + oneGrid f m' -
        ∫ x in (0:ℝ)..1, f x * f x * f x := by
  have h1 : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : (0:ℝ) < m' := by exact_mod_cast hm'
  have hF := hf.F_nonneg
  have bnd {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ᵐ x : ℝ, x ∈ Ioc (0:ℝ) 1 → |g x| ≤ F * F * F) :
      IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Integrable.of_bound hg.aestronglyMeasurable (F * F * F)
      ((ae_restrict_iff' measurableSet_Ioc).mpr hb)
  have three (p q r : ℝ) (hp : |p| ≤ F) (hq : |q| ≤ F) (hr : |r| ≤ F) : |p * q * r| ≤ F * F * F := by
    rw [abs_mul, abs_mul]; gcongr
  have mA (m : ℕ) := measurable_avg f (1 / m)
  have i0 : IntervalIntegrable (fun x => f x * f x * f x) volume 0 1 :=
    bnd ((hf.meas.mul hf.meas).mul hf.meas)
      (.of_forall fun x _ => three _ _ _ (hf.bdd x) (hf.bdd x) (hf.bdd x))
  have i1 (m : ℕ) (hm : 0 < m) :
      IntervalIntegrable (fun x => avg f (1 / m) 0 x * f x * f x) volume 0 1 :=
    bnd (((mA m).mul hf.meas).mul hf.meas)
      ((avg_bdd hf hm).mono fun x hx h => three _ _ _ (hx h) (hf.bdd x) (hf.bdd x))
  have i2 : IntervalIntegrable (fun x => avg f (1 / m) 0 x * avg f (1 / m') 0 x * f x) volume 0 1 :=
    bnd (((mA m).mul (mA m')).mul hf.meas) (by
      filter_upwards [avg_bdd hf hm, avg_bdd hf hm'] with x a b h
      exact three _ _ _ (a h) (b h) (hf.bdd x))
  have e1 : ∑ k ∈ Finset.range M, (m * pr f m (k / (M / m))) * (m' * pr f m' (k / (M / m')))
      * pr f M k = ∫ x in (0:ℝ)..1, avg f (1 / m) 0 x * avg f (1 / m') 0 x * f x := by
    rw [← integral_steps hf hM fun k =>
      (m * pr f m (k / (M / m))) * (m' * pr f m' (k / (M / m')))]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [avg_floor f hm, avg_floor f hm'] with x a b h
    rw [uIoc_of_le zero_le_one] at h
    rw [a h, b h, floor_coarse hm hM hd x, floor_coarse hm' hM hd' x]
  have e2 : linJ f m m' / (m * m') = (∫ x in (0:ℝ)..1, avg f (1 / m) 0 x * avg f (1 / m') 0 x * f x)
      - oneGrid f m - oneGrid f m' + ∫ x in (0:ℝ)..1, f x * f x * f x := by
    unfold oneGrid
    rw [← intervalIntegral.integral_sub i2 (i1 m hm),
      ← intervalIntegral.integral_sub (i2.sub (i1 m hm)) (i1 m' hm'),
      ← intervalIntegral.integral_add ((i2.sub (i1 m hm)).sub (i1 m' hm')) i0, linJ,
      ← intervalIntegral.integral_div]
    congr 1; ext x
    field_simp; ring
  rw [e1, e2]; ring

/-- **The covariance of two grid forms.** The last three terms disappear when averages over grids
are removed. -/
theorem gCov_grid (hf : Flat f F) (h0 : ∀ x, 0 ≤ f x) (hn : 0 < n) (hm : 0 < m) (hm' : 0 < m')
    (hM : 0 < M) (hd : m ∣ M) (hd' : m' ∣ M) :
    gCov (gridA K a f n M m) (gridB v f n M m) (gridA K a f n M m') (gridB v f n M m') =
      2 * m' / n ^ 2 * quadJ K a f m m' + v ^ 2 / (n * m * m') * linJ f m m' +
      (v ^ 2 / n * oneGrid f m + v ^ 2 / n * oneGrid f m' -
        v ^ 2 / n * ∫ x in (0:ℝ)..1, f x * f x * f x) := by
  have h1 : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : (0:ℝ) < m' := by exact_mod_cast hm'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs (k : ℕ) : √(pr f M k) * √(pr f M k) = pr f M k := Real.mul_self_sqrt (pr_nonneg h0 _ _)
  have hq : √(n:ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have e1 : ∑ k : Fin M, ∑ k' : Fin M, gridA K a f n M m k k' * gridA K a f n M m' k k' =
      m' / n ^ 2 * quadJ K a f m m' := by
    simp only [gridA]
    rw [quadJ_sum hf hm hm' hM hd hd', Finset.mul_sum, Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k => ∑ k' : Fin M, (m / n * (√(pr f M k) * √(pr f M k')) *
        coef K a m (k / (M / m)) (k' / (M / m))) * (m' / n * (√(pr f M k) * √(pr f M k')) *
        coef K a m' (k / (M / m')) (k' / (M / m'))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k' => (m / n * (√(pr f M k) * √(pr f M k')) *
        coef K a m (k / (M / m)) (k' / (M / m))) * (m' / n * (√(pr f M k) * √(pr f M k')) *
        coef K a m' (k / (M / m')) (k' / (M / m'))))]
    refine Finset.sum_congr rfl fun k' _ => ?_
    linear_combination (m * m' / n ^ 2 * coef K a m (k / (M / m)) (k' / (M / m)) *
      coef K a m' (k / (M / m')) (k' / (M / m'))) * (√(pr f M k') * √(pr f M k') * hs k +
        pr f M k * hs k')
  have e2 : ∑ k : Fin M, gridB v f n M m k * gridB v f n M m' k =
      v ^ 2 / n * (linJ f m m' / (m * m') + oneGrid f m + oneGrid f m' -
        ∫ x in (0:ℝ)..1, f x * f x * f x) := by
    simp only [gridB]
    rw [← linSum hf hm hm' hM hd hd', Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k => (v / √n * √(pr f M k) * (m * pr f m (k / (M / m)))) *
        (v / √n * √(pr f M k) * (m' * pr f m' (k / (M / m')))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : v / √n * (v / √n) = v ^ 2 / n := by rw [div_mul_div_comm, hq, pow_two]
    linear_combination ((m * pr f m (k / (M / m))) * (m' * pr f m' (k / (M / m'))) *
      (√(pr f M k) * √(pr f M k))) * this +
      (v ^ 2 / n * ((m * pr f m (k / (M / m))) * (m' * pr f m' (k / (M / m'))))) * hs k
  rw [gCov, e1, e2]
  field_simp; ring

end OracleCount.RegularSecond.Noise
