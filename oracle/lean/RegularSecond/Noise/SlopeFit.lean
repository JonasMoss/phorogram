module

public import RegularSecond.Select.Diff
public import RegularSecond.Noise.QuadLimit

/-! # The linear part near the scale 1/m

$m(f-f_m)(x)$ is $f'(x)(\{mx\}-\frac12)$ up to an error of squared norm O(1/m). -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {v f : ℝ → ℝ} {A C : ℝ} {m j : ℕ}

theorem avg_ucell (hm : 0 < m) {x : ℝ} (hx : x ∈ ucell m j) :
    avg f (1 / m) 0 x = m * ∫ y in ucell m j, f y := by
  rw [avg, (bin_eq_iff (by positivity : (0:ℝ) < 1 / m)).mpr hx, div_div_eq_mul_div, div_one, mul_comm]
  rfl

theorem integral_ucells {g : ℝ → ℝ} (hm : 0 < m) (hg : IntervalIntegrable g volume 0 1) :
    ∫ x in (0:ℝ)..1, g x = ∑ j ∈ Finset.range m, ∫ x in ucell m j, g x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun i : ℕ => (i:ℝ) / m) (n := m) fun i hi => hg.mono_set (by
      have h1 : ((i:ℝ) + 1) / m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hi)
      have h2 : (i:ℝ) / m ≤ ((i:ℝ) + 1) / m := by gcongr; linarith
      push_cast
      rw [uIcc_of_le zero_le_one, uIcc_of_le h2]
      exact Icc_subset_Icc (by positivity) h1)
  simp only [Nat.cast_zero, zero_div, div_self hm'.ne'] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ucell_eq, intervalIntegral.integral_of_le (by push_cast; gcongr; linarith)]
  push_cast; rfl

/-- The error of the linear approximation on one bin. -/
theorem fit_bin (h : SlopeL2 v A) (hp : Prim f v) (hm : 0 < m) (hj : j < m) {x : ℝ}
    (hx : x ∈ ucell m j) :
    (f x - avg f (1 / m) 0 x - m * rise v m j * (x - (j + 1/2) / m)) ^ 2 ≤
      1 / m * ∫ y in ucell m j, (v y - m * rise v m j) ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set S := ucell m j
  set u := m * rise v m j
  have hfin := volume_ucell_ne m j
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hfin.lt_top⟩
  have hsub := ucell_subset hm hj
  have hvS : volume.real S = 1 / m := volume_ucell hm j
  have hg : MemLp (fun y => v y - u) 2 (volume.restrict S) := (h.memLp_ucell m j).sub (memLp_const u)
  have hgi := hg.integrable one_le_two
  have hfS : IntegrableOn f S :=
    (hp.integrableOn h).mono_set (hsub.trans Ioc_subset_Icc_self)
  set c := ∫ y in S, |v y - u|
  have hinc {y : ℝ} (hy : y ∈ S) : |f x - f y - u * (x - y)| ≤ c := by
    have e : f x - f y - u * (x - y) = ∫ s in y..x, (v s - u) := by
      rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _) (by simp),
        intervalIntegral.integral_const, smul_eq_mul, hp x (Ioc_subset_Icc_self (hsub hx)),
        hp y (Ioc_subset_Icc_self (hsub hy)), add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (h.intervalIntegrable _ _)
          (h.intervalIntegrable _ _)]
      ring
    rw [e]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun s => v s - u)
      (μ := volume)).trans ?_
    have hsub2 : uIoc y x ⊆ S := fun z hz => by
      simp only [S, ucell_eq] at hx hy ⊢
      rcases le_total y x with hyx | hyx
      · rw [uIoc_of_le hyx] at hz; exact ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩
      · rw [uIoc_of_ge hyx] at hz; exact ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    exact setIntegral_mono_set hgi.norm (.of_forall fun _ => norm_nonneg _) hsub2.eventuallySubset
  have hmean : ∫ y in S, y = (j + 1/2) / m / m := by
    simp only [S, ucell_eq]
    rw [← intervalIntegral.integral_of_le (by gcongr; linarith), integral_id]
    field_simp; ring
  have hyS : IntegrableOn (fun y : ℝ => y) S :=
    (continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set (hsub.trans Ioc_subset_Icc_self)
  have e2 : f x - avg f (1 / m) 0 x - u * (x - (j + 1/2) / m) =
      m * ∫ y in S, (f x - f y - u * (x - y)) := by
    have i1 : IntegrableOn (fun y => f x - f y) S := (integrable_const _).sub hfS
    have i2 : IntegrableOn (fun y => u * (x - y)) S := ((integrable_const _).sub hyS).const_mul u
    rw [avg_ucell hm hx, integral_sub i1 i2, integral_sub (integrable_const _) hfS,
      integral_const_mul, integral_sub (integrable_const _) hyS, hmean, setIntegral_const,
      setIntegral_const, hvS, smul_eq_mul, smul_eq_mul]
    field_simp; ring
  have e3 : |f x - avg f (1 / m) 0 x - u * (x - (j + 1/2) / m)| ≤ c := by
    rw [e2, abs_mul, abs_of_pos hm']
    have := norm_setIntegral_le_of_norm_le_const (C := c)
      (f := fun y => f x - f y - u * (x - y)) hfin.lt_top fun y hy => hinc hy
    rw [hvS] at this
    calc _ ≤ m * (c * (1 / m)) := by gcongr; exact this
      _ = c := by field_simp
  have e4 := sq_setIntegral_le hfin hg.norm
  simp only [norm_eq_abs, sq_abs] at e4
  rw [volume_ucell hm] at e4
  calc _ = |f x - avg f (1 / m) 0 x - u * (x - (j + 1/2) / m)| ^ 2 := (sq_abs _).symm
    _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e3 2
    _ ≤ _ := e4

/-- The error of the approximation of $m(f-f_m)$. -/
def fitErr (f v : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  m * (f x - avg f (1 / m) 0 x) - v x * (Int.fract (m * x) - 1/2)

theorem fitErr_bin (h : SlopeL2 v A) (hp : Prim f v) (hm : 0 < m) (hj : j < m) :
    ∀ᵐ x, x ∈ ucell m j → fitErr f v m x ^ 2 ≤
      2 * m * (∫ y in ucell m j, (v y - m * rise v m j) ^ 2) + (v x - m * rise v m j) ^ 2 / 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hne : ∀ᵐ x : ℝ, x ≠ ((j:ℝ) + 1) / m := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with x hx hxj
  have h1 := fit_bin h hp hm hj hxj
  obtain ⟨h2, h3⟩ := (mem_ucell m j x).mp hxj
  have h3 := h3.lt_of_ne hx
  rw [div_lt_iff₀ hm'] at h2
  rw [lt_div_iff₀ hm'] at h3
  have h4 : Int.fract ((m:ℝ) * x) = m * x - j := by
    have : ⌊(m:ℝ) * x⌋ = (j:ℤ) := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Int.fract, this]; push_cast; rfl
  set u := m * rise v m j
  set r := f x - avg f (1 / m) 0 x - u * (x - (j + 1/2) / m)
  have h5 : fitErr f v m x = m * r + (u - v x) * (m * x - j - 1/2) := by
    rw [fitErr, h4]; simp only [r]; field_simp; ring
  have h6 : (m * x - j - 1/2 : ℝ) ^ 2 ≤ 1/4 := by nlinarith
  calc _ ≤ 2 * (m * r) ^ 2 + 2 * ((u - v x) * (m * x - j - 1/2)) ^ 2 := by
        rw [h5]; nlinarith [sq_nonneg (m * r - (u - v x) * (m * x - j - 1/2))]
    _ = 2 * m * (m * r ^ 2) + 2 * (v x - u) ^ 2 * (m * x - j - 1/2) ^ 2 := by ring
    _ ≤ 2 * m * (m * (1 / m * ∫ y in ucell m j, (v y - u) ^ 2)) + 2 * (v x - u) ^ 2 * (1/4) := by
        gcongr
    _ = _ := by field_simp; ring

theorem measurable_avg (f : ℝ → ℝ) (h : ℝ) : Measurable (avg f h 0) :=
  (measurable_of_countable fun k : ℤ => mass f h 0 k / h).comp (measurable_bin h 0)

theorem measurable_fract_mul (m : ℕ) : Measurable fun x : ℝ => Int.fract ((m:ℝ) * x) :=
  measurable_fract.comp (measurable_id.const_mul _)

/-- **The slope determines the linear part.** -/
theorem fitErr_energy (h : SlopeL2 v A) (hp : Prim f v) (hf : Measurable f) (hm : 0 < m) :
    IntervalIntegrable (fun x => fitErr f v m x ^ 2) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, fitErr f v m x ^ 2 ≤ 5 / 2 * ∑ j ∈ Finset.range m, ∫ y in ucell m j, (v y - m * rise v m j) ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmeas : Measurable (fitErr f v m) :=
    ((hf.sub (measurable_avg f _)).const_mul _).sub
      (h.meas.mul ((measurable_fract_mul m).sub_const _))
  let D (j : ℕ) := ∫ y in ucell m j, (v y - m * rise v m j) ^ 2
  let G (j : ℕ) (x : ℝ) := 2 * m * D j + (v x - m * rise v m j) ^ 2 / 2
  have hfin (j : ℕ) : IsFiniteMeasure (volume.restrict (ucell m j)) :=
    ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
  have hi1 (j : ℕ) : IntegrableOn (fun y => (v y - m * rise v m j) ^ 2) (ucell m j) :=
    ((h.memLp_ucell m j).sub (memLp_const _)).integrable_sq
  have hi2 (j : ℕ) : IntegrableOn (G j) (ucell m j) :=
    (integrable_const _).add ((hi1 j).div_const 2)
  have hae (j : ℕ) (hj : j < m) :
      ∀ᵐ x ∂volume.restrict (ucell m j), fitErr f v m x ^ 2 ≤ G j x :=
    (ae_restrict_iff' (measurableSet_ucell m j)).mpr (fitErr_bin h hp hm hj)
  have hi3 (j : ℕ) (hj : j < m) : IntegrableOn (fun x => fitErr f v m x ^ 2) (ucell m j) :=
    (hi2 j).mono' (hmeas.pow_const 2).aestronglyMeasurable ((hae j hj).mono fun x hx => by
      rwa [norm_of_nonneg (sq_nonneg _)])
  have hcov : Ioc (0:ℝ) 1 ⊆ ⋃ j ∈ Finset.range m, ucell m j := fun x hx => by
    have h0 : 0 < (m:ℝ) * x := mul_pos hm' hx.1
    have h1 : ⌈(m:ℝ) * x⌉₊ ≤ m := Nat.ceil_le.mpr (by nlinarith [hx.2])
    have h2 : 0 < ⌈(m:ℝ) * x⌉₊ := Nat.ceil_pos.mpr h0
    refine mem_iUnion₂.mpr ⟨⌈(m:ℝ) * x⌉₊ - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have h3 := Nat.ceil_lt_add_one h0.le
    have h4 := Nat.le_ceil ((m:ℝ) * x)
    rw [mem_ucell, Nat.cast_sub h2, div_lt_iff₀ hm', le_div_iff₀ hm']
    push_cast
    constructor <;> linarith
  have hint : IntervalIntegrable (fun x => fitErr f v m x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.mono_set ?_ hcov
    exact integrableOn_finset_iUnion.mpr fun j hj => hi3 j (Finset.mem_range.mp hj)
  refine ⟨hint, ?_⟩
  rw [integral_ucells hm hint]
  have hb (j : ℕ) (hj : j ∈ Finset.range m) :
      ∫ x in ucell m j, fitErr f v m x ^ 2 ≤ 5 / 2 * D j := by
    have hj' := Finset.mem_range.mp hj
    refine (integral_mono_ae (hi3 j hj') (hi2 j) (hae j hj')).trans (le_of_eq ?_)
    simp only [G]
    rw [integral_add (integrable_const _) ((hi1 j).div_const 2), setIntegral_const,
      volume_ucell hm, integral_div, smul_eq_mul]
    simp only [D]; field_simp; ring
  exact (Finset.sum_le_sum hb).trans_eq (Finset.mul_sum _ _ _).symm

/-- **The slope determines the linear part.** -/
theorem fitErr_sq (h : Slope v A C) (hp : Prim f v) (hf : Measurable f) (hm : 0 < m) :
    IntervalIntegrable (fun x => fitErr f v m x ^ 2) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, fitErr f v m x ^ 2 ≤ 3 * C / m := by
  have hC := h.pos
  obtain ⟨hi,he⟩ := fitErr_energy h.toSlopeL2 hp hf hm
  refine ⟨hi,he.trans ?_⟩
  have := h.variation hm
  calc _ ≤ 5 / 2 * (C / m) := by gcongr
    _ ≤ _ := by rw [mul_div_assoc]; gcongr; norm_num

end OracleCount.RegularSecond.Noise
