module

public import RegularSecond.Select.Unit

/-! # The bias under (S)

$\|f-f_m\|^2=A/(12m^2)+O(m^{-5/2})$, by comparing f on each bin with the line of the mean slope. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' v : ℝ → ℝ} {A C : ℝ} {m n j l : ℕ}

/-- Variation of the slope inside bin j. -/
def wobble (v : ℝ → ℝ) (m j : ℕ) : ℝ := ∫ x in ucell m j, (v x - m * rise v m j) ^ 2

theorem wobble_nonneg (v : ℝ → ℝ) (m j : ℕ) : 0 ≤ wobble v m j := integral_nonneg fun _ => sq_nonneg _

theorem SlopeL2.wobble_eq (h : SlopeL2 v A) (hm : 0 < m) (j : ℕ) :
    wobble v m j = (∫ x in ucell m j, v x ^ 2) - m * rise v m j ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have : IsFiniteMeasure (volume.restrict (ucell m j)) :=
    ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
  have i1 := h.integrableOn (volume_ucell_ne m j)
  have i2 : IntegrableOn (fun x => v x ^ 2) (ucell m j) := (h.memLp_ucell m j).integrable_sq
  have i3 : IntegrableOn (fun x => v x ^ 2 - 2 * (m * rise v m j) * v x) (ucell m j) :=
    i2.sub (i1.const_mul _)
  calc _ = ∫ x in ucell m j, (v x ^ 2 - 2 * (m * rise v m j) * v x + (m * rise v m j) ^ 2) := by
        rw [wobble]; congr 1; ext; ring
    _ = _ := by
      rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
        integral_const_mul, setIntegral_const, volume_ucell hm, smul_eq_mul]
      change _ - 2 * (m * rise v m j) * rise v m j + _ = _
      field_simp; ring

theorem Slope.sum_wobble (h : Slope v A C) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, wobble v m j ≤ C / m := h.variation hm

theorem SlopeL2.sum_sq (h : SlopeL2 v A) (hm : 0 < m) :
    m * ∑ j ∈ Finset.range m, rise v m j ^ 2 = A - ∑ j ∈ Finset.range m, wobble v m j := by
  have h1 : ∑ j ∈ Finset.range m, ∫ x in ucell m j, v x ^ 2 = A := by
    rw [← integral_biUnion_finset _ (fun j _ => measurableSet_ucell m j)
      (fun i _ j _ hij => ucell_disjoint hm hij) fun j _ => h.sq.integrable_sq.integrableOn,
      ← h.energy]
    congr 2
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    ext x
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨j, hj, hx⟩ => ucell_subset hm (Finset.mem_range.mp hj) hx, fun hx => ?_⟩
    by_contra hc
    have hh : (0:ℝ) < 1 / m := by positivity
    refine cell_outside (j := bin (1 / m) 0 x) hm (fun i hi he => hc ⟨i, hi, ?_⟩)
      ((bin_eq_iff hh).mp rfl) hx
    rw [ucell, he]
    exact (bin_eq_iff hh).mp rfl
  rw [← h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.wobble_eq hm]; ring

theorem integral_centered (hm : 0 < m) (j : ℕ) :
    ∫ x in ucell m j, (x - ((j:ℝ) + 1 / 2) / m) = 0 ∧
    ∫ x in ucell m j, (x - ((j:ℝ) + 1 / 2) / m) ^ 2 = 1 / (12 * (m:ℝ) ^ 3) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hle : (j:ℝ) / m ≤ (j + 1) / m := by gcongr; linarith
  rw [ucell_eq, ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_right (fun x => x) , intervalIntegral.integral_comp_sub_right
    (fun x => x ^ 2), integral_id, integral_pow,
    show ((j:ℝ) + 1) / m - (j + 1 / 2) / m = 1 / (2 * m) by field_simp; ring,
    show (j:ℝ) / m - (j + 1 / 2) / m = -(1 / (2 * m)) by field_simp; ring]
  constructor
  · ring
  · rw [show (-(1 / (2 * (m:ℝ)))) ^ (2 + 1) = -(1 / (2 * (m:ℝ))) ^ (2 + 1) by ring, div_pow, mul_pow]
    field_simp; norm_num; ring

/-- **One bin**, with a free parameter s. -/
theorem bin_bias_free (h : SlopeL2 v A) (hp : Prim f v) (hm : 0 < m) (hj : j < m) {s : ℝ}
    (hs : 0 < s) : |(∫ x in ucell m j, (f x - m * pr f m j) ^ 2) - rise v m j ^ 2 / (12 * m)| ≤
      rise v m j ^ 2 / (m * s) + (s + 1) * wobble v m j / m ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set S := ucell m j
  have hSm : MeasurableSet S := measurableSet_ucell m j
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
  have hv : volume.real S = 1 / m := volume_ucell hm j
  set u := m * rise v m j with hu
  set c := ((j:ℝ) + 1 / 2) / m
  set V := wobble v m j
  have hV : 0 ≤ V := wobble_nonneg _ _ _
  set a := (j:ℝ) / m
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨by positivity,
    (div_le_one hm').mpr (by exact_mod_cast hj.le)⟩
  let g : ℝ → ℝ := fun x => f x - f a - u * (x - a)
  have hSI : S ⊆ Icc 0 1 := (ucell_subset hm hj).trans Ioc_subset_Icc_self
  -- the deviation from the line is small
  have hg (x : ℝ) (hx : x ∈ S) : g x ^ 2 ≤ V / m := by
    obtain ⟨x1, x2⟩ := (mem_ucell m j x).mp hx
    have hax : Ioc a x ⊆ S := fun y hy => (mem_ucell m j y).mpr ⟨hy.1, hy.2.trans x2⟩
    have e : g x = ∫ t in Ioc a x, (v t - u) := by
      have k1 : IntegrableOn v (Ioc a x) := h.integrableOn measure_Ioc_lt_top.ne
      rw [integral_sub k1 (integrableOn_const measure_Ioc_lt_top.ne), setIntegral_const,
        Real.volume_real_Ioc_of_le x1.le, ← intervalIntegral.integral_of_le x1.le,
        ← intervalIntegral.integral_interval_sub_left (h.intervalIntegrable 0 _)
          (h.intervalIntegrable 0 _), smul_eq_mul]
      simp only [g]
      rw [hp x (hSI hx), hp a ha]; ring
    have k2 : MemLp (fun t => v t - u) 2 (volume.restrict S) :=
      (h.memLp_ucell m j).sub (memLp_const u)
    rw [e]
    refine (sq_setIntegral_le measure_Ioc_lt_top.ne
      (k2.mono_measure (Measure.restrict_mono hax le_rfl))).trans ?_
    have k3 : volume.real (Ioc a x) ≤ 1 / m := by
      rw [Real.volume_real_Ioc_of_le x1.le]
      have : ((j:ℝ) + 1) / m = a + 1 / m := by simp only [a]; ring
      linarith
    have k4 : ∫ t in Ioc a x, (v t - u) ^ 2 ≤ V :=
      setIntegral_mono_set k2.integrable_sq (.of_forall fun _ => sq_nonneg _) hax.eventuallySubset
    calc _ ≤ 1 / m * V := mul_le_mul k3 k4 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hgc : ContinuousOn g (Icc 0 1) := by
    have := hp.continuousOn h
    fun_prop
  have hgm : AEStronglyMeasurable g (volume.restrict S) :=
    (hgc.mono hSI).aestronglyMeasurable hSm
  have g2 : MemLp g 2 (volume.restrict S) := by
    refine MemLp.of_bound hgm (√(V / m)) ((ae_restrict_iff' hSm).mpr (.of_forall fun x hx => ?_))
    exact Real.abs_le_sqrt (hg x hx)
  obtain ⟨c1, c2⟩ := integral_centered hm j
  have l1 : MemLp (fun x : ℝ => x - c) 2 (volume.restrict S) := by
    refine MemLp.of_bound (by fun_prop) (1 / m)
      ((ae_restrict_iff' hSm).mpr (.of_forall fun x hx => ?_))
    obtain ⟨x1, x2⟩ := (mem_ucell m j x).mp hx
    rw [Real.norm_eq_abs, abs_le]
    have e1 : c = a + 1 / 2 * (1 / m) := by simp only [c, a]; ring
    have e2 : ((j:ℝ) + 1) / m = a + 1 / m := by simp only [a]; ring
    have : 0 < 1 / (m:ℝ) := by positivity
    constructor <;> linarith
  have i1 := g2.integrable one_le_two
  have i2 := g2.integrable_sq
  have i3 := l1.integrable one_le_two
  have i4 := l1.integrable_sq
  have i5 : IntegrableOn (fun x => (x - c) * g x) S := l1.integrable_mul g2
  set γ := ∫ x in S, g x
  -- f minus its mean
  have hf (x : ℝ) : f x = u * (x - c) + g x + (f a + u * (c - a)) := by simp only [g]; ring
  have hpr : pr f m j = γ + 1 / m * (f a + u * (c - a)) := by
    rw [pr_eq]
    have k := i3.const_mul u
    calc _ = ∫ x in S, (u * (x - c) + g x + (f a + u * (c - a))) := by
          congr 1; ext x; exact hf x
      _ = _ := by
          have k' := k.add i1
          simp only [Pi.add_def] at k'
          rw [integral_add k' (integrable_const _), integral_add k i1, integral_const_mul, c1,
            setIntegral_const, hv, smul_eq_mul]
          ring
  have key : ∫ x in S, (f x - m * pr f m j) ^ 2 =
      u ^ 2 * (1 / (12 * m ^ 3)) + 2 * u * (∫ x in S, (x - c) * g x) +
        ((∫ x in S, g x ^ 2) - m * γ ^ 2) := by
    have k1 := i4.const_mul (u ^ 2)
    have k2 := i5.const_mul (2 * u)
    have k3 : Integrable (fun x => 2 * (m * γ) * (u * (x - c) + g x)) (volume.restrict S) :=
      ((i3.const_mul u).add i1).const_mul _
    have k4 : Integrable (fun x => u ^ 2 * (x - c) ^ 2 + 2 * u * ((x - c) * g x))
      (volume.restrict S) := k1.add k2
    have k5 : Integrable (fun x => u ^ 2 * (x - c) ^ 2 + 2 * u * ((x - c) * g x) + g x ^ 2)
      (volume.restrict S) := k4.add i2
    have k6 : Integrable (fun x => u ^ 2 * (x - c) ^ 2 + 2 * u * ((x - c) * g x) + g x ^ 2 -
      2 * (m * γ) * (u * (x - c) + g x)) (volume.restrict S) := k5.sub k3
    calc _ = ∫ x in S, (u ^ 2 * (x - c) ^ 2 + 2 * u * ((x - c) * g x) + g x ^ 2 -
          2 * (m * γ) * (u * (x - c) + g x) + (m * γ) ^ 2) := by
          congr 1; ext x
          rw [hpr, hf x]; field_simp; ring
      _ = _ := by
          rw [integral_add k6 (integrable_const _), integral_sub k5 k3, integral_add k4 i2,
            integral_add k1 k2, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_add (i3.const_mul u) i1, integral_const_mul, c1, c2, setIntegral_const, hv,
            smul_eq_mul]
          field_simp; ring
  have b1 : ∫ x in S, g x ^ 2 ≤ V / m ^ 2 := by
    calc _ ≤ ∫ _ in S, V / m := setIntegral_mono_on i2 (integrable_const _) hSm hg
      _ = _ := by rw [setIntegral_const, hv, smul_eq_mul]; ring
  have b2 : 0 ≤ (∫ x in S, g x ^ 2) - m * γ ^ 2 := by
    have := sq_setIntegral_le (volume_ucell_ne m j) g2
    change γ ^ 2 ≤ volume.real S * _ at this
    rw [hv, one_div, inv_mul_eq_div, le_div_iff₀ hm'] at this
    linarith
  have b3 : |∫ x in S, (x - c) * g x| ^ 2 ≤ 1 / (12 * m ^ 3) * (V / m ^ 2) := by
    have k0 (t : ℝ) : 0 ≤ (∫ x in S, (x - c) ^ 2) * t ^ 2 +
        2 * (∫ x in S, (x - c) * g x) * t + ∫ x in S, g x ^ 2 := by
      calc 0 ≤ ∫ x in S, (t * (x - c) + g x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        _ = ∫ x in S, (t ^ 2 * (x - c) ^ 2 + 2 * t * ((x - c) * g x) + g x ^ 2) := by
          congr 1; ext; ring
        _ = _ := by
          have k4 : Integrable (fun x => t ^ 2 * (x - c) ^ 2 + 2 * t * ((x - c) * g x))
            (volume.restrict S) := (i4.const_mul _).add (i5.const_mul _)
          rw [integral_add k4 i2, integral_add (i4.const_mul _) (i5.const_mul _),
            integral_const_mul, integral_const_mul]
          ring
    have k1 := discrim_le_zero fun t => by
      have := k0 t
      rwa [pow_two t] at this
    rw [discrim, c2] at k1
    rw [sq_abs]
    have : 1 / (12 * (m:ℝ) ^ 3) * ∫ x in S, g x ^ 2 ≤ 1 / (12 * m ^ 3) * (V / m ^ 2) := by gcongr
    linarith
  set I := ∫ x in S, (x - c) * g x
  have b4 : |2 * u * I| ≤ rise v m j ^ 2 / (m * s) + s * V / m ^ 2 := by
    have : (2 * u * I) ^ 2 ≤ (rise v m j ^ 2 / (m * s) + s * V / m ^ 2) ^ 2 := by
      calc _ = 4 * u ^ 2 * |I| ^ 2 := by rw [sq_abs]; ring
        _ ≤ 4 * u ^ 2 * (1 / (12 * m ^ 3) * (V / m ^ 2)) := by gcongr
        _ ≤ 4 * (rise v m j ^ 2 / (m * s)) * (s * V / m ^ 2) := by
          have e : 4 * (rise v m j ^ 2 / (m * s)) * (s * V / m ^ 2) =
            4 * u ^ 2 * (1 / m ^ 3 * (V / m ^ 2)) := by rw [hu]; field_simp
          rw [e]
          gcongr
          have : (0:ℝ) < m ^ 3 := by positivity
          linarith
        _ ≤ _ := by nlinarith [sq_nonneg (rise v m j ^ 2 / (m * s) - s * V / m ^ 2)]
    exact abs_le_of_sq_le_sq this (by positivity)
  have e : u ^ 2 * (1 / (12 * (m:ℝ) ^ 3)) = rise v m j ^ 2 / (12 * m) := by rw [hu]; field_simp
  rw [key, e]
  have b5 : (∫ x in S, g x ^ 2) - m * γ ^ 2 ≤ V / m ^ 2 := by nlinarith [sq_nonneg γ]
  have e2 : (s + 1) * V / m ^ 2 = s * V / m ^ 2 + V / m ^ 2 := by ring
  rw [e2, abs_le]
  obtain ⟨d1, d2⟩ := abs_le.mp b4
  have : 0 ≤ V / (m:ℝ) ^ 2 := by positivity
  constructor <;> linarith

theorem bin_bias (h : Slope v A C) (hp : Prim f v) (hm : 0 < m) (hj : j < m) :
    |(∫ x in ucell m j, (f x - m * pr f m j) ^ 2) - rise v m j ^ 2 / (12 * m)| ≤
      rise v m j ^ 2 / (m * √m) + (√m + 1) * wobble v m j / m ^ 2 :=
  bin_bias_free h.toSlopeL2 hp hm hj (Real.sqrt_pos.mpr (by exact_mod_cast hm))

/-- **P1.** The bias under (S). -/
theorem UnitDensity.bias_expansion (hf : UnitDensity f f') : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    |bias f (1 / m) 0 - slopeEnergy f' / (12 * m ^ 2)| ≤ C / (m ^ 2 * √m) := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  have hA := h.energy_nonneg
  have hC := h.pos
  set A := slopeEnergy f'
  refine ⟨A + 3 * C + 1, by positivity, fun m hm => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hm'
  have hss : √(m:ℝ) * √m = m := Real.mul_self_sqrt (by linarith)
  have hsm : √(m:ℝ) ≤ m := by nlinarith
  have h1 := h.sum_sq hm
  have h2 := h.sum_wobble hm
  set R := ∑ j ∈ Finset.range m, rise v m j ^ 2
  set V := ∑ j ∈ Finset.range m, wobble v m j
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => wobble_nonneg _ _ _
  have h3 : |bias f (1 / m) 0 - R / (12 * m)| ≤ R / (m * √m) + (√m + 1) * V / m ^ 2 := by
    rw [bias_eq_bins hf.toUnitH1 hm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj =>
      bin_bias h hp hm (Finset.mem_range.mp hj)).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.mul_sum]
  have hR : R = (A - V) / m := by rw [← h1]; field_simp
  have h4 : |R / (12 * m) - A / (12 * m ^ 2)| ≤ C / (m ^ 2 * √m) := by
    have e : R / (12 * m) - A / (12 * (m:ℝ) ^ 2) = -(V / (12 * m ^ 2)) := by
      rw [hR]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ C / m / (12 * m ^ 2) := by gcongr
      _ = C / (m ^ 2 * (12 * m)) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have h5 : R / (m * √m) ≤ A / (m ^ 2 * √m) := by
    rw [hR, div_div, show (m:ℝ) * (m * √m) = m ^ 2 * √m by ring]
    gcongr; linarith
  have h6 : (√m + 1) * V / m ^ 2 ≤ 2 * C / (m ^ 2 * √m) := by
    calc _ ≤ (√m + √m) * (C / m) / m ^ 2 := by gcongr
      _ = 2 * C / (m ^ 2 * √m) := by
        nth_rewrite 3 [← hss]; field_simp; ring
  have e : (A + 3 * C + 1) / ((m:ℝ) ^ 2 * √m) = C / (m ^ 2 * √m) + (A / (m ^ 2 * √m) +
      2 * C / (m ^ 2 * √m)) + 1 / (m ^ 2 * √m) := by ring
  have h7 : 0 ≤ 1 / ((m:ℝ) ^ 2 * √m) := by positivity
  calc _ ≤ |bias f (1 / m) 0 - R / (12 * m)| + |R / (12 * m) - A / (12 * m ^ 2)| := abs_sub_le _ _ _
    _ ≤ _ := by rw [e]; linarith

end OracleCount.RegularSecond
