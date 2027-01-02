module

public import RegularSecond.Modulus.Variation
public import RegularSecond.LineFormula.Domain
public import RegularSecond.Select.Unit

/-! # Uniform bias expansion on the three domains

Use a common slope-variation argument at all origins. On the finite interval
we only zero-extend the slope after specifying its intrinsic smoothness. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

open LineFormula

variable {Ω : Set ℝ} {f v : ℝ → ℝ} {α A C h a : ℝ} {m : ℕ}

private theorem estimate (hα : 0 < α) (hh : 0 < h) (h₁ : h ≤ 1)
    (hb : bias v h a ≤ C * (h ^ α)^2)
    (he : ∀ η > (0:ℝ), |bias f h a - h ^ 2 / 12 * A| ≤
      η * h ^ 2 * A + (2 + 1 / η) * (h ^ 2 * bias v h a)) :
    |bias f h a - h ^ 2 / 12 * A| ≤ (A + 3*C) * (h^2 * h^α) := by
  have hp : 0 < h ^ α := by positivity
  have hl : h ^ α ≤ 1 := rpow_le_one hh.le h₁ hα.le
  refine (he _ hp).trans ?_
  have hu : (2 + 1 / h^α) * (h ^ 2 * bias v h a) ≤ 3 * C * (h ^ 2 * h^α) := by
    have h₀ := bias_nonneg v h a
    calc
      _ ≤ (3 / h^α) * (h ^ 2 * (C * (h ^ α)^2)) := by
        have : 1 ≤ 1 / h^α := (one_le_div hp).mpr hl
        gcongr
        rw [show 3 / h^α = 3 * (1 / h^α) by ring]
        linarith
      _ = _ := by field_simp
  linarith

private theorem aligned_line (hΩ : Ω ∈ lineDomains) (H : Fits Ω h a) : Aligned Ω h a := by
  intro x y hx hy hb hxΩ
  rcases H with ⟨hh,rfl | rfl⟩
  · trivial
  rcases hΩ with rfl | rfl
  · trivial
  have hpos : 0 < x := lt_of_le_of_ne hxΩ (Ne.symm hx)
  have h₁ : x ∈ cell h 0 (bin h 0 y) := (bin_eq_iff hh).mp hb
  have h₂ : y ∈ cell h 0 (bin h 0 y) := (bin_eq_iff hh).mp rfl
  set j := bin h 0 y
  obtain ⟨_,hu⟩ := h₁
  obtain ⟨hl,_⟩ := h₂
  have hj : 0 < (j:ℝ) + 1 := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hh.le]
  have hj' : 0 < j + 1 := by exact_mod_cast hj
  have hj₀ : 0 ≤ (j:ℝ) := by exact_mod_cast (show 0 ≤ j by omega)
  exact le_trans (by positivity) hl.le

theorem bias_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hα : 0 < α) (hs : Shift Ω v α) :
    ∃ C > (0:ℝ), ∀ h a, Fits Ω h a → h ≤ 1 →
      |bias f h a - h ^ 2 / 12 * (∫ x, v x ^ 2)| ≤ C * (h^2 * h^α) := by
  obtain ⟨C,hC,hb⟩ := hs.bias_bound (LineH1.meas_dom hΩ) hf.slope
    (fun x hx => (hf.outside x hx).2) hα
  have := hf.slope_pos hΩ
  exact ⟨_,add_pos_of_pos_of_nonneg this (show 0 ≤ 3*C by positivity),
    fun h a H h₁ => estimate hα H.1 h₁ (hb h a H.1 h₁ (aligned_line hΩ H))
      (fun _ hη => hf.bias_expand hΩ H hη)⟩

private theorem inside_unit (hm : 0 < m) {j : ℤ} {x y : ℝ}
    (hx : x ∈ cell (1 / m) 0 j) (hy : y ∈ cell (1 / m) 0 j)
    (h : x ∈ Ioc (0:ℝ) 1) : y ∈ Ioc (0:ℝ) 1 := by
  by_cases hj : ∃ i ∈ Finset.range m, (i:ℤ) = j
  · obtain ⟨i,hi,rfl⟩ := hj
    exact ucell_subset hm (Finset.mem_range.mp hi) hy
  push Not at hj
  exact (cell_outside hm hj hx h).elim

private theorem aligned_unit (hm : 0 < m) : Aligned (Icc (0:ℝ) 1) (1/m) 0 := by
  intro x y hx _ hb hxΩ
  have hh : (0:ℝ) < 1 / m := by positivity
  exact Ioc_subset_Icc_self (inside_unit hm ((bin_eq_iff hh).mp hb)
    ((bin_eq_iff hh).mp rfl) ⟨lt_of_le_of_ne hxΩ.1 (Ne.symm hx),hxΩ.2⟩)

private theorem cell_ftc (hm : 0 < m)
    {u : ℝ → ℝ} (hu : MemLp u 2 volume) (hp : Prim f u)
    (hoff : ∀ x ∉ Icc (0:ℝ) 1, u x = 0) :
    CellFtc ((Ioc (0:ℝ) 1).indicator f) u (1/m) 0 := by
  intro j x hx y hy
  by_cases h : x ∈ Ioc (0:ℝ) 1
  · have h' := inside_unit hm hx hy h
    rw [indicator_of_mem h,indicator_of_mem h',hp x (Ioc_subset_Icc_self h),
      hp y (Ioc_subset_Icc_self h')]
    have hi (a b : ℝ) : IntervalIntegrable u volume a b :=
      ((hu.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)]
    ring
  have h' : y ∉ Ioc (0:ℝ) 1 := fun h' => h (inside_unit hm hy hx h')
  rw [indicator_of_notMem h,indicator_of_notMem h',sub_zero,eq_comm]
  refine intervalIntegral.integral_zero_ae ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht ht'
  apply hoff
  intro hc
  have ht₁ : t ∈ cell (1/m) 0 j := by
    rcases mem_uIoc.mp ht' with h₁ | h₁
    · exact ⟨hx.1.trans h₁.1,h₁.2.trans hy.2⟩
    · exact ⟨hy.1.trans h₁.1,h₁.2.trans hx.2⟩
  exact h (inside_unit hm ht₁ hx ⟨lt_of_le_of_ne hc.1 (Ne.symm ht),hc.2⟩)

theorem bias_unit (hf : UnitH1 f v) (hα : 0 < α) (hs : Shift (Icc (0:ℝ) 1) v α) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0 < m →
      |bias f (1/m) 0 - (1/(m:ℝ)) ^ 2 / 12 * slopeEnergy v| ≤
        C * ((1/(m:ℝ))^2 * (1/(m:ℝ))^α) := by
  let u := (Icc (0:ℝ) 1).indicator v
  have hu : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hf.slope
  have hu₀ (x) (hx : x ∈ Icc (0:ℝ) 1) : u x = v x := indicator_of_mem hx _
  have hoff (x) (hx : x ∉ Icc (0:ℝ) 1) : u x = 0 := indicator_of_notMem hx _
  have hp := hf.prim (.of_forall hu₀)
  have he : (∫ x, u x ^ 2) = slopeEnergy v := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0:ℝ) 1)
      (fun x hx => by simp [hoff x hx]),slopeEnergy,intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hu₀ x hx]
  have hs' : Shift (Icc (0:ℝ) 1) u α := by
    obtain ⟨C,hC,hshift⟩ := hs
    refine ⟨C,hC,fun t ht => le_trans (le_of_eq ?_) (hshift t ht)⟩
    refine setIntegral_congr_fun (measurable_overlap measurableSet_Icc t) fun x hx => ?_
    rw [hu₀ x hx.1, hu₀ (x+t) hx.2]
  have hfe : (Ioc (0:ℝ) 1).indicator f =ᵐ[volume] f := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    by_cases h : x ∈ Ioc (0:ℝ) 1
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h, hf.outside x (fun h' =>
      h ⟨lt_of_le_of_ne h'.1 (Ne.symm hx),h'.2⟩)]
  obtain ⟨C,hC,hb⟩ := hs'.bias_bound measurableSet_Icc hu hoff hα
  have hA : 0 < slopeEnergy v := hf.nonuniform
  refine ⟨_, add_pos_of_pos_of_nonneg hA (show 0 ≤ 3*C by positivity),fun m hm => ?_⟩
  have h₀ : (0:ℝ) < 1/m := by positivity
  have h₁ : (1:ℝ)/m ≤ 1 := one_div_le_one_div_of_le one_pos (by exact_mod_cast hm) |>.trans (by simp)
  refine estimate hα h₀ h₁ (hb _ _ h₀ h₁ (aligned_unit hm)) fun η hη => ?_
  have hd := cell_ftc hm hu hp hoff
  have h := LineFormula.bias_expand h₀ ((memLp_congr_ae hfe).mpr hf.memLp) hu hd hη
  rwa [he,bias_congr hfe] at h

end OracleCount.RegularSecond.Modulus
