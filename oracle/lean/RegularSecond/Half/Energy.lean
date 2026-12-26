module

public import RegularSecond.GoalsHalf
public import RegularSecond.Shared.Loss

/-! # Pieces of a density in $H^{3/2}$

Second differences bound the height of f by its mass and the Gagliardo seminorm of f' near the
point. The local seminorms are summable. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The integrand of the Gagliardo seminorm. -/
def quot (f' : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (f' p.1 - f' p.2) / (p.1 - p.2)

theorem sq_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {g : α → ℝ} (hg : MemLp g 2 ν) : (∫ x, g x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, g x ^ 2 ∂ν := by
  have i1 : Integrable g ν := hg.integrable one_le_two
  have i2 := hg.integrable_sq
  set V := ν.real univ
  set I := ∫ x, g x ∂ν
  set S := ∫ x, g x ^ 2 ∂ν
  have hV : 0 ≤ V := measureReal_nonneg
  have h : 0 ≤ ∫ x, (V * g x - I) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ x, (V * g x - I) ^ 2 ∂ν = V * (V * S - I ^ 2) := by
    have j1 : Integrable (fun x => V ^ 2 * g x ^ 2 - 2 * V * I * g x) ν :=
      (i2.const_mul _).sub (i1.const_mul _)
    calc _ = ∫ x, (V ^ 2 * g x ^ 2 - 2 * V * I * g x + I ^ 2) ∂ν := by congr 1; ext; ring
      _ = V ^ 2 * S - 2 * V * I * I + V * I ^ 2 := by
        rw [integral_add j1 (integrable_const _), integral_sub (i2.const_mul _) (i1.const_mul _),
          integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      _ = _ := by ring
  rw [e] at h
  rcases hV.eq_or_lt with h0 | h0
  · have : ν = 0 := by
      have := (measureReal_eq_zero_iff (measure_ne_top ν univ)).mp h0.symm
      exact Measure.measure_univ_eq_zero.mp this
    simp [I, this, ← h0]
  · linarith [nonneg_of_mul_nonneg_right h h0]

variable (hf : DensityHalf f f')
include hf

theorem DensityHalf.memLp_quot : MemLp (quot f') 2 (volume.prod volume) := by
  have h1 : AEStronglyMeasurable (quot f') (volume.prod volume) := by
    have h2 := hf.slope.aestronglyMeasurable
    exact ((h2.comp_fst.sub h2.comp_snd).aemeasurable.div
      (measurable_fst.sub measurable_snd).aemeasurable).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq h1).mpr hf.half

theorem DensityHalf.slope_dev {x l : ℝ} (hl : 0 < l) :
    ∃ m : ℝ, ∫ u in Ioc (x - l) (x + l), |f' u - m| ≤
      2 * l * √(∫ p in Icc (x - l) (x + l) ×ˢ Icc (x - l) (x + l), quot f' p ^ 2) := by
  set I := Icc (x - l) (x + l)
  set ν := volume.restrict I
  set S := ∫ p in I ×ˢ I, quot f' p ^ 2
  have hfin : IsFiniteMeasure ν := ⟨by simp [ν, I]⟩
  have hV : ν.real univ = 2 * l := by
    simp only [ν, measureReal_restrict_apply_univ, I]
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hs : Integrable f' ν := (hf.slope.restrict I).integrable one_le_two
  have hprod : (volume.prod volume).restrict (I ×ˢ I) = ν.prod ν := (Measure.prod_restrict I I).symm
  have hq : MemLp (quot f') 2 (ν.prod ν) := by rw [← hprod]; exact hf.memLp_quot.restrict _
  have hS : S = ∫ p, quot f' p ^ 2 ∂ν.prod ν := by rw [← hprod]; rfl
  have hq1 : Integrable (fun p => |quot f' p|) (ν.prod ν) := (hq.integrable one_le_two).abs
  refine ⟨(∫ v, f' v ∂ν) / (2 * l), ?_⟩
  have h1 (u : ℝ) : 2 * l * |f' u - (∫ v, f' v ∂ν) / (2 * l)| ≤ ∫ v, |f' u - f' v| ∂ν := by
    have : 2 * l * |f' u - (∫ v, f' v ∂ν) / (2 * l)| = |∫ v, (f' u - f' v) ∂ν| := by
      rw [integral_sub (integrable_const _) hs, integral_const, hV, smul_eq_mul,
        ← abs_of_pos (show 0 < 2 * l by linarith), ← abs_mul, abs_of_pos (show 0 < 2 * l by linarith)]
      congr 1; field_simp
    rw [this]
    exact abs_integral_le_integral_abs
  have hd : Integrable (fun p : ℝ × ℝ => |f' p.1 - f' p.2|) (ν.prod ν) :=
    ((hs.comp_fst ν).sub (hs.comp_snd ν)).abs
  have h2 : 2 * l * ∫ u, |f' u - (∫ v, f' v ∂ν) / (2 * l)| ∂ν ≤
      ∫ p, |f' p.1 - f' p.2| ∂ν.prod ν := by
    rw [← integral_const_mul, integral_prod _ hd]
    exact integral_mono (((hs.sub (integrable_const _)).abs).const_mul _) hd.integral_prod_left h1
  have h3 : ∫ p, |f' p.1 - f' p.2| ∂ν.prod ν ≤ 2 * l * ∫ p, |quot f' p| ∂ν.prod ν := by
    rw [← integral_const_mul, ← hprod]
    refine setIntegral_mono_on (by rw [IntegrableOn, hprod]; exact hd)
      (by rw [IntegrableOn, hprod]; exact hq1.const_mul _)
      (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
    rcases eq_or_ne p.1 p.2 with h | h
    · rw [h]; simp only [sub_self, abs_zero]; positivity
    · have h' : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr h
      have e : f' p.1 - f' p.2 = (p.1 - p.2) * quot f' p := by unfold quot; field_simp
      rw [e, abs_mul]
      gcongr
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : ∫ p, |quot f' p| ∂ν.prod ν ≤ 2 * l * √S := by
    have h5 := sq_integral_le (g := fun p => |quot f' p|) hq.abs
    have h6 : (ν.prod ν).real univ = (2 * l) ^ 2 := by
      rw [← univ_prod_univ, measureReal_prod_prod, hV, sq]
    simp only [sq_abs] at h5
    rw [h6, ← hS] at h5
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rwa [mul_pow, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have h7 : ∫ u in Ioc (x - l) (x + l), |f' u - (∫ v, f' v ∂ν) / (2 * l)| =
      ∫ u, |f' u - (∫ v, f' v ∂ν) / (2 * l)| ∂ν := (integral_Icc_eq_integral_Ioc).symm
  rw [h7]
  have h8 : 2 * l * ∫ u, |f' u - (∫ v, f' v ∂ν) / (2 * l)| ∂ν ≤ 2 * l * (2 * l * √S) :=
    h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith)))
  exact le_of_mul_le_mul_left h8 (by linarith)

/-- **Height from mass and seminorm.** -/
theorem DensityHalf.le_mass_add {x l : ℝ} (hl : 0 < l) :
    f x ≤ (∫ u in Icc (x - l) (x + l), f u) / (2 * l) +
      l * √(∫ p in Icc (x - l) (x + l) ×ˢ Icc (x - l) (x + l), quot f' p ^ 2) := by
  obtain ⟨m, hm⟩ := hf.slope_dev (x := x) hl
  set A := √(∫ p in Icc (x - l) (x + l) ×ˢ Icc (x - l) (x + l), quot f' p ^ 2)
  have hi (a b : ℝ) : IntervalIntegrable f' volume a b :=
    ((hf.slope.locallyIntegrable one_le_two).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  have hc := hf.toDensity.continuous
  have hdev (a b : ℝ) : IntervalIntegrable (fun u => |f' u - m|) volume a b :=
    ((hi a b).sub intervalIntegrable_const).abs
  have h1 : ∀ t ∈ Icc 0 l, 2 * f x - 2 * l * A ≤ f (x + t) + f (x - t) := by
    intro t ht
    have e1 := hf.ftc x (x + t)
    have e2 := hf.ftc (x - t) x
    have e3 : ∫ u in x..(x + t), (f' u - m) = (f (x + t) - f x) - t * m := by
      rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const, ← e1,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have e4 : ∫ u in (x - t)..x, (f' u - m) = (f x - f (x - t)) - t * m := by
      rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const, ← e2,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have h2 := intervalIntegral.abs_integral_le_integral_abs (f := fun u => f' u - m)
      (μ := volume) (show x ≤ x + t by linarith [ht.1])
    have h3 := intervalIntegral.abs_integral_le_integral_abs (f := fun u => f' u - m)
      (μ := volume) (show x - t ≤ x by linarith [ht.1])
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hdev (x - t) x) (hdev x (x + t))
    have h5 : ∫ u in (x - t)..(x + t), |f' u - m| ≤ 2 * l * A := by
      refine le_trans ?_ hm
      rw [intervalIntegral.integral_of_le (by linarith [ht.1])]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hdev _ _))
        (.of_forall fun _ => abs_nonneg _) (Filter.EventuallySubset.of_subset
          (Ioc_subset_Ioc (by linarith [ht.2]) (by linarith [ht.2])))
    rw [e3] at h2
    rw [e4] at h3
    linarith [neg_abs_le ((f (x + t) - f x) - t * m), le_abs_self ((f x - f (x - t)) - t * m)]
  have c1 : Continuous fun t => f (x + t) := by fun_prop
  have c2 : Continuous fun t => f (x - t) := by fun_prop
  have h2 := intervalIntegral.integral_mono_on hl.le
    (intervalIntegrable_const (μ := volume) (c := 2 * f x - 2 * l * A))
    ((c1.add c2).intervalIntegrable 0 l) h1
  have h3 : ∫ t in (0:ℝ)..l, (f (x + t) + f (x - t)) = ∫ u in Icc (x - l) (x + l), f u := by
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_left (fun u => f u),
      intervalIntegral.integral_comp_sub_left (fun u => f u), add_zero, sub_zero, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  have h4 := h2.trans_eq h3
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h4
  rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith)]
  linarith

end OracleCount.RegularSecond
