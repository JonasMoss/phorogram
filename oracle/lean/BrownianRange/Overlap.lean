module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # The integral of the smaller of (log uv)² and (log (1-u)(1-v))² over the unit square

`overlap_int`: it is at least π²/3 - 2. -/

open MeasureTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

private theorem pow_log (n : ℕ) : ∫ v in (0:ℝ)..1, v^(n+1) * (-Real.log v) = 1/((n:ℝ)+2)^2 := by
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have hc : Continuous fun v : ℝ => v^(n+1) * (-Real.log v) := by
    have : (fun v : ℝ => v^(n+1) * (-Real.log v)) = fun v => -(v^n * (v * Real.log v)) := by
      funext v; ring
    rw [this]; exact ((continuous_pow n).mul Real.continuous_mul_log).neg
  have hF : Continuous fun v : ℝ => v^(n+2)/((n:ℝ)+2)^2 + v * (v^(n+1) * (-Real.log v))/((n:ℝ)+2) :=
    ((continuous_pow _).div_const _).add ((continuous_id.mul hc).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF.continuousOn (fun v hv => ?_)
    (hc.intervalIntegrable _ _)]
  · simp
  · have hv0 : v ≠ 0 := hv.1.ne'
    have h1 := ((hasDerivAt_pow (n+2) v).div_const (((n:ℝ)+2)^2)).add
      (((hasDerivAt_id v).mul ((hasDerivAt_pow (n+1) v).mul (Real.hasDerivAt_log hv0).neg)).div_const
        ((n:ℝ)+2))
    refine h1.congr_deriv ?_
    simp only [id, Nat.add_sub_cancel, show n+2-1 = n+1 by omega, Pi.neg_apply, Pi.mul_apply]
    push_cast
    field_simp
    ring

private theorem unit_int {f : ℝ → ℝ} (hf : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ f v)
    (hi : IntervalIntegrable f volume 0 1) :
    ∫⁻ v in Ioo (0:ℝ) 1, ENNReal.ofReal (f v) = ENNReal.ofReal (∫ v in (0:ℝ)..1, f v) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal ((hi.1).mono_set Ioo_subset_Ioc_self)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using hf v hv

private theorem sum_value : HasSum (fun k : ℕ => 1/((k:ℝ)+1) * (1/((k:ℝ)+2)^2)) (2 - π^2/6) := by
  have h1 : HasSum (fun k : ℕ => 1/((k:ℝ)+1) - 1/((k:ℝ)+2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sub_nonneg.2 (by gcongr; norm_num)]
    have e (n : ℕ) : ∑ k ∈ Finset.range n, (1/((k:ℝ)+1) - 1/((k:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp only [e]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have h2 : HasSum (fun k : ℕ => 1/((k:ℝ)+2)^2) (π^2/6 - 1) := by
    have := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  refine (h1.sub h2).congr_fun (fun k => ?_) |> fun h => by convert h using 1; ring
  have h3 : (k:ℝ)+1 ≠ 0 := by positivity
  have h4 : (k:ℝ)+2 ≠ 0 := by positivity
  field_simp; ring

private theorem log_int : IntervalIntegrable (fun v => Real.log v * Real.log (1-v)) volume 0 1 ∧
    ∫ v in (0:ℝ)..1, Real.log v * Real.log (1-v) = 2 - π^2/6 := by
  have hm : Measurable fun v : ℝ => Real.log v * Real.log (1-v) := by fun_prop
  have h0 (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ Real.log v * Real.log (1-v) :=
    mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hv.1.le hv.2.le)
      (Real.log_nonpos (by linarith [hv.2]) (by linarith [hv.1]))
  have h0' : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun v => Real.log v * Real.log (1-v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using h0 v hv
  have hv0 : 0 ≤ 2 - π^2/6 := sum_value.nonneg fun k => by positivity
  have h1 : ∫⁻ v in Ioo (0:ℝ) 1, ENNReal.ofReal (Real.log v * Real.log (1-v)) =
      ENNReal.ofReal (2 - π^2/6) := by
    calc _ = ∫⁻ v in Ioo (0:ℝ) 1, ∑' k : ℕ,
          ENNReal.ofReal (1/((k:ℝ)+1) * (v^(k+1) * (-Real.log v))) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
          have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one
            (by rw [abs_of_pos hv.1]; exact hv.2)).mul_right (-Real.log v)
          have h3 (k : ℕ) : 0 ≤ 1/((k:ℝ)+1) * (v^(k+1) * (-Real.log v)) := by
            have := Real.log_nonpos hv.1.le hv.2.le
            have := hv.1.le
            exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
          have h4 : HasSum (fun k : ℕ => 1/((k:ℝ)+1) * (v^(k+1) * (-Real.log v)))
              (Real.log v * Real.log (1-v)) := by
            convert h2 using 1
            · funext k; ring
            · ring
          rw [← h4.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h3 h4.summable]
      _ = ∑' k : ℕ, ENNReal.ofReal (1/((k:ℝ)+1) * (1/((k:ℝ)+2)^2)) := by
          rw [lintegral_tsum fun k => by fun_prop]
          congr 1; funext k
          have hc : Continuous fun v : ℝ => 1/((k:ℝ)+1) * (v^(k+1) * (-Real.log v)) := by
            have : (fun v : ℝ => 1/((k:ℝ)+1) * (v^(k+1) * (-Real.log v))) =
                fun v => 1/((k:ℝ)+1) * -(v^k * (v * Real.log v)) := by funext v; ring
            rw [this]; exact ((continuous_pow k).mul Real.continuous_mul_log).neg.const_mul _
          rw [unit_int (fun v hv => ?_) (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
            pow_log]
          have := Real.log_nonpos hv.1.le hv.2.le
          have := hv.1.le
          exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) sum_value.summable,
            sum_value.tsum_eq]
  have hi : IntegrableOn (fun v => Real.log v * Real.log (1-v)) (Ioo 0 1) :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal h0', h1]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae h0' hm.aestronglyMeasurable, h1, ENNReal.toReal_ofReal hv0]

private def prim (c u : ℝ) : ℝ := u*(Real.log u+c)^2 - 2*(u*(Real.log u+c)) + 2*u

private theorem prim_deriv (c : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (prim c) ((Real.log u+c)^2) u := by
  have h := (Real.hasDerivAt_log hu).add_const c
  refine ((((hasDerivAt_id u).mul (h.pow 2)).sub (((hasDerivAt_id u).mul h).const_mul 2)).add
    ((hasDerivAt_id u).const_mul 2)).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  push_cast; ring

private theorem sq_int : IntervalIntegrable (fun v => Real.log v^2) volume 0 1 ∧
    ∫ v in (0:ℝ)..1, Real.log v^2 = 2 := by
  have hc : ContinuousOn (prim 0) (Icc 0 1) := by
    have h1 : Continuous fun u : ℝ => 4*(√u * Real.log √u)^2 - 2*(u*Real.log u) + 2*u :=
      ((((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2).const_mul 4).sub
        (Real.continuous_mul_log.const_mul 2)).add (by fun_prop)
    refine h1.continuousOn.congr fun u hu => ?_
    dsimp only
    rw [prim, Real.log_sqrt hu.1, mul_pow, Real.sq_sqrt hu.1]; ring
  have hd (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : HasDerivAt (prim 0) (Real.log v^2) v := by
    simpa using prim_deriv 0 hv.1.ne'
  have hi : IntervalIntegrable (fun v => Real.log v^2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun v _ => sq_nonneg _)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  simp [prim]

private theorem one_int : IntervalIntegrable Real.log volume 0 1 ∧ ∫ v in (0:ℝ)..1, Real.log v = -1 :=
  ⟨intervalIntegral.intervalIntegrable_log', by simp [integral_log]⟩

private theorem flip {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun v => f (1-v)) volume 0 1 ∧
      ∫ v in (0:ℝ)..1, f (1-v) = ∫ v in (0:ℝ)..1, f v := by
  constructor
  · simpa using (h.comp_sub_left 1).symm
  · simp

private def sym (v : ℝ) : ℝ := (Real.log (1-v) + Real.log v)^2 - 2*(Real.log (1-v) + Real.log v) + 2

private theorem sym_int : IntervalIntegrable sym volume 0 1 ∧
    ∫ v in (0:ℝ)..1, sym v = 14 - π^2/3 := by
  obtain ⟨a1, a2⟩ := sq_int
  obtain ⟨b1, b2⟩ := flip a1
  obtain ⟨c1, c2⟩ := one_int
  obtain ⟨d1, d2⟩ := flip c1
  obtain ⟨e1, e2⟩ := log_int
  have e : sym = fun v => Real.log v^2 + Real.log (1-v)^2 + 2*(Real.log v * Real.log (1-v)) -
      2*Real.log v - 2*Real.log (1-v) + 2 := by funext v; unfold sym; ring
  rw [a2] at b2
  rw [c2] at d2
  have i1 := a1.add b1
  have i2 := i1.add (e1.const_mul 2)
  have i3 := i2.sub (c1.const_mul 2)
  have i4 := i3.sub (d1.const_mul 2)
  rw [e]
  refine ⟨i4.add (by simp), ?_⟩
  rw [intervalIntegral.integral_add i4 (by simp), intervalIntegral.integral_sub i3 (d1.const_mul 2),
    intervalIntegral.integral_sub i2 (c1.const_mul 2), intervalIntegral.integral_add i1 (e1.const_mul 2),
    intervalIntegral.integral_add a1 b1]
  simp only [intervalIntegral.integral_const_mul, a2, b2, c2, d2, e2]
  simp; ring

private def tri (v : ℝ) : ℝ := Real.log v^2 - 2*Real.log v + 2 - (1-v)*sym v

private theorem tri_int : IntervalIntegrable tri volume 0 1 ∧ ∫ v in (0:ℝ)..1, tri v = π^2/6 - 1 := by
  obtain ⟨a1, a2⟩ := sq_int
  obtain ⟨c1, c2⟩ := one_int
  obtain ⟨s1, s2⟩ := sym_int
  have h1 : IntervalIntegrable (fun v => v * sym v) volume 0 1 := s1.continuousOn_mul continuousOn_id
  obtain ⟨h2, h3⟩ := flip h1
  have hs (v : ℝ) : sym (1-v) = sym v := by unfold sym; rw [sub_sub_cancel]; ring
  simp only [hs] at h2 h3
  have h4 : (∫ v in (0:ℝ)..1, (1-v) * sym v) + ∫ v in (0:ℝ)..1, v * sym v = 14 - π^2/3 := by
    rw [← intervalIntegral.integral_add h2 h1, ← s2]
    congr 1; funext v; ring
  have i1 := a1.sub (c1.const_mul 2)
  have i2 : IntervalIntegrable (fun v => Real.log v^2 - 2*Real.log v + 2) volume 0 1 := i1.add (by simp)
  refine ⟨i2.sub h2, ?_⟩
  unfold tri
  rw [intervalIntegral.integral_sub i2 h2, intervalIntegral.integral_add i1 (by simp),
    intervalIntegral.integral_sub a1 (c1.const_mul 2)]
  simp only [intervalIntegral.integral_const_mul, a2, c2]
  simp; linarith

private theorem tri_eq {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ tri v ∧
    ∫⁻ u in Ioo (1-v) 1, ENNReal.ofReal ((Real.log u + Real.log v)^2) = ENNReal.ofReal (tri v) := by
  have h1v : 0 < 1 - v := sub_pos.2 hv.2
  have hab : 1 - v ≤ 1 := by linarith [hv.1]
  have hu (u : ℝ) (hu : u ∈ uIcc (1-v) 1) : u ≠ 0 := by
    rw [uIcc_of_le hab] at hu; linarith [hu.1]
  have hc : ContinuousOn (fun u => (Real.log u + Real.log v)^2) (uIcc (1-v) 1) :=
    ((Real.continuousOn_log.mono hu).add continuousOn_const).pow 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u h => prim_deriv (Real.log v) (hu u h))
    hc.intervalIntegrable
  have h2 : prim (Real.log v) 1 - prim (Real.log v) (1-v) = tri v := by
    unfold prim tri sym; rw [Real.log_one]; ring
  rw [h2] at h
  have h3 : 0 ≤ tri v := h ▸ intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
  refine ⟨h3, ?_⟩
  rw [← h, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun u => sq_nonneg _)]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hc.intervalIntegrable).mono_set
    Ioo_subset_Ioc_self

private theorem flip_set (F : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ u in Ioo a b, F (1-u) = ∫⁻ u in Ioo (1-b) (1-a), F u := by
  have h := (Measure.measurePreserving_sub_left volume (1:ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding F (Ioo (1-b) (1-a))
  rw [← h]
  congr 2
  ext x; simp only [mem_Ioo, mem_preimage]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem small_eq {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (h : 1 - v < u) :
    min (-Real.log (u*v)) (-Real.log ((1-u)*(1-v)))^2 = (Real.log u + Real.log v)^2 := by
  have h1 : 0 < (1-u)*(1-v) := mul_pos (sub_pos.2 hu.2) (sub_pos.2 hv.2)
  rw [min_eq_left (neg_le_neg (Real.log_le_log h1 (by nlinarith))), neg_sq,
    Real.log_mul hu.1.ne' hv.1.ne']

/-- **The integral of the smaller square** is at least π²/3 - 2. -/
theorem overlap_int : ENNReal.ofReal (π^2/3 - 2) ≤ ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1,
    ENNReal.ofReal (min (-Real.log (u*v)) (-Real.log ((1-u)*(1-v)))^2) := by
  have hv' {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 1 - v ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h1 (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : ENNReal.ofReal (tri v) + ENNReal.ofReal (tri (1-v)) ≤
      ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (min (-Real.log (u*v)) (-Real.log ((1-u)*(1-v)))^2) := by
    have hd : Disjoint (Ioo (1-v) 1) (Ioo 0 (1-v)) :=
      Set.disjoint_left.2 fun x hx hx' => (hx.1.trans hx'.2).false
    refine le_trans (le_of_eq ?_) (lintegral_mono_set (union_subset
      (Ioo_subset_Ioo_left (hv' hv).1.le) (Ioo_subset_Ioo_right (hv' hv).2.le)))
    rw [lintegral_union measurableSet_Ioo hd, ← (tri_eq hv).2, ← (tri_eq (hv' hv)).2]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [small_eq ⟨(hv' hv).1.trans hu.1, hu.2⟩ hv hu.1]
    · have := flip_set (fun u => ENNReal.ofReal ((Real.log u + Real.log (1-v))^2)) 0 (1-v)
      rw [sub_zero] at this
      rw [← this]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1, hu.2.trans (hv' hv).2⟩
      have := small_eq (hv' hu1) (hv' hv) (by linarith [hu.2])
      rw [sub_sub_cancel, sub_sub_cancel] at this
      rw [← this, min_comm]
  have htm : Measurable tri := by unfold tri sym; fun_prop
  have h2 : ∫⁻ v in Ioo (0:ℝ) 1, ENNReal.ofReal (tri v) = ENNReal.ofReal (π^2/6 - 1) := by
    rw [unit_int (fun v hv => (tri_eq hv).1) tri_int.1, tri_int.2]
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioo h1)
  have h3 := flip_set (fun v => ENNReal.ofReal (tri v)) 0 1
  rw [sub_zero, sub_self, h2] at h3
  have h4 : 0 ≤ π^2/6 - 1 := by nlinarith [Real.pi_gt_three]
  rw [lintegral_add_left htm.ennreal_ofReal, h2, h3, ← ENNReal.ofReal_add h4 h4]
  congr 1; ring

end OracleCount.BrownianRange
