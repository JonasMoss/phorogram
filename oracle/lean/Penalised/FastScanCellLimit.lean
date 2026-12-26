module
public import Penalised.FastScanCell
public import Penalised.FastScanMarkBound
public import Penalised.FastScanMarkMean
public import Penalised.FastScanCellScale
import Mathlib.Tactic

/-! Average the conditional probability at the Wiener minimum.
Even though the mark law depends on the cell length, its rescaled
version lives on one probability space. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCellLimit
open MeasureTheory ProbabilityTheory Filter Topology Set Real ScanBlocks
open ScanCell ScanRebuild ScanMarkScale ScanMarkBound ScanMarkTail OracleCount.Penalised.Local

def kernel (T L x o c B : ℝ) (p : Mark) :=
  (mass T L x o c B (stretch T p)).toReal

theorem kernel_meas (T L x o c B : ℝ) : Measurable (kernel T L x o c B) :=
  ((mass_meas ..).comp (stretch_meas T)).ennreal_toReal

theorem kernel_range (T L x o c B : ℝ) (p : Mark) :
    kernel T L x o c B p ∈ Icc 0 1 :=
  ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩

theorem kernel_eq {L T B : ℝ} (hL : 0 < L) (ht : 0 < T) (hb : 0 ≤ B)
    (x o c : ℝ) {p : Mark} (hp : p.2.2 ∈ Ioo 0 1) :
    kernel T L x o c B p =
      ScanCore.prob L x (o+T*p.2.2) c (L*(T*p.2.2)) (L*(T-T*p.2.2)) (ends L T p) B :=
  mass_eq hL hb (p := stretch T p)
    ⟨mul_nonneg ht.le hp.1.le,mul_le_of_le_one_right ht.le hp.2.le⟩ x o c

theorem prob_eq {T : ℝ} (ht : 0 < T) (L x o c B : ℝ) :
    (wiener.prod wiener).real (raw ht L x o c B) =
      ∫ p, kernel T L x o c B p ∂marks 1 0 := by
  rw [measureReal_def,raw_prob,unit_integral ht (mass_meas ..)]
  exact (integral_toReal ((mass_meas ..).comp (stretch_meas T)).aemeasurable
    (Eventually.of_forall fun p => measure_lt_top _ _)).symm


variable {L T B x o C : ℕ → ℝ} {c : ℝ}

theorem margin (hg : Tendsto (fun n => L n*T n) atTop atTop)
    (hd : Tendsto (fun n => B n/(L n*T n)) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => L n*(T n*t) - B n) atTop atTop := by
  have hp := half_pos ht
  refine tendsto_atTop_mono' _ ?_ (hg.atTop_mul_const hp)
  filter_upwards [hg.eventually (eventually_gt_atTop 0),hd.eventually (gt_mem_nhds hp)]
    with n hn hn'
  have hb := (div_lt_iff₀ hn).mp hn'
  linarith

theorem conditional_limit (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (ht : ∀ n, 0 < T n) (ho : ∀ n, 0 ≤ o n)
    (hg : Tendsto (fun n => L n*T n) atTop atTop)
    (hd : Tendsto (fun n => B n/(L n*T n)) atTop (𝓝 0))
    (hv : Tendsto (fun n => √(L n*T n)*√(8*x n)/B n) atTop (𝓝 0))
    (p : Mark) (hp : p.2.2 ∈ Ioo 0 1) :
    Tendsto (fun n => kernel (T n) (L n) (x n) (o n) (C n) (B n) p / rare (x n))
      atTop (𝓝 (16*cStar/c^2)) := by
  let z := fun n => o n + T n*p.2.2
  let S := fun n => L n*(T n*p.2.2)
  let R := fun n => L n*(T n-T n*p.2.2)
  let v := fun n => ends (L n) (T n) p
  have hz : ∀ᶠ n in atTop, S n ≤ L n * z n := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ho n)) hn.le
  have hv' : Tendsto (fun n => ‖v n‖ / B n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
    · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
      exact div_nonneg (norm_nonneg _) hn.le
    have he := tendsto_sqrt_atTop.comp (hx.const_mul_atTop (by norm_num : (0:ℝ) < 8))
    filter_upwards [hL.eventually (eventually_gt_atTop 0),hb.eventually (eventually_gt_atTop 0),
      he.eventually (eventually_ge_atTop (size p))] with n hn hn' he'
    unfold v
    rw [ScanMarkBound.norm_eq hn (ht n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' (sqrt_nonneg _)) hn'.le
  have h₁ : Tendsto (fun n => S n-B n) atTop atTop := margin hg hd hp.1
  have h₂ : Tendsto (fun n => R n-B n) atTop atTop := by
    simpa only [R,mul_sub,mul_one] using margin hg hd (sub_pos.mpr hp.2)
  have hi : ScanTrim.Interior L z S R v := ScanCore.interior_of_half hb hv' hz (by
    filter_upwards [h₁.eventually (eventually_ge_atTop 0),h₂.eventually (eventually_ge_atTop 0),
      hb.eventually (eventually_ge_atTop 0)] with n ha hd' he
    constructor <;> linarith)
  refine (ScanCore.full_limit hi hL hx hs hc hC hb (ScanCore.ends_small hb hv') h₁ h₂).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop 0)] with n hn hn'
  rw [kernel_eq hn (ht n) hn' _ _ _ hp]


theorem averaged_limit (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (ht : ∀ n, 0 < T n) (ho : ∀ n, 0 ≤ o n)
    (hg : Tendsto (fun n => L n*T n) atTop atTop)
    (hd : Tendsto (fun n => B n/(L n*T n)) atTop (𝓝 0))
    (hv : Tendsto (fun n => √(L n*T n)*√(8*x n)/B n) atTop (𝓝 0)) :
    Tendsto (fun n => (wiener.prod wiener).real
      (raw (ht n) (L n) (x n) (o n) (C n) (B n)) / rare (x n))
      atTop (𝓝 (16*cStar/c^2)) := by
  simp_rw [prob_eq]
  refine ScanMarkMean.average hx (by unfold cStar;positivity)
    (fun n => kernel_meas ..) (fun n p => kernel_range ..)
    (conditional_limit hL hx hs hc hC hb ht ho hg hd hv) ?_
  filter_upwards [ScanMarkBound.uniform hL hx hs hc hC hb ht ho hv,
    hL.eventually (eventually_gt_atTop 0),hb.eventually (eventually_ge_atTop 0)]
    with n hn hl hb' p hp hp'
  rw [kernel_eq hl (ht n) hb' _ _ _ hp]
  exact hn p hp hp'

open ScanCellScale ScanRadial

/-- The actual Brownian cell, integrated over all endpoint heights,
minimum levels and times. The second Wiener process is independent. -/
theorem price {p : ℕ → ℝ} {s a r : ℝ}
    (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop (𝓝 s))
    (ho : ∀ n, 0 ≤ o n) (ha : 0 < a) (hr : 0 < r) (h : a^2*r^3 = 6)
    (hC : Tendsto C atTop (𝓝 (2*a*r))) :
    Tendsto (fun n => L n * (wiener.prod wiener).real
      (raw (duration_pos (hl n)) (L n) (2*log (L n)+p n) (o n) (C n) (trim (L n))))
      atTop (𝓝 (rare s * (r/(3*√(2*π))))) := by
  obtain ⟨hx,hs⟩ := ScanPin.price_shift hL hp
  have he := averaged_limit hL hx hs (by positivity : 0 < 2*a*r) hC (trim_top hL)
    (fun n => duration_pos (hl n)) ho (scale_top hL) (trim_ratio hL) (endpoint_ratio hL hp)
  rw [← mark_coefficient ha hr h,both_sides (by positivity)]
  exact ScanPin.price_scale hL hp he

end OracleCount.Penalised.Extreme.Fast.ScanCellLimit
