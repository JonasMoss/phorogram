module

public import RegularSecond.Aggregate.PhaseCompetitor
public import RegularSecond.Aggregate.PhaseCost

/-! # Integrating regret above a fixed multiple of the fluctuation scale -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f f' v : ℝ → ℝ} {C : ℝ}

namespace Excess

def power (n : ℕ) := (n:ℝ)^(-(1/2000):ℝ)

theorem scales (hf : LineH1 univ f f') :
    ∃ a > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      unitRate n = a * fluctuation f' n ∧
      1 / (n:ℝ) ≤ power n * fluctuation f' n ∧
      decay n * lineScale f f' n ≤ power n * fluctuation f' n := by
  have ha : 0 < slopeEnergy (LineSpline.pr f') := by
    rw [LineSpline.pr_energy]; exact hf.slope_pos domain
  have hq := hf.sq_pos
  refine ⟨(√((slopeEnergy (LineSpline.pr f')/6)^(1/3:ℝ)))⁻¹,by positivity,?_⟩
  filter_upwards [hf.scale_facts domain 1,hf.count_power domain (by norm_num : (0:ℝ) < 1/2),
    eventually_log_le (1/2) (by norm_num : (0:ℝ) < 1/2000)
      (by positivity : 0 < (√(∫ x, f x ^ 2))⁻¹),near_menu ha,ceil_facts ha,menu_le]
    with n ⟨hn,hM,_,_,_⟩ hp hl hm hc hu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : 0 < lineCount f' n := by linarith
  have hmn : lineCount f' n ≤ n := by
    have h := hu _ (hm _ hc.1)
    rw [pr_count] at h
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  refine ⟨by rw [unitRate,Spline.five_sixths ha hn,pr_count]; rfl,?_,?_⟩
  · have hh : (√(lineCount f' n))⁻¹ ≤ power n := by
      rw [sqrt_eq_rpow,← rpow_neg hM0.le]
      exact hp.trans (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    rw [fluctuation,← mul_div_assoc,div_le_div_iff_of_pos_right hn']
    simpa using (inv_le_iff_one_le_mul₀ (sqrt_pos.mpr hM0)).mp hh
  · rw [← sqrt_eq_rpow] at hl
    have ht := (le_inv_mul_iff₀ (by positivity : 0 < √(∫ x, f x ^ 2))).mp
      ((sqrt_le_sqrt (log_le_log hM0 hmn)).trans hl)
    have he : decay n * (n:ℝ)^(1/2000:ℝ) = power n := by
      rw [decay,power,← rpow_add hn']; norm_num
    rw [lineScale,sqrt_mul hM0.le,fluctuation,← he]
    calc _ = decay n * (√(∫ x, f x ^ 2) * √(log (lineCount f' n))) *
              (√(lineCount f' n) / n) := by ring
         _ ≤ _ := by unfold decay; gcongr

/-- A pathwise upper bound with a polynomially small mean. -/
theorem envelope (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ W : (Fin n → ℝ) → ℝ, Integrable W (sampleLaw f n) ∧
      (∫ X, W X ∂sampleLaw f n) ≤ K * power n * fluctuation f' n ∧
      ∀ᵐ X ∂sampleLaw f n,
        max (selected f X - bestLoss eightGrids f X - A * fluctuation f' n) 0 ≤ W X := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  obtain ⟨A,hA,Y,hy,hY⟩ := frozen_cost D
  obtain ⟨L,hL,hcurv⟩ := Origins.curvature_for edge hf hs D hv edge_zero eight_covers
  obtain ⟨J,hJ,hcomp⟩ := comparator hf
  obtain ⟨a,ha,hsc⟩ := scales hf
  refine ⟨2*A*a,by positivity,5*J+6+4*L,by positivity,?_⟩
  filter_upwards [hY,hcurv,hcomp,hsc,Anchored.small D hy one_pos,
    (eight_phase_discrete hf hs).1.eventually_le_const one_pos,
    Origins.selected_integrable edge hf,Origins.pick_spec edge,menu_pos,hf.scale_facts domain 1]
    with n hy' hc hz ⟨he,hj,hl⟩ ⟨iy,my⟩ hr hi hpick hm ⟨hn,_,_,_,hg⟩
  obtain ⟨Z,iz,mz,hz0,hz⟩ := hz
  obtain ⟨B,ib,mb,hb⟩ := hc
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ decay n := by unfold decay; positivity
  have hd1 : decay n ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  let R := fun X : Fin n → ℝ => selected f X - bestLoss eightGrids f X
  have ir : Integrable R (sampleLaw f n) := hi.sub (eight_integrable hf n)
  let U := fun X => 4*R X + 4*B X + 2*Y ⟨n,X⟩
  have iu : Integrable U (sampleLaw f n) :=
    ((ir.const_mul 4).add (ib.const_mul 4)).add (iy.const_mul 2)
  refine ⟨fun X => 5*Z X + decay n * U X,(iz.const_mul 5).add (iu.const_mul _),?_,?_⟩
  · have mr : ∫ X, R X ∂sampleLaw f n ≤ lineScale f f' n := (div_le_one hg).mp hr
    rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv] at mb my
    have mu : ∫ X, U X ∂sampleLaw f n ≤ (6+4*L)*lineScale f f' n := by
      unfold U
      erw [integral_add ((ir.const_mul 4).add (ib.const_mul 4)) (iy.const_mul 2),
        integral_add (ir.const_mul 4) (ib.const_mul 4),integral_const_mul,
        integral_const_mul,integral_const_mul]
      linarith only [mr,my,mb]
    rw [integral_add (iz.const_mul 5) (iu.const_mul _),integral_const_mul,integral_const_mul]
    rw [show J / n = J * (1 / n) by ring] at mz
    linarith only [mz,mul_le_mul_of_nonneg_left hj hJ.le,mul_le_mul_of_nonneg_left mu hd,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 6+4*L by positivity)]
  filter_upwards [hy',hb] with X hx hB
  obtain ⟨j,hj,q,hq⟩ := hz X
  obtain ⟨hw,hmin⟩ := hpick X
  let p := phase (pick X) X
  obtain ⟨b,hb,hcmp⟩ := Origins.compare_grids edge hf.sq hn X (hm _ hw) (hm _ hj) p q (hmin j hj q).1
  obtain ⟨t,ht⟩ := hx b hb
  have hbj := hB j hj q
  have hbp := hB _ hw p
  have hgj := gap_nonneg D.energy_pos hn (show (0:ℝ) < j by exact_mod_cast hm _ hj)
  have hgp := gap_nonneg D.energy_pos hn (show (0:ℝ) < pick X by exact_mod_cast hm _ hw)
  have hu := mul_le_mul_of_nonneg_left hbj hd
  have hv' := mul_le_mul_of_nonneg_left hbp hd
  have hz' := mul_le_mul_of_nonneg_left hq hd
  have hz1 := mul_le_mul_of_nonneg_right hd1 (hz0 X)
  have htj := (abs_le.mp (ht j hj q)).2
  have htp := (abs_le.mp (ht _ hw p)).1
  rw [he] at htj htp
  unfold U R selected Origins.selected
  rw [show Origins.phase edge (Origins.pick edge X) X = p from rfl]
  apply max_le
  · linarith only [htj,htp,hcmp,hq,hu,hv',hz',hz1]
  · linarith only [hu,hv',hz',hz1,hz0 X,mul_nonneg hd hgj,mul_nonneg hd hgp,
      mul_nonneg hd (hy.1 ⟨n,X⟩)]

end Excess

/-- The part of the regret above A fluctuation scales has polynomially
small expectation in those units. -/
theorem excess_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (∫ X, max (selected f X - bestLoss eightGrids f X - A * fluctuation f' n) 0
        ∂sampleLaw f n) ≤ K * (n:ℝ)^(-(1/2000):ℝ) * fluctuation f' n := by
  obtain ⟨A,hA,K,hK,h⟩ := Excess.envelope hf hs
  refine ⟨A,hA,K,hK,?_⟩
  filter_upwards [h,Origins.selected_integrable edge hf] with n ⟨W,hi,hw,hu⟩ hsel
  have := (hf.weak domain).isProbability_sample n
  refine (integral_mono_ae ?_ hi hu).trans hw
  exact ((hsel.sub (eight_integrable hf n)).sub (integrable_const _)).sup (integrable_const _)

/-- The fine comparison directly controls loss. The logarithmic factor
needed to resolve near ties drops out of the mean bound. -/
theorem mean_regret_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) / fluctuation f' n ≤
      K * ((n:ℝ)^(-α) + spreadRadius f f' n) := by
  obtain ⟨A,hA,K,hK,h⟩ := Excess.envelope hf hs
  obtain ⟨L,hL,β,hβ,hp⟩ := pilot_polynomial hf hs
  obtain ⟨a,ha,hsc⟩ := Excess.scales hf
  obtain ⟨v,C,D,_⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  let α := min β (1/2000)
  refine ⟨α,by unfold α; positivity,(2+L)*a+A+K,by positivity,?_⟩
  filter_upwards [h,hp,hsc,accurate_le hf,Origins.selected_integrable edge hf,hf.scale_facts domain 1,
    radius_le (f' := f') D] with n ⟨W,hi,hw,hu⟩ hp ⟨he,_,_⟩ hacc hsel ⟨hn,hM,_,_,_⟩ hr
  have := (hf.weak domain).isProbability_sample n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let s := fluctuation f' n
  have hs0 : 0 < s := div_pos (sqrt_pos.mpr (by linarith)) hn0
  let t := scoreBound f f' n L
  have ht : 0 ≤ t := by have := hr.1; unfold t scoreBound; positivity
  let F := {X : Fin n → ℝ | ¬ accurate f t X}
  let E := toMeasurable (sampleLaw f n) F
  have hm : MeasurableSet E := measurableSet_toMeasurable _ _
  have ie := (integrable_const (μ := sampleLaw f n) (A*s)).indicator hm
  have it := integrable_const (μ := sampleLaw f n) t
  have hb : (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) ≤
      t + (A * (sampleLaw f n).real F + K * Excess.power n)*s := by
    refine (integral_mono_ae (hsel.sub (eight_integrable hf n)) (it.add (ie.add hi)) ?_).trans ?_
    · filter_upwards [hu] with X hx
      change selected f X - bestLoss eightGrids f X ≤ t + (E.indicator (fun _ => A*s) X + W X)
      by_cases he : X ∈ E
      · rw [indicator_of_mem he]
        exact (sub_le_iff_le_add'.mp ((le_max_left _ _).trans hx)).trans (le_add_of_nonneg_left ht)
      · rw [indicator_of_notMem he,zero_add]
        have hgood : accurate f t X := by
          by_contra hn
          exact he (subset_toMeasurable (sampleLaw f n) F hn)
        exact (hacc X t hgood).trans (le_add_of_nonneg_right ((le_max_right _ _).trans hx))
    · simp only [Pi.add_apply]
      erw [integral_add it (ie.add hi),integral_add ie hi,integral_const,probReal_univ,one_smul,
        integral_indicator hm,setIntegral_const,smul_eq_mul,
        show (sampleLaw f n).real E = (sampleLaw f n).real F by
          unfold E Measure.real; rw [measure_toMeasurable]]
      change ∫ X, W X ∂sampleLaw f n ≤ K * Excess.power n * s at hw
      linarith only [hw]
  let r := (n:ℝ)^(-α) + spreadRadius f f' n
  have hpr : (sampleLaw f n).real F ≤ r :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hp).trans
      ((rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))).trans
        (le_add_of_nonneg_right hr.1))
  have hk : Excess.power n ≤ r :=
    (rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right β (1/2000)))).trans
      (le_add_of_nonneg_right hr.1)
  have htr : t ≤ (2+L)*a*r*s := by
    have h1 : (n:ℝ)^(-(1/200):ℝ) ≤ r :=
      (rpow_le_rpow_of_exponent_le hn1 (by norm_num : -(1/200:ℝ) ≤ -(1/2000))).trans hk
    have h2 : spreadRadius f f' n ≤ r := le_add_of_nonneg_left (by positivity)
    unfold t scoreBound
    rw [neg_add,rpow_add hn0]
    change (n:ℝ)^(-(5/6):ℝ) = a*s at he
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ a*s by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ L*a*s by positivity)]
  refine (div_le_iff₀ hs0).mpr (hb.trans ?_)
  change _ ≤ ((2+L)*a+A+K)*r*s
  linarith only [htr,mul_le_mul_of_nonneg_left hpr (show 0 ≤ A*s by positivity),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ K*s by positivity)]

/-- No tail moment is needed for little-o mean regret on the fluctuation scale. -/
theorem mean_regret_small (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    Tendsto (fun n => (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) /
      fluctuation f' n) atTop (𝓝 0) := by
  obtain ⟨α,hα,K,hK,h⟩ := mean_regret_rate hf hs
  obtain ⟨v,C,D,_⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  have hr : Tendsto (spreadRadius f f') atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [radius_le (f' := f') D] with n hn using hb.trans_le hn.1
    · intro b hb
      filter_upwards [radius_small hf D (half_pos hb)] with n hn using hn.trans_lt (half_lt_self hb)
  have ht := (((tendsto_rpow_neg_atTop hα).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add hr).const_mul K
  rw [zero_add,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ h
  filter_upwards [Origins.selected_ge edge eight_covers f] with n hn
  exact div_nonneg (integral_nonneg hn) (by unfold fluctuation; positivity)

/-- The joint paper rate for the frozen empirical selector on the line.
The benchmark includes every positive count and all eight phases.
Ties are counted as recovery failures. -/
theorem joint_recovery_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ¬ Recovers f X} +
        (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) / fluctuation f' n ≤
      K * ((n:ℝ)^(-α) + spreadRadius f f' n * √(log n)) := by
  obtain ⟨α,hα,K,hK,h⟩ := recovery_rate hf hs
  obtain ⟨β,hβ,L,hL,g⟩ := mean_regret_rate hf hs
  obtain ⟨v,C,D,_⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  refine ⟨min α β,by positivity,K+L,by positivity,?_⟩
  filter_upwards [h,g,radius_le (f' := f') D,Noise.menu_facts,eventually_ge_atTop 1]
    with n hp hg hr hm hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [add_mul]
  exact add_le_add (hp.trans (mul_le_mul_of_nonneg_left (add_le_add
    (rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))) le_rfl) hK.le))
    (hg.trans (mul_le_mul_of_nonneg_left (add_le_add
      (rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _)))
      (le_mul_of_one_le_right hr.1 (one_le_sqrt.mpr (by linarith [hm.1])))) hL.le))

end OracleCount.RegularSecond.Aggregate.Phases
