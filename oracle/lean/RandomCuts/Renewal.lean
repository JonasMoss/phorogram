import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # A renewal theorem for a step with a positive density

Let g be a density on (0,∞) that is positive there and has a finite mean, and let
H x = ∫ g(t) H(x-t) dt + z x for x ≥ 0, where H vanishes to the left of 0 and z is small at
infinity. Then H converges.

The integral of tail(t) H(x-t) over t > 0 has the derivative z, so it converges. Take points x where
H is close to its upper limit S. As the mean of H(x-t) under g is then close to S, H(x-t) itself is
close to S for most t, because g is positive. So the limit of the integral is S times the mean step.
The lower limit is the same. No continuity of H is needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts

/-- The chance of a step longer than t. -/
def tail (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioi t, g s

/-- A step with a positive density on (0,∞) and a finite mean. -/
structure Step (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  left : ∀ t ≤ 0, g t = 0
  pos : ∀ t > 0, 0 < g t
  int : Integrable g
  one : ∫ t, g t = 1
  mean : IntegrableOn (tail g) (Ioi 0)

variable {g h H : ℝ → ℝ}

namespace Step

theorem nonneg (hg : Step g) (t : ℝ) : 0 ≤ g t := by
  rcases le_or_gt t 0 with h | h
  · exact (hg.left t h).ge
  · exact (hg.pos t h).le

theorem tail_nonneg (hg : Step g) (t : ℝ) : 0 ≤ tail g t :=
  integral_nonneg fun s => hg.nonneg s

theorem tail_zero (hg : Step g) : tail g 0 = 1 := by
  rw [tail, ← hg.one]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hg.left t (not_lt.mp ht)

theorem tail_anti (hg : Step g) : Antitone (tail g) := fun _ _ hab =>
  setIntegral_mono_set hg.int.integrableOn (ae_of_all _ hg.nonneg)
    (ae_of_all _ fun _ hx => lt_of_le_of_lt hab hx)

theorem tail_meas (hg : Step g) : Measurable (tail g) := hg.tail_anti.measurable

theorem tail_pos (hg : Step g) {t : ℝ} (ht : 0 ≤ t) : 0 < tail g t := by
  rw [tail, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg.nonneg) hg.int.integrableOn]
  have : Function.support g ∩ Ioi t = Ioi t :=
    inter_eq_right.mpr fun s hs => (hg.pos s (ht.trans_lt hs)).ne'
  rw [this]; simp

/-- The mean step. -/
theorem mean_pos (hg : Step g) : 0 < ∫ t in Ioi 0, tail g t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg.tail_nonneg) hg.mean]
  have : Function.support (tail g) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun s hs => (hg.tail_pos (le_of_lt hs)).ne'
  rw [this]; simp

theorem prod_int (hg : Step g) (hh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) (x : ℝ) :
    Integrable fun t => g t * h (x-t) :=
  hg.int.mul_bdd (c := B) (hh.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => hB _)

theorem tail_int (hg : Step g) (hh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) (x : ℝ) :
    IntegrableOn (fun t => tail g t * h (x-t)) (Ioi 0) :=
  hg.mean.mul_bdd (c := B) (hh.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => hB _)

/-- The upper limit is the limit of the conserved integral over the mean step. -/
theorem upper (hg : Step g) (hh : Measurable h) {B I : ℝ} (hB : ∀ x, |h x| ≤ B)
    (h1 : Tendsto (fun x => h x - ∫ t, g t * h (x-t)) atTop (𝓝 0))
    (h2 : Tendsto (fun x => ∫ t in Ioi 0, tail g t * h (x-t)) atTop (𝓝 I)) :
    limsup h atTop * ∫ t in Ioi 0, tail g t = I := by
  set S := limsup h atTop
  have bu : IsBoundedUnder (· ≤ ·) atTop h :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => (abs_le.mp (hB x)).2)
  have bl : IsCoboundedUnder (· ≤ ·) atTop h := (isBoundedUnder_of_eventually_ge (a := -B)
    (Eventually.of_forall fun x => (abs_le.mp (hB x)).1)).isCoboundedUnder_le
  have up (e : ℝ) (he : 0 < e) : ∀ᶠ x in atTop, h x < S + e :=
    eventually_lt_of_limsup_lt (by linarith) bu
  have pick (n : ℕ) : ∃ x : ℝ, (n:ℝ) ≤ x ∧ |h x - S| ≤ 1/((n:ℝ)+1) := by
    have hn : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    obtain ⟨x, hx, h3, h4⟩ := ((frequently_lt_of_lt_limsup bl (show S - 1/((n:ℝ)+1) < S by linarith)).and_eventually
      ((up _ hn).and (eventually_ge_atTop (n:ℝ)))).exists
    exact ⟨x, h4, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose x hx1 hx2 using pick
  have xt : Tendsto x atTop atTop := tendsto_atTop_mono hx1 tendsto_natCast_atTop_atTop
  have hxS : Tendsto (fun n => h (x n)) atTop (𝓝 S) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hx2 tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) (t : ℝ) : ℝ := g t * (S - h (x n - t))
  have fi (n) : Integrable (f n) :=
    hg.prod_int (h := fun y => S - h y) (hh.const_sub S) (B := |S|+B)
      (fun y => (abs_sub _ _).trans (by gcongr; exact hB y)) (x n)
  have f0 : Tendsto (fun n => ∫ t, f n t) atTop (𝓝 0) := by
    have e (n) : ∫ t, f n t = (S - h (x n)) + (h (x n) - ∫ t, g t * h (x n-t)) := by
      have : ∀ t, f n t = g t * S - g t * h (x n - t) := fun t => mul_sub _ _ _
      simp only [this]
      rw [integral_sub (hg.int.mul_const S) (hg.prod_int hh hB _), integral_mul_const, hg.one]
      ring
    simp only [e]
    have := (tendsto_const_nhds (x := S)).sub hxS |>.add (h1.comp xt)
    simpa using this
  have fneg : Tendsto (fun n => ∫ t, max (-f n t) 0) atTop (𝓝 0) := by
    have fm (n) : Integrable fun t => max (-f n t) 0 := (fi n).neg.sup (integrable_zero _ _ _)
    have z : ∫ _ : ℝ, (0:ℝ) = 0 := integral_zero _ _
    refine (show Tendsto _ _ (𝓝 (∫ _ : ℝ, (0:ℝ))) from ?_).trans (by rw [z])
    refine tendsto_integral_of_dominated_convergence (fun t => g t * (|S|+B))
      (fun n => (fm n).aestronglyMeasurable)
      (hg.int.mul_const _) (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (mul_nonneg (hg.nonneg t) (add_nonneg (abs_nonneg S) ((abs_nonneg _).trans (hB 0))))
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg (hg.nonneg t)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr; exact hB _)) (hg.nonneg t)
    · rw [Metric.tendsto_atTop]
      intro e he
      have hgt : 0 < g t + 1 := by linarith [hg.nonneg t]
      have := (tendsto_atTop_add_const_right _ (-t) xt).eventually (up (e/(g t+1)) (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp this
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      refine max_lt ?_ he
      have h3 : h (x n - t) < S + e/(g t+1) := hN n hn
      have h4 : -f n t = g t * (h (x n - t) - S) := by simp only [f]; ring
      rw [h4]
      calc _ ≤ g t * (e/(g t+1)) := mul_le_mul_of_nonneg_left (by linarith) (hg.nonneg t)
        _ < (g t+1) * (e/(g t+1)) := by
          have : 0 < e/(g t+1) := by positivity
          nlinarith
        _ = e := by field_simp
  have fabs : Tendsto (fun n => ∫ t, |f n t|) atTop (𝓝 0) := by
    have e (n) : ∫ t, |f n t| = (∫ t, f n t) + 2 * ∫ t, max (-f n t) 0 := by
      have fm : Integrable fun t => max (-f n t) 0 := (fi n).neg.sup (integrable_zero _ _ _)
      rw [← integral_const_mul, ← integral_add (fi n) (fm.const_mul 2)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change |f n t| = f n t + 2 * max (-f n t) 0
      rcases le_total 0 (f n t) with h3 | h3
      · rw [abs_of_nonneg h3, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h3, max_eq_left (by linarith)]; ring
    simp only [e]
    simpa using f0.add (fneg.const_mul 2)
  have fL : Tendsto (fun n => eLpNorm (f n - fun _ => 0) 1 volume) atTop (𝓝 0) := by
    have e (n) : eLpNorm (f n - fun _ => 0) 1 volume = ENNReal.ofReal (∫ t, |f n t|) := by
      rw [show (f n - fun _ => (0:ℝ)) = f n from sub_zero _, eLpNorm_one_eq_lintegral_eNorm (fi n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (fi n)]
      rfl
    simp only [e]
    have := ENNReal.tendsto_ofReal fabs
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero fL).exists_seq_tendsto_ae
  have lim : Tendsto (fun k => ∫ t in Ioi 0, tail g t * h (x (ns k) - t)) atTop
      (𝓝 (∫ t in Ioi 0, tail g t * S)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => tail g t * B)
      (fun k => (hg.tail_int hh hB _).aestronglyMeasurable) (hg.mean.mul_const _)
      (fun k => ae_of_all _ fun t => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (hg.tail_nonneg t)]
      exact mul_le_mul_of_nonneg_left (hB _) (hg.tail_nonneg t)
    · filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with t h3 h4
      have h5 := (h3.const_mul (g t)⁻¹).const_sub S
      refine Tendsto.const_mul _ ?_
      simp only [mul_zero, sub_zero, f] at h5
      refine h5.congr fun k => ?_
      rw [inv_mul_cancel_left₀ (hg.pos t h4).ne']; ring
  rw [mul_comm, ← integral_mul_const]
  exact tendsto_nhds_unique lim ((h2.comp xt).comp hns.tendsto_atTop)

/-- A bounded solution converges. -/
theorem converge (hg : Step g) (hh : Measurable h) {B I : ℝ} (hB : ∀ x, |h x| ≤ B)
    (h1 : Tendsto (fun x => h x - ∫ t, g t * h (x-t)) atTop (𝓝 0))
    (h2 : Tendsto (fun x => ∫ t in Ioi 0, tail g t * h (x-t)) atTop (𝓝 I)) :
    Tendsto h atTop (𝓝 (I / ∫ t in Ioi 0, tail g t)) := by
  have bu : IsBoundedUnder (· ≤ ·) atTop h :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => (abs_le.mp (hB x)).2)
  have bn : IsBoundedUnder (· ≤ ·) atTop fun x => -h x := isBoundedUnder_of_eventually_le (a := B)
    (Eventually.of_forall fun x => by linarith [(abs_le.mp (hB x)).1])
  have a := hg.upper hh hB h1 h2
  have b := hg.upper (h := fun x => -h x) (I := -I) hh.neg (B := B)
    (fun x => by rw [abs_neg]; exact hB x)
    (by
      have := h1.neg
      rw [neg_zero] at this
      refine this.congr fun x => ?_
      simp only [mul_neg, integral_neg]; ring)
    (by simp only [mul_neg, integral_neg]; exact h2.neg)
  have hm := hg.mean_pos
  rw [← eq_div_iff hm.ne'] at a b
  rw [neg_div] at b
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => eventually_lt_of_limsup_lt (a.trans_lt hc) bu⟩
  filter_upwards [eventually_lt_of_limsup_lt (b.trans_lt (neg_lt_neg hc)) bn] with x hx
  exact neg_lt_neg_iff.mp hx

end Step
end OracleCount.RandomCuts
