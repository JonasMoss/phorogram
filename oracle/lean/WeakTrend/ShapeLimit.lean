module

public import WeakTrend.ShapeLoss
public import WeakTrend.GapLimit
public import WeakTrend.Main
import Mathlib.Tactic

/-! # The risk of the oracle for a general shape

For the densities 1 + b_n h with √n b_n → 0:

* `cross_mean`: the mean loss of the histogram that cuts where the two distribution functions agree
  is (D(h) + o(1)) b_n², with D(h) = `zeroLoss h`.
* `cross_oracle`: this histogram has the loss of the oracle up to o(b_n²) in mean.
* `shape_limit`: so the risk of the oracle is (D(h) + o(1)) b_n². -/

open MeasureTheory Set Finset Filter OracleCount.GeneralPilot
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {b : ℕ → ℝ} {K : ℝ} {h : ℝ → ℝ}

/-- The points s < t in (0,1). -/
def pairs : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

/-- The limit D(h): the mean of the variance of h on a random interval (s,t) of [0,1], where s, t-s
and 1-t have the density 1/(2π√(s(t-s)(1-t))). -/
def zeroLoss (h : ℝ → ℝ) : ℝ := ∫ p in pairs,
  spread h p.1 p.2/(p.2-p.1) * (1/(2*Real.pi*√(p.1*(p.2-p.1)*(1-p.2))))

/-- The variance of h on (s,t), written with primitives. -/
def vari (h : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ((∫ x in (0:ℝ)..t, h x^2) - (∫ x in (0:ℝ)..s, h x^2) -
    ((∫ x in (0:ℝ)..t, h x) - ∫ x in (0:ℝ)..s, h x)^2/(t-s))/(t-s)

theorem spread_prims (hh : Continuous h) {s t : ℝ} (hst : s < t) :
    spread h s t = (∫ x in (0:ℝ)..t, h x^2) - (∫ x in (0:ℝ)..s, h x^2) -
      ((∫ x in (0:ℝ)..t, h x) - ∫ x in (0:ℝ)..s, h x)^2/(t-s) := by
  have h2 : Continuous fun x => h x^2 := by fun_prop
  rw [spread_formula hh hst, intervalIntegral.integral_interval_sub_left
      (hh.intervalIntegrable 0 t) (hh.intervalIntegrable 0 s),
    intervalIntegral.integral_interval_sub_left
      (h2.intervalIntegrable 0 t) (h2.intervalIntegrable 0 s)]

theorem vari_eq (hh : Continuous h) {s t : ℝ} (hst : s < t) : vari h s t = spread h s t/(t-s) := by
  rw [vari, spread_prims hh hst]

theorem prim_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous fun t => ∫ x in (0:ℝ)..t, g x :=
  intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0

theorem vari_meas (hh : Continuous h) : Measurable fun p : ℝ × ℝ => vari h p.1 p.2 := by
  have h1 := (prim_cont hh).measurable
  have h2 := (prim_cont (hh.pow 2)).measurable
  unfold vari
  exact ((((h2.comp measurable_snd).sub (h2.comp measurable_fst)).sub
    ((((h1.comp measurable_snd).sub (h1.comp measurable_fst)).pow_const 2).div
      (measurable_snd.sub measurable_fst)))).div (measurable_snd.sub measurable_fst)

theorem spread_tendsto (hh : Continuous h) {s t : ℝ} (hst : s < t) {a c : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 s)) (hc : Tendsto c atTop (𝓝 t)) :
    Tendsto (fun n => spread h (a n) (c n)) atTop (𝓝 (spread h s t)) := by
  have h1 := prim_cont hh
  have h2 := prim_cont (hh.pow 2)
  rw [spread_prims hh hst]
  have h3 := (((h2.tendsto t).comp hc).sub ((h2.tendsto s).comp ha)).sub
    (((((h1.tendsto t).comp hc).sub ((h1.tendsto s).comp ha)).pow 2).div (hc.sub ha)
      (sub_pos.mpr hst).ne')
  refine h3.congr' ?_
  filter_upwards [ha.eventually_lt hc hst] with n hn
  exact (spread_prims hh hn).symm

theorem pairs_meas : MeasurableSet pairs :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

/-- From the two ends of an interval to its left end and its length. -/
theorem thirds_change {g : ℝ → ℝ → ℝ} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2) :
    ∫ p in pairs, g p.1 p.2 * (1/(2*Real.pi*√(p.1*(p.2-p.1)*(1-p.2)))) =
      ∫ p, thirds p * g p.1 (p.1+p.2) := by
  have h1 := (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ))
  have hf : AEStronglyMeasurable (pairs.indicator fun p =>
      g p.1 p.2 * (1/(2*Real.pi*√(p.1*(p.2-p.1)*(1-p.2)))))
      (Measure.map (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) (volume.prod volume)) :=
    ((hg.mul (by fun_prop)).indicator pairs_meas).aestronglyMeasurable
  have h2 := integral_map (μ := volume.prod volume) h1.measurable.aemeasurable hf
  rw [h1.map_eq, ← Measure.volume_eq_prod, integral_indicator pairs_meas] at h2
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [thirds, indicator, tri, pairs, Set.mem_ofPred_eq, lt_add_iff_pos_right,
    add_sub_cancel_left, sub_sub]
  split_ifs <;> ring

theorem zeroLoss_eq (hh : Continuous h) :
    zeroLoss h = ∫ p, thirds p * vari h p.1 (p.1+p.2) := by
  rw [← thirds_change (vari_meas hh), zeroLoss]
  exact setIntegral_congr_fun pairs_meas fun p hp => by simp only [vari_eq hh hp.2.1]

/-! ### The histogram that cuts where the distribution functions agree -/

theorem small_shape (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) (K : ℝ) :
    Tendsto (fun n => |b n| * K) atTop (𝓝 0) := by
  simpa using (weak_zero hb).mul_const K

/-- The mean loss of the histogram with cuts where the distribution functions agree. -/
def crossRisk (h : ℝ → ℝ) (b : ℝ) {n : ℕ} (hn : 0 < n) : ℝ :=
  ∫ X, histLoss (tilt h b) X (crossBins h b hn X) ∂sampleLaw (tilt h b) n

theorem cross_int (hh : Shape K h) {b : ℝ} (hb : |b| * K < 1) {n : ℕ} (hn : 0 < n) :
    Integrable (fun X => histLoss (tilt h b) X (crossBins h b hn X)) (sampleLaw (tilt h b) n) ∧
    crossRisk h b hn = b^2 * ∑ p ∈ spots n, gapN n p.2 p.1 *
      spread h (qt h b ((p.2:ℝ)/n)) (qt h b (((p.2+p.1:ℕ):ℝ)/n)) := by
  let g (i L : ℕ) : ℝ := spread h (qt h b ((i:ℝ)/n)) (qt h b (((i+L:ℕ):ℝ)/n))
  have e : (fun X => histLoss (tilt h b) X (crossBins h b hn X)) =ᵐ[sampleLaw (tilt h b) n]
      fun X => (fun l => b^2 * ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * g p.2 p.1) (ulst h b hn X) := by
    filter_upwards [h1_inside (tilt_h1 hh hb) n] with X hX
    rw [cross_loss hh hb hn hX, crossBins_sum hh hb hn]
  refine ⟨(integrable_ulst hh hb hn (fun l => b^2 * ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * g p.2 p.1)).congr
    e.symm, ?_⟩
  rw [crossRisk, integral_congr_ae e, mean_ulst hh hb hn
    (fun l => b^2 * ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * g p.2 p.1), tot_mul, mul_div_assoc, tot_gaps]

theorem qt_tendsto (hh : Shape K h) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {y : ℝ} (hy : y ∈ Set.Ioo (0:ℝ) 1) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 y)) :
    Tendsto (fun n => qt h (b n) (d n)) atTop (𝓝 y) := by
  have h4 : Tendsto (fun n => qt h (b n) (d n) - d n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (small_shape hb K)
    filter_upwards [hd.eventually (Ioo_mem_nhds hy.1 hy.2)] with n hn
    exact qt_near hh (Set.Ioo_subset_Icc_self hn)
  simpa using h4.add hd

theorem cross_mean (hh : Shape K h) (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => if hn : 0 < n then crossRisk h (b n) hn / b n ^ 2 else 0) atTop
      (𝓝 (zeroLoss h)) := by
  have hK := hh.nonneg
  have hs := small_shape hb K
  let ψ (n : ℕ) (s t : ℝ) : ℝ :=
    if |b n| * K ≤ 1/2 then spread h (qt h (b n) s) (qt h (b n) t)/(t-s) else 0
  have hev : ∀ᶠ n in atTop, |b n| * K ≤ 1/2 := hs.eventually_le_const (by norm_num)
  have key := gaps_tendsto (ψ := ψ) (ψ0 := vari h) (C := 2*K^2) (fun n s t h1 h2 h3 => by
      simp only [ψ]
      split_ifs with hc
      · have hb1 : |b n| * K < 1 := by linarith
        have ms : s ∈ Set.Icc (0:ℝ) 1 := ⟨h1, by linarith⟩
        have mt : t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, h3⟩
        have hq := qt_strict (b := b n) hh hb1 ms mt h2
        have hl := qt_len (b := b n) hh hb1 ms mt h2.le
        have qs := qt_mem (b := b n) hh ms
        have qt' := qt_mem (b := b n) hh mt
        have hts := sub_pos.mpr h2
        have a1 := spread_bound hh.cont hq fun x hx => hh.bound ⟨qs.1.trans hx.1, hx.2.trans qt'.2⟩
        rw [abs_of_nonneg (div_nonneg (spread_nonneg hq.le) hts.le), div_le_iff₀ hts]
        have a2 : 1/2*(qt h (b n) t - qt h (b n) s) ≤ t - s :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hq).le) hl
        nlinarith [mul_le_mul_of_nonneg_right a2 (sq_nonneg K)]
      · simp; positivity) (vari_meas hh.cont) (fun s t h1 h2 h3 a c ha hc => by
      rw [vari_eq hh.cont h2]
      refine ((spread_tendsto hh.cont h2 (qt_tendsto hh hb ⟨h1, h2.trans h3⟩ ha)
        (qt_tendsto hh hb ⟨h1.trans h2, h3⟩ hc)).div (hc.sub ha) (sub_pos.mpr h2).ne').congr' ?_
      filter_upwards [hev] with n hn
      simp only [ψ, hn, ite_true, Pi.div_apply])
  rw [← zeroLoss_eq hh.cont] at key
  refine key.congr' ?_
  filter_upwards [hev, eventually_gt_atTop 0] with n hn h1
  have hn0 : (0:ℝ) < n := by exact_mod_cast h1
  have hb2 := h0 n
  rw [dite_eq_left h1, (cross_int hh (by linarith) h1).2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb2)]
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_spots.mp hp
  have hL : (0:ℝ) < p.1 := by exact_mod_cast hp.1
  simp only [ψ, hn, ite_true]
  have e : ((p.2+p.1:ℕ):ℝ)/n - (p.2:ℝ)/n = (p.1:ℝ)/n := by push_cast; ring
  rw [e]; field_simp

/-! ### The oracle -/

/-- The bound for the number of cells in `oracle_ge`. -/
def lim (b K : ℝ) (n : ℕ) : ℕ := ⌈n*(|b| * K)⌉₊ + 1

theorem lim_le (b K : ℝ) (n : ℕ) : n*(|b| * K) + 1 ≤ lim b K n := by
  unfold lim; push_cast; linarith [Nat.le_ceil (n*(|b| * K))]

theorem lim_small (hK : 0 ≤ K) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (lim (b n) K n:ℝ)^2/n) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n : ℕ => 2*K^2*((n:ℝ) * b n ^ 2) + 8*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((weak_sq hb).const_mul (2*K^2)).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h3
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h4 : (lim (b n) K n:ℝ) ≤ n*(|b n| * K) + 2 := by
    unfold lim; push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ n*(|b n| * K) by positivity)]
  rw [div_le_iff₀ hn0]
  calc (lim (b n) K n:ℝ)^2 ≤ (n*(|b n| * K) + 2)^2 := by gcongr
    _ ≤ 2*(n*(|b n| * K))^2 + 8 := by nlinarith [sq_nonneg (n*(|b n| * K) - 2)]
    _ = _ := by rw [mul_pow, mul_pow, sq_abs]; field_simp

theorem slack_mean (hh : Shape K h) {b : ℝ} (hb : |b| * K < 1) {n : ℕ} (hn : 0 < n) (M : ℕ) :
    Integrable (slack h b K hn M) (sampleLaw (tilt h b) n) ∧
    ∫ X, slack h b K hn M X ∂sampleLaw (tilt h b) n =
      1/(1-|b| * K)^3 * (cubes n/(W n * (n:ℝ)^3)) -
        1/(1+|b| * K)^3 * (tot n n (nearGaps n M)/(W n * (n:ℝ)^3)) := by
  have i1 := (integrable_ulst hh hb hn (gapCubes n)).const_mul (1/((1-|b| * K)^3*(n:ℝ)^3))
  have i2 := (integrable_ulst hh hb hn (nearGaps n M)).const_mul (1/((1+|b| * K)^3*(n:ℝ)^3))
  refine ⟨i1.sub i2, ?_⟩
  unfold slack
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, mean_ulst hh hb hn,
    mean_ulst hh hb hn, tot_gapCubes]
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hW := (W_pos n).ne'
  have h1 : 1-|b| * K ≠ 0 := by linarith
  have h2 : 1+|b| * K ≠ 0 := by have : 0 ≤ |b| * K := mul_nonneg (abs_nonneg _) hh.nonneg
                                linarith
  field_simp

theorem slack_small (hh : Shape K h) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∫ X, slack h (b n) K hn (lim (b n) K n) X ∂sampleLaw (tilt h (b n)) n ≤ ε := by
  have hs := small_shape hb K
  have h1 : Tendsto (fun n => 1/(1-|b n| * K)^3 * (cubes n/(W n * (n:ℝ)^3)) -
      1/(1+|b n| * K)^3 * (1/5 - ε/2)) atTop (𝓝 (1/(1-0)^3 * (1/5) - 1/(1+0)^3 * (1/5 - ε/2))) :=
    ((tendsto_const_nhds.div ((hs.const_sub 1).pow 3) (by norm_num)).mul cubes_tendsto).sub
      ((tendsto_const_nhds.div ((hs.const_add 1).pow 3) (by norm_num)).mul_const _)
  have h2 : 1/(1-0)^3 * (1/5) - 1/(1+0)^3 * (1/5 - ε/2) < ε := by norm_num; linarith
  filter_upwards [h1.eventually_lt_const h2, nearGaps_lower (lim_small hh.nonneg hb) (half_pos hε),
    hs.eventually_lt_const one_pos] with n a1 a2 a3 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hW := W_pos n
  rw [(slack_mean hh a3 hn _).2]
  rw [← le_div_iff₀ (by positivity)] at a2
  have a4 : 0 ≤ |b n| * K := mul_nonneg (abs_nonneg _) hh.nonneg
  have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1/(1+|b n| * K)^3 by positivity)
  linarith

theorem cross_ge (hh : Shape K h) {b : ℝ} (hb : |b| * K < 1) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ X ∂sampleLaw (tilt h b) n,
      oracleLoss (tilt h b) X ≤ histLoss (tilt h b) X (crossBins h b hn X) ∧
      histLoss (tilt h b) X (crossBins h b hn X) - oracleLoss (tilt h b) X ≤
        b^2*(K^2/12) * slack h b K hn (lim b K n) X := by
  filter_upwards [h1_inside (tilt_h1 hh hb) n] with X hX
  have h1 := oracle_ge hh hb hn hX (lim_le b K n)
  have h2 := oracle_le hh hb hn hX
  rw [← cross_loss hh hb hn hX] at h2
  refine ⟨h2, ?_⟩
  rw [cross_loss hh hb hn hX]; linarith

/-- **The oracle cuts where the two distribution functions agree.** In mean the loss of the
histogram with these cuts differs from that of the oracle by o(b_n²). -/
theorem cross_oracle (hh : Shape K h) (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => if hn : 0 < n then (∫ X, |histLoss (tilt h (b n)) X
      (crossBins h (b n) hn X) - oracleLoss (tilt h (b n)) X| ∂sampleLaw (tilt h (b n)) n) / b n ^ 2
      else 0) atTop (𝓝 0) := by
  have hs := small_shape hb K
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ K^2/12*δ < ε :=
    ⟨ε/(K^2/12+1), by positivity, by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg K]⟩
  obtain ⟨N, hN⟩ := ((slack_small hh hb hδ).and (hs.eventually_lt_const one_pos)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, a2⟩ := hN n hn.le
  have hn0 : 0 < n := by omega
  have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
  rw [dite_eq_left hn0, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (integral_nonneg fun _ => abs_nonneg _) hb2.le), div_lt_iff₀ hb2]
  have h1 := integral_mono_of_nonneg (μ := sampleLaw (tilt h (b n)) n)
    (ae_of_all _ fun X => abs_nonneg (histLoss (tilt h (b n)) X
      (crossBins h (b n) hn0 X) - oracleLoss (tilt h (b n)) X))
    ((slack_mean hh a2 hn0 (lim (b n) K n)).1.const_mul (b n ^ 2*(K^2/12))) (by
      filter_upwards [cross_ge hh a2 hn0] with X hX
      rw [abs_of_nonneg (sub_nonneg.mpr hX.1)]; exact hX.2)
  rw [integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (a1 hn0) (show 0 ≤ b n ^ 2*(K^2/12) by positivity)
  have h3 := mul_lt_mul_of_pos_left hδ1 hb2
  linarith

/-- **The risk of the oracle for a general shape.** -/
theorem shape_limit (hh : Shape K h) (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n => oracleRisk (tilt h (b n)) n / b n ^ 2) atTop (𝓝 (zeroLoss h)) := by
  have h1 := (cross_mean hh h0 hb).sub (cross_oracle hh h0 hb)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [(small_shape hb K).eventually_lt_const one_pos, eventually_gt_atTop 0] with n a hn
  obtain ⟨C, _, hC⟩ := oracle_risk (tilt_h1 hh a)
  rw [dite_eq_left hn, dite_eq_left hn, ← sub_div]
  congr 1
  have e : ∫ X, |histLoss (tilt h (b n)) X (crossBins h (b n) hn X) - oracleLoss (tilt h (b n)) X|
      ∂sampleLaw (tilt h (b n)) n = crossRisk h (b n) hn - oracleRisk (tilt h (b n)) n := by
    rw [crossRisk, oracleRisk, ← integral_sub (cross_int hh a hn).1 (hC n hn).1]
    refine integral_congr_ae ?_
    filter_upwards [cross_ge hh a hn] with X hX
    exact abs_of_nonneg (sub_nonneg.mpr hX.1)
  rw [e]; ring

end OracleCount.WeakTrend
