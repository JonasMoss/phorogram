module
public import HistogramAIC.PowerBound
public import HistogramAIC.Window
public import Penalised.Secant
import Mathlib.Tactic

/-! # A loss of power r gives the factor 2r

Let V be two-sided Brownian motion, V(0) = 0, and let r > 1/2. The mean of max V(u) - a|u|^r is
a^(-1/(2r-1)) times its value at a = 1, by Brownian scaling. If T maximizes V(u) - |u|^r, then
E V(T) = 2r E|T|^r. Here |T|^r is the extra loss and V(T) is the whole optimism. For r = 2 the
factor is four. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised.Local Penalised.Extreme.Fast.ScanRescale

/-- The path minus the price a|u|^r at the point u. -/
def gainAt (r a : ℝ) (p : Pair) (u : ℝ) : ℝ := W p u - W p 0 - a * |u|^r

/-- Its largest value over the real line. -/
def gainMax (r a : ℝ) (p : Pair) : ℝ := ⨆ u, gainAt r a p u

/-- M(a): the mean of the largest value. -/
def meanMax (r a : ℝ) : ℝ := ∫ p, gainMax r a p ∂law

variable {r a : ℝ}

/-! ### Scaling -/

/-- Brownian scaling of both halves. -/
def scaleBoth (L : ℝ) : Pair → Pair := Prod.map (scale L) (scale L)

theorem scaleBoth_law {L : ℝ} (hL : 0 < L) : MeasurePreserving (scaleBoth L) law law :=
  (scale_law hL).prod (scale_law hL)

theorem W_scale {L : ℝ} (hL : 0 < L) (p : Pair) (u : ℝ) :
    W (scaleBoth L p) (L*u) - W (scaleBoth L p) 0 = √L * (W p u - W p 0) := by
  have e0 (v : ℝ) : max (max (L*v) 0) 0 / L = max v 0 := by
    have h : max (L*v) 0 = L * max v 0 := by rw [mul_max_of_nonneg _ _ hL.le, mul_zero]
    rw [max_eq_left (le_max_right _ _), h, mul_div_cancel_left₀ _ hL.ne']
  have e1 := e0 u
  have e2 : max (max (-(L*u)) 0) 0 / L = max (-u) 0 := by rw [← mul_neg]; exact e0 (-u)
  simp only [W, scaleBoth, Prod.map, scale, ContinuousMap.coe_mk, e1, e2, neg_zero, max_self, zero_div]
  ring

theorem gainMax_scale {L : ℝ} (hL : 0 < L) (r a : ℝ) (p : Pair) :
    gainMax r a (scaleBoth L p) = √L * gainMax r (a * L^(r-1/2)) p := by
  unfold gainMax
  rw [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg L),
    ← (Equiv.mulLeft₀ L hL.ne').iSup_comp (g := gainAt r a (scaleBoth L p))]
  refine iSup_congr fun u => ?_
  have e : √L * L^(r-1/2) = L^r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]; congr 1; ring
  change gainAt r a (scaleBoth L p) (L*u) = _
  rw [gainAt, gainAt, W_scale hL, abs_mul, abs_of_pos hL, Real.mul_rpow hL.le (abs_nonneg u), ← e]
  ring

theorem gainAt_cont (hr : 0 < r) (a : ℝ) (p : Pair) : Continuous (gainAt r a p) :=
  ((W_cont p).sub continuous_const).sub
    (continuous_const.mul (continuous_abs.rpow_const fun _ => .inr hr.le))

theorem W_eval_meas (u : ℝ) : Measurable fun p => W p u :=
  ((ContinuousMap.measurable_eval _).comp measurable_fst).add
    ((ContinuousMap.measurable_eval _).comp measurable_snd)

theorem gainAt_meas (r a u : ℝ) : Measurable fun p => gainAt r a p u :=
  ((W_eval_meas u).sub (W_eval_meas 0)).sub_const _

theorem gainMax_rat (hr : 0 < r) (a : ℝ) (p : Pair) :
    ⨆ s : range ((↑) : ℚ → ℝ), gainAt r a p s = gainMax r a p :=
  Rat.denseRange_cast.ciSup' (gainAt_cont hr a p)

theorem gainMax_meas (hr : 0 < r) (a : ℝ) : Measurable (gainMax r a) := by
  have : Countable (range ((↑) : ℚ → ℝ)) := (countable_range _).to_subtype
  simp_rw [funext fun p => (gainMax_rat hr a p).symm]
  exact Measurable.iSup fun s => gainAt_meas r a s

/-- **Scaling**: M(a) = a^(-1/(2r-1)) M(1). -/
theorem meanMax_scale (ha : 0 < a) (hr : 1/2 < r) :
    meanMax r a = a^(-1/(2*r-1)) * meanMax r 1 := by
  set L := a^(-1/(r-1/2)) with hLdef
  have hL : 0 < L := by positivity
  have h0 : r - 1/2 ≠ 0 := by linarith
  have e1 : a * L^(r-1/2) = 1 := by
    rw [hLdef, ← Real.rpow_mul ha.le, div_mul_cancel₀ _ h0, Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']
  have e2 : √L = a^(-1/(2*r-1)) := by
    rw [hLdef, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
    congr 1
    have : 2*r-1 ≠ 0 := by linarith
    field_simp
  have h := integral_map (μ := law) (scaleBoth_law hL).measurable.aemeasurable (f := gainMax r a)
    (gainMax_meas (by linarith) a).aestronglyMeasurable
  rw [(scaleBoth_law hL).map_eq] at h
  rw [meanMax, h]
  simp_rw [gainMax_scale hL, e1]
  rw [integral_const_mul, e2, meanMax]

/-! ### The maximum is finite, integrable and not zero -/

theorem gain_finite (ha : 0 < a) (hr : 1/2 < r) :
    ∀ᵐ p ∂law, BddAbove (range (gainAt r a p)) ∧ 0 ≤ gainMax r a p := by
  obtain ⟨E, -, hE⟩ := power_bound ha hr
  filter_upwards [hE] with p hp
  have hb : BddAbove (range (gainAt r a p)) := ⟨E p, by
    rintro _ ⟨u, rfl⟩
    unfold gainAt; linarith [(abs_le.mp (hp u)).2]⟩
  refine ⟨hb, ?_⟩
  have h0 : gainAt r a p 0 = 0 := by simp [gainAt, Real.zero_rpow (by linarith : r ≠ 0)]
  exact h0.symm.trans_le (le_ciSup hb 0)

theorem gainMax_int (ha : 0 < a) (hr : 1/2 < r) : Integrable (gainMax r a) law := by
  obtain ⟨E, hi, hE⟩ := power_bound ha hr
  refine hi.mono' (gainMax_meas (by linarith) a).aestronglyMeasurable ?_
  filter_upwards [hE, gain_finite ha hr] with p hp h0
  rw [Real.norm_of_nonneg h0.2]
  exact ciSup_le fun u => by unfold gainAt; linarith [(abs_le.mp (hp u)).2]

theorem meanMax_pos (hr : 1/2 < r) : 0 < meanMax r 1 := by
  have hf := gain_finite zero_lt_one hr
  have h0 : 0 ≤ᵐ[law] gainMax r 1 := hf.mono fun _ h => h.2
  refine (integral_nonneg_of_ae h0).lt_of_ne fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 (gainMax_int zero_lt_one hr)).mp he.symm
  have h : HasLaw (fun p : Pair => p.1 1 - p.1 0) (gaussianReal 0 1) law := by
    have hj := (wiener_brownian.toIsPreBrownianReal.hasLaw_sub 1 0).comp
      (measurePreserving_fst (μ := wiener) (ν := wiener)).hasLaw
    simpa [Function.comp_def, Pi.sub_def] using hj
  have hb : ∀ᵐ x ∂gaussianReal 0 1, x ≤ 1 := by
    apply (h.ae_iff (p := fun x => x ≤ 1) (by fun_prop)).mp
    filter_upwards [hf, hz] with p hp hy
    have hh := (le_ciSup hp.1 1).trans_eq hy
    norm_num [gainAt, W] at hh
    linarith
  have hv : ∀ᵐ x : ℝ, x ≤ 1 := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hb
  rw [ae_iff] at hv
  simp only [not_le] at hv
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) nonempty_Ioi).ne' hv

/-! ### The factor -/

/-- T maximizes V(u) - |u|^r up to ε, and depends measurably on the path. -/
structure NearMax (r ε : ℝ) (T : Pair → ℝ) : Prop where
  meas : Measurable T
  near : ∀ᵐ p ∂law, gainMax r 1 p ≤ gainAt r 1 p (T p) + ε

/-- A near maximizer exists for every ε > 0. -/
theorem exists_nearMax (hr : 1/2 < r) {ε : ℝ} (hε : 0 < ε) : ∃ T, NearMax r ε T := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let P (p : Pair) (i : ℕ) : Prop := gainMax r 1 p ≤ gainAt r 1 p (e i) + ε ∨ ¬ ∃ j,
    gainMax r 1 p ≤ gainAt r 1 p (e j) + ε
  have hex (p : Pair) : ∃ i, P p i := by
    by_cases h : ∃ j, gainMax r 1 p ≤ gainAt r 1 p (e j) + ε
    · exact h.imp fun _ => .inl
    · exact ⟨0, .inr h⟩
  have hm (i : ℕ) : MeasurableSet {p | gainMax r 1 p ≤ gainAt r 1 p (e i) + ε} :=
    measurableSet_le (gainMax_meas (by linarith) 1) ((gainAt_meas r 1 _).add_const _)
  have hP (i : ℕ) : MeasurableSet {p | P p i} := by
    have h1 : {p | P p i} = {p | gainMax r 1 p ≤ gainAt r 1 p (e i) + ε} ∪
        (⋃ j, {p | gainMax r 1 p ≤ gainAt r 1 p (e j) + ε})ᶜ := by ext p; simp [P]
    rw [h1]
    exact (hm i).union (MeasurableSet.iUnion hm).compl
  refine ⟨fun p => (e (Nat.find (hex p)) : ℝ),
    (measurable_from_nat (f := fun i => ((e i : ℚ) : ℝ))).comp (measurable_find hex hP), ?_⟩
  filter_upwards [gain_finite zero_lt_one hr] with p hp
  rcases Nat.find_spec (hex p) with h | h
  · exact h
  · have : Nonempty (range ((↑) : ℚ → ℝ)) := ⟨⟨_, 0, rfl⟩⟩
    have h1 := gainMax_rat (by linarith : 0 < r) 1 p
    obtain ⟨⟨_, q, rfl⟩, hq⟩ := exists_lt_of_lt_ciSup
      (show gainMax r 1 p - ε < ⨆ s : range ((↑) : ℚ → ℝ), gainAt r 1 p s by rw [h1]; linarith)
    obtain ⟨j, rfl⟩ := he q
    exact (h ⟨j, by dsimp only at hq; linarith⟩).elim

/-- For q ≥ -1/2 a near maximizer is a trial point in the problem with price 1 + q. -/
theorem NearMax.trial {ε : ℝ} {T : Pair → ℝ} (h : NearMax r ε T) (hr : 1/2 < r) {q : ℝ}
    (hq : -1/2 ≤ q) : ∀ᵐ p ∂law, gainMax r 1 p - ε - q * |T p|^r ≤ gainMax r (1+q) p := by
  filter_upwards [h.near, gain_finite (by linarith : 0 < 1+q) hr] with p h1 h2
  have h3 : gainAt r (1+q) p (T p) ≤ gainMax r (1+q) p := le_ciSup h2.1 (T p)
  rw [gainAt] at h1 h3
  linarith

theorem NearMax.pow_int {ε : ℝ} {T : Pair → ℝ} (h : NearMax r ε T) (hr : 1/2 < r) :
    Integrable (fun p => |T p|^r) law := by
  refine (((gainMax_int (by norm_num : (0:ℝ) < 1 + -1/2) hr).add (integrable_const |ε|)).const_mul 2).mono'
    ((h.meas.norm.pow_const r).aestronglyMeasurable) ?_
  filter_upwards [h.trial hr (q := -1/2) le_rfl, gain_finite zero_lt_one hr] with p h1 h2
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  linarith [h2.2, le_abs_self ε]

/-- **The factor is 2r.** Let T n maximize V(u) - |u|^r up to a tolerance tending to zero. The mean
of |T n|^r tends to M(1)/(2r-1), and the mean of V(T n) is asymptotically 2r times as large. -/
theorem power_factor (hr : 1/2 < r) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {T : ℕ → Pair → ℝ}
    (hT : ∀ n, NearMax r (ε n) (T n)) :
    Tendsto (fun n => ∫ p, |T n p|^r ∂law) atTop (𝓝 (meanMax r 1 / (2*r-1))) ∧
    Tendsto (fun n => (∫ p, (W p (T n p) - W p 0) ∂law) / ∫ p, |T n p|^r ∂law) atTop (𝓝 (2*r)) := by
  have hr1 : 0 < 2*r-1 := by linarith
  have hM := meanMax_pos hr
  have hA : Tendsto (fun n => ∫ p, |T n p|^r ∂law) atTop (𝓝 (meanMax r 1 / (2*r-1))) := by
    have hd : HasDerivAt (fun q : ℝ => -((1+q)^(-1/(2*r-1)) * meanMax r 1))
        (meanMax r 1 / (2*r-1)) 0 := by
      have h := ((((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const (p := -1/(2*r-1))
        (.inl (by norm_num))).mul_const (meanMax r 1)).fun_neg
      convert h using 1
      simp; ring
    refine Penalised.Local.secant_limit (F := fun _ q => -((1+q)^(-1/(2*r-1)) * meanMax r 1))
      (d := ε) (fun q _ => tendsto_const_nhds) hd hε fun n q hq => ?_
    have hq1 := (abs_le.mp hq).1
    have h1 := integral_mono_ae (((gainMax_int zero_lt_one hr).sub (integrable_const (ε n))).sub
      (((hT n).pow_int hr).const_mul q)) (gainMax_int (by linarith : 0 < 1+q) hr)
      ((hT n).trial hr (by linarith))
    rw [integral_sub' ((gainMax_int zero_lt_one hr).sub (integrable_const _))
      (((hT n).pow_int hr).const_mul q), integral_sub' (gainMax_int zero_lt_one hr)
      (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul] at h1
    have h3 : meanMax r 1 - ε n - q * ∫ p, |T n p|^r ∂law ≤ meanMax r (1+q) := h1
    rw [meanMax_scale (a := 1+q) (by linarith) hr] at h3
    simp only [add_zero, Real.one_rpow, one_mul]
    linarith
  refine ⟨hA, ?_⟩
  have hdiff (n : ℕ) : ∃ x, 0 ≤ x ∧ x ≤ ε n ∧
      (∫ p, (W p (T n p) - W p 0) ∂law) = meanMax r 1 + (∫ p, |T n p|^r ∂law) - x := by
    have hi := (hT n).pow_int hr
    have hs : ∀ᵐ p ∂law, 0 ≤ gainMax r 1 p - gainAt r 1 p (T n p) ∧
        gainMax r 1 p - gainAt r 1 p (T n p) ≤ ε n := by
      filter_upwards [(hT n).near, gain_finite zero_lt_one hr] with p h1 h2
      exact ⟨sub_nonneg.mpr (le_ciSup h2.1 _), by linarith⟩
    have hm : Measurable fun p => W p (T n p) := by
      have h1 : Measurable fun z : Path × ℝ => z.1 z.2 :=
        (show Continuous fun z : Path × ℝ => z.1 z.2 by fun_prop).measurable
      exact (h1.comp (measurable_fst.prodMk ((hT n).meas.max measurable_const))).add
        (h1.comp (measurable_snd.prodMk ((hT n).meas.neg.max measurable_const)))
    have hG : Measurable fun p => gainMax r 1 p - gainAt r 1 p (T n p) :=
      (gainMax_meas (by linarith) 1).sub ((hm.sub (W_eval_meas 0)).sub
        (((hT n).meas.norm.pow_const r).const_mul 1))
    have hg : Integrable (fun p => gainMax r 1 p - gainAt r 1 p (T n p)) law := by
      refine (integrable_const (ε n)).mono' hG.aestronglyMeasurable ?_
      filter_upwards [hs] with p h1
      rw [Real.norm_of_nonneg h1.1]; exact h1.2
    refine ⟨∫ p, (gainMax r 1 p - gainAt r 1 p (T n p)) ∂law,
      integral_nonneg_of_ae (hs.mono fun _ h => h.1), ?_, ?_⟩
    · exact (integral_mono_ae hg (integrable_const _) (hs.mono fun _ h => h.2)).trans_eq (by simp)
    · rw [meanMax, ← integral_add' (gainMax_int zero_lt_one hr) hi,
        ← integral_sub' ((gainMax_int zero_lt_one hr).add hi) hg]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [gainAt, Pi.add_apply, Pi.sub_apply]; ring
  choose x h1 h2 h3 using hdiff
  have hx : Tendsto x atTop (𝓝 0) := squeeze_zero h1 h2 hε
  have h4 := ((hA.const_add (meanMax r 1)).sub hx).div hA (by positivity)
  have h5 : (meanMax r 1 + meanMax r 1 / (2*r-1) - 0) / (meanMax r 1 / (2*r-1)) = 2*r := by
    field_simp; ring
  rw [h5] at h4
  exact h4.congr fun n => by simp only [Pi.div_apply, h3]

/-- An exact maximizer T satisfies E V(T) = 2r E|T|^r. -/
theorem power_factor_exact (hr : 1/2 < r) {T : Pair → ℝ} (hT : NearMax r 0 T) :
    (∫ p, (W p (T p) - W p 0) ∂law) = 2 * r * ∫ p, |T p|^r ∂law := by
  have h := power_factor hr (ε := fun _ => 0) tendsto_const_nhds fun _ => hT
  have h1 := tendsto_nhds_unique h.1 tendsto_const_nhds
  have h2 := tendsto_nhds_unique h.2 tendsto_const_nhds
  have h3 : 0 < ∫ p, |T p|^r ∂law := h1 ▸ div_pos (meanMax_pos hr) (by linarith)
  rw [h2, div_mul_cancel₀ _ h3.ne']

end OracleCount.HistogramAIC.Linear
