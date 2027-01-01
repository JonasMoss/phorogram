module

public import VarRough.RoughCell
public import CountClt.LimitClt
public import CountClt.LimitPieces
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Tactic

/-! # The variance of the count on one cell of a rough density

`cell_variance`: the variance of the count on a cell of length λ/n^(1/3) near x is in the limit at
least the one for smooth densities, V(L), where L is the number of units in the cell. Almost every
point with f(x) > 0 and f'(x) ≠ 0 is allowed (`ae_lebesguePt`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open OracleCount.CLT GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {a x lam : ℝ} {u v : ℕ → ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- **Almost every point is a Lebesgue point of the derivative, and f has this derivative there.** -/
theorem ae_lebesguePt (hf : H1Density f) :
    ∀ᵐ x, x ∈ Ioo (0:ℝ) 1 → HasDerivAt f (deriv f x) x ∧ LebesguePt f (deriv f x) x := by
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf.ac.intervalIntegrable_deriv)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hg.locallyIntegrable 1,
    hf.ac.ae_differentiableAt] with x h1 h2 hx
  refine ⟨(h2 (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)).hasDerivAt,
    fun ε hε => ?_⟩
  have h3 := h1 (l := 𝓝[>] (0:ℝ)) (fun _ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Metric.mem_closedBall_self (by simpa using (le_of_lt hr)))
  obtain ⟨r, hr, h4⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h3.eventually_le_const (show 0 < ε/2 by positivity))
  have hr : 0 < r := hr
  refine ⟨min r (min (x/2) ((1-x)/2)), lt_min hr (lt_min (by linarith [hx.1]) (by linarith [hx.2])),
    fun h hh hle => ?_⟩
  have h5 : h ≤ r := hle.trans (min_le_left _ _)
  have h6 : h ≤ x/2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h7 : h ≤ (1-x)/2 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h8 : ⨍ y in Metric.closedBall x h, ‖g y - g x‖ ≤ ε/2 := h4 ⟨hh, h5⟩
  rw [Real.closedBall_eq_Icc, setAverage_eq, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul, inv_mul_le_iff₀ (by linarith), integral_Icc_eq_integral_Ioc] at h8
  rw [intervalIntegral.integral_of_le (by linarith)]
  have e : ∫ z in Ioc (x-h) (x+h), |deriv f z - deriv f x| = ∫ y in Ioc (x-h) (x+h), ‖g y - g x‖ :=
    setIntegral_congr_fun measurableSet_Ioc fun z hz => by
      have a1 : g z = deriv f z := indicator_of_mem (show z ∈ Ioc (0:ℝ) 1 from
        ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩) _
      have a2 : g x = deriv f x := indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from
        ⟨hx.1, hx.2.le⟩) _
      simp only [a1, a2, Real.norm_eq_abs]
  rw [e]
  exact h8.trans (le_of_eq (by ring))

/-- A contraction does not increase the variance. -/
theorem variance_contract {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {g : ℝ → ℝ} (hg : Measurable g)
    (h : ∀ s t, |g s - g t| ≤ |s-t|) : Var[fun w => g (X w); P] ≤ Var[X; P] := by
  set m := ∫ w, X w ∂P
  have m1 : AEStronglyMeasurable (fun w => g (X w)) P :=
    (hg.comp_aemeasurable hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hd : MemLp (fun w => X w - m) 2 P := hX.sub (memLp_const m)
  have h1 : Var[fun w => g (X w) - g m; P] = Var[fun w => g (X w); P] := variance_sub_const m1 _
  rw [← h1, variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
  refine (variance_le_expectation_sq (m1.sub aestronglyMeasurable_const)).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hd.integrable_sq
    (ae_of_all _ fun w => ?_)
  exact sq_le_sq.mpr (h _ _)

theorem cut_lip (M s t : ℝ) : |min |s| M - min |t| M| ≤ |s-t| :=
  (abs_min_sub_min_le_max _ _ _ _).trans (by
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]; exact abs_abs_sub_abs_le _ _)

theorem cut_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {M : ℝ} (hM : 0 < M) : MemLp (fun w => min |X w| M) 2 P := by
  have mg : Measurable fun z : ℝ => min |z| M := by fun_prop
  refine MemLp.of_bound
    (mg.comp_aemeasurable hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable M
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hM.le)]
  exact min_le_right _ _

theorem cut_square {p q e M : ℝ} (hM : 0 < M) (he : 0 ≤ e) (he1 : e ≤ 1) (hp : 0 ≤ p)
    (hqM : q ≤ M) (h : p - q ≤ e*M) : p^2 ≤ q^2 + 3*M^2*e := by
  have h5 : p^2 ≤ (q+e*M)^2 := pow_le_pow_left₀ hp (by linarith) 2
  have h6 : q*(e*M) ≤ M*(e*M) := mul_le_mul_of_nonneg_right hqM (by positivity)
  have h7 : e^2*M^2 ≤ e*M^2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem cut_second {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y : Ω → ℝ} (hY : MemLp Y 4 Q) (hY0 : ∀ w, 0 ≤ Y w) {C M : ℝ} (hC : ∫ w, Y w ^ 4 ∂Q ≤ C)
    (hM : 0 < M) : (∫ w, Y w ^ 2 ∂Q) - ∫ w, (min |Y w| M)^2 ∂Q ≤ C/M^2 := by
  have i4 : Integrable (fun w => Y w ^ 4) Q := by
    have h := hY.integrable_norm_pow (by norm_num)
    refine h.congr (ae_of_all _ fun w => ?_)
    change ‖Y w‖^4 = Y w ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (hY0 w)]
  have i2 : Integrable (fun w => Y w ^ 2) Q := (four_two hY).integrable_sq
  have i3 : Integrable (fun w => (min |Y w| M)^2) Q := (cut_memLp (four_two hY) hM).integrable_sq
  have h (w : Ω) : Y w ^ 2 - (min |Y w| M)^2 ≤ Y w ^ 4/M^2 := by
    have h0 := hY0 w
    rw [abs_of_nonneg h0]
    rcases le_total (Y w) M with h | h
    · rw [min_eq_left h, sub_self]; positivity
    · rw [min_eq_right h, le_div_iff₀ (by positivity)]
      have h1 : M^2 ≤ Y w ^ 2 := pow_le_pow_left₀ hM.le h 2
      have h2 : Y w ^ 2*M^2 ≤ Y w ^ 2*Y w ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have h3 := mul_nonneg (sq_nonneg M) (sq_nonneg M)
      linear_combination h2 + h3
  rw [← integral_sub i2 i3]
  refine (integral_mono (i2.sub i3) (i4.div_const (M^2)) h).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hC (by positivity)

theorem test_scale {p q K e : ℝ} (hK : 0 < K) (h : |p/K - q/K| ≤ e) : |p - q| ≤ e*K := by
  rwa [← sub_div, abs_div, abs_of_pos hK, div_le_iff₀ hK] at h

theorem var_algebra {p q p2 q2 y y2 C e M : ℝ} (hM : 0 < M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hqM : q ≤ M) (hqy : q ≤ y) (h1 : |p - q| ≤ e*M)
    (h2 : |p2 - q2| ≤ e*(2*M^2)) (h4 : y2 - q2 ≤ C/M^2) :
    y2 - y^2 - C/M^2 - 5*M^2*e ≤ p2 - p^2 := by
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).1
  have a3 := cut_square hM he he1 hp hqM a1
  have a4 : q^2 ≤ y^2 := pow_le_pow_left₀ hq hqy 2
  linarith

/-- The truncated variance, from two means of bounded Lipschitz functions. -/
theorem var_from_tests {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 4 Q) (hY0 : ∀ w, 0 ≤ Y w) {C M e : ℝ}
    (hC : ∫ w, Y w ^ 4 ∂Q ≤ C) (hM : 1 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (h1 : |(∫ w, min |X w| M/M ∂P) - ∫ w, min |Y w| M/M ∂Q| ≤ e)
    (h2 : |(∫ w, (min |X w| M)^2/(2*M^2) ∂P) - ∫ w, (min |Y w| M)^2/(2*M^2) ∂Q| ≤ e) :
    Var[Y; Q] - C/M^2 - 5*M^2*e ≤ Var[X; P] := by
  have hM0 : 0 < M := by linarith
  have hY2 := four_two hY
  have b0 (z : ℝ) : 0 ≤ min |z| M := le_min (abs_nonneg _) hM0.le
  have b1 (z : ℝ) : min |z| M ≤ M := min_le_right _ _
  have mg : Measurable fun z : ℝ => min |z| M := by fun_prop
  have hX' := cut_memLp hX hM0
  have hY' := cut_memLp hY2 hM0
  have h3 : Var[fun w => min |X w| M; P] ≤ Var[X; P] := 
    variance_contract (g := fun z => min |z| M) hX mg (cut_lip M)
  refine le_trans ?_ h3
  rw [variance_eq_sub hX', variance_eq_sub hY2]
  simp only [Pi.pow_apply]
  have t1 : |(∫ w, min |X w| M ∂P) - ∫ w, min |Y w| M ∂Q| ≤ e*M :=
    test_scale hM0 (by simpa only [integral_div] using h1)
  have t2 : |(∫ w, (min |X w| M)^2 ∂P) - ∫ w, (min |Y w| M)^2 ∂Q| ≤ e*(2*M^2) :=
    test_scale (by positivity) (by simpa only [integral_div] using h2)
  have iY := hY2.integrable one_le_two
  have iY' := hY'.integrable one_le_two
  have hq0 : 0 ≤ ∫ w, min |Y w| M ∂Q := integral_nonneg fun w => b0 (Y w)
  have hp0 : 0 ≤ ∫ w, min |X w| M ∂P := integral_nonneg fun w => b0 (X w)
  have hqM : ∫ w, min |Y w| M ∂Q ≤ M := by
    have := integral_mono iY' (integrable_const M) fun w => b1 (Y w)
    rwa [integral_const, probReal_univ, one_smul] at this
  have hqY : ∫ w, min |Y w| M ∂Q ≤ ∫ w, Y w ∂Q := by
    refine integral_mono iY' iY fun w => ?_
    change min |Y w| M ≤ Y w
    rw [abs_of_nonneg (hY0 w)]; exact min_le_left _ _
  have h4 := cut_second hY hY0 hC hM0
  exact var_algebra hM0 he he1 hp0 hq0 hqM hqY t1 t2 h4

/-- The expected number of observations in one unit at x, if f has the derivative a there. -/
def cellMass (f : ℝ → ℝ) (a x : ℝ) (n : ℕ) : ℝ := unitMass f (fun _ => a) n x

/-- **The variance on one cell.** V(L) is the limit for the class `Smooth` and L units. -/
theorem cell_variance {V : ℝ → ℝ} (hV : WindowLimit V) (hf : H1Density f) (hfc : Continuous f)
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f a x) (ha : a ≠ 0) (hfx : 0 < f x)
    (hL : LebesguePt f a x) (hs : NearSeq x lam u v) (hl : 0 < lam) (hw : IsWin win) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (V (cellUnits f a x lam) - ε)*cellMass f a x n ≤
      Var[win f n (u n) (v n); poissonSample (densLaw f) n] := by
  have hU : 0 < cellUnits f a x lam := by unfold cellUnits; positivity
  have := hf.prob
  obtain ⟨D, hD⟩ := rough_cell hf hfc hx hd ha hfx hL hs hl hw
  have := D.smooth.prob
  obtain ⟨C, hC, hfour⟩ := D.count_four hU
  have hlim := (hV _ hU D.f D.g D.smooth D.u D.v D.seq D.win D.isWin).1
  set V₀ := V (cellUnits f a x lam)
  obtain ⟨M, hM, hM8⟩ : ∃ M : ℝ, 1 ≤ M ∧ 8*C/ε ≤ M :=
    ⟨max 1 (8*C/ε), le_max_left _ _, le_max_right _ _⟩
  have hM0 : 0 < M := by linarith
  have hCM : C/M^2 ≤ ε/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 8*C/ε ≤ M^2 := hM8.trans (by nlinarith)
    rw [div_le_iff₀ hε] at h1; linarith
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε/(40*M^2) :=
    ⟨min 1 (ε/(40*M^2)), by positivity, min_le_left _ _, min_le_right _ _⟩
  have he2 : 5*M^2*e ≤ ε/8 := by
    calc 5*M^2*e ≤ 5*M^2*(ε/(40*M^2)) := by gcongr
      _ = ε/8 := by field_simp; norm_num
  -- the ratio of the units
  have hratio : Tendsto (fun n : ℕ => unitMass (tangentAt f a x) (fun _ => a) n (u n)/cellMass f a x n)
      atTop (𝓝 1) := by
    have hc : Continuous fun y => tangentAt f a x y/f x*((tangentAt f a x y/a^2)^(1/3:ℝ)) := by
      have h1 : Continuous fun y => tangentAt f a x y := by unfold tangentAt; fun_prop
      exact (h1.div_const _).mul ((h1.div_const _).rpow_const fun _ => Or.inr (by norm_num))
    have h1 := ((hc.tendsto x).comp (hs.left hl)).div_const ((f x/a^2)^(1/3:ℝ))
    have e0 : tangentAt f a x x = f x := by simp [tangentAt]
    have hp : 0 < (f x/a^2)^(1/3:ℝ) := by positivity
    rw [e0, div_self hfx.ne', one_mul, div_self hp.ne'] at h1
    refine h1.congr' ?_
    have h2 : Tendsto (fun n => tangentAt f a x (u n)) atTop (𝓝 (f x)) := by
      have : Continuous (tangentAt f a x) := by unfold tangentAt; fun_prop
      rw [← e0]; exact (this.tendsto x).comp (hs.left hl)
    filter_upwards [eventually_gt_atTop 0, h2.eventually_const_lt hfx] with n hn hpos
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [cellMass, unitMass, unitLen_const _ _ _ hpos.le, unitLen_const _ _ _ hfx.le,
      Function.comp]
    field_simp
  have hlow : Tendsto (fun n : ℕ => (V₀ - ε/2)*(unitMass (tangentAt f a x) (fun _ => a) n (u n)/
      cellMass f a x n)) atTop (𝓝 (V₀ - ε/2)) := by simpa using hratio.const_mul (V₀ - ε/2)
  filter_upwards [hD e he, hfour, hlim.eventually_const_le (show V₀ - ε/8 < V₀ by linarith),
    hlow.eventually_const_le (show V₀ - ε < V₀ - ε/2 by linarith), eventually_gt_atTop 0,
    hs.inside hl (sub_lt_self x one_pos) (lt_add_one x),
    hratio.eventually_const_lt one_half_lt_one] with n h1 ⟨h2, h3⟩ h4 h5 hn ⟨_, h6, _⟩ h7
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcell : 0 < cellMass f a x n := by unfold cellMass unitMass unitLen; positivity
  set N := unitMass (tangentAt f a x) (fun _ => a) n (u n)
  have hN : 0 < N := by
    rw [lt_div_iff₀ hcell] at h7; linarith
  let X (w : Batch) : ℝ := win f n (u n) (v n) w/√N
  have mX : MemLp X 2 (poissonSample (densLaw f) n) :=
    (four_two (hw.four (μ := densLaw f) (n := n) hfc hn h6)).mul_const _
  have hN0 := D.smooth.unitMass_pos hn (D.seq.mem_left n)
  have e1 : Var[D.count n; poissonSample (densLaw D.f) n] =
      Var[D.win D.f n (D.u n) (D.v n); poissonSample (densLaw D.f) n]/
        unitMass D.f D.g n (D.u n) := by
    have e2 : D.count n = fun w => (√(unitMass D.f D.g n (D.u n)))⁻¹ *
        D.win D.f n (D.u n) (D.v n) w := by funext w; rw [WinCase.count, div_eq_inv_mul]
    rw [e2, variance_const_mul, inv_pow, Real.sq_sqrt hN0.le, inv_mul_eq_div]
  have e3 : Var[X; poissonSample (densLaw f) n] =
      Var[win f n (u n) (v n); poissonSample (densLaw f) n]/N := by
    have e2 : X = fun w => (√N)⁻¹ * win f n (u n) (v n) w := by
      funext w; simp only [X]; rw [div_eq_inv_mul]
    rw [e2, variance_const_mul, inv_pow, Real.sq_sqrt hN.le, inv_mul_eq_div]
  have lip := cut_lip M
  have b0 (z : ℝ) : 0 ≤ min |z| M := le_min (abs_nonneg _) hM0.le
  have b1 (z : ℝ) : min |z| M ≤ M := min_le_right _ _
  have t1 := h1 (fun y _ => min |y| M/M) (by unfold Function.uncurry; fun_prop) (fun y _ => by
      rw [abs_of_nonneg (div_nonneg (b0 _) hM0.le), div_le_one hM0]; exact b1 _) fun y y' _ => by
    rw [← sub_div, abs_div, abs_of_pos hM0]
    exact (div_le_self (abs_nonneg _) hM).trans (lip y y')
  have t2 := h1 (fun y _ => (min |y| M)^2/(2*M^2)) (by unfold Function.uncurry; fun_prop)
    (fun y _ => by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [b0 y, b1 y]) fun y y' _ => by
    rw [← sub_div, abs_div, abs_of_pos (show 0 < 2*M^2 by positivity), div_le_iff₀ (by positivity),
      sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (b0 _) (b0 _)), mul_comm]
    exact mul_le_mul (lip y y') (by nlinarith [b1 y, b1 y']) (add_nonneg (b0 _) (b0 _))
      (abs_nonneg _)
  have h8 := var_from_tests mX h2 (fun w => D.count_nonneg hn w) h3 hM he.le he1 t1 t2
  rw [e1, e3, le_div_iff₀ hN] at h8
  rw [← mul_div_assoc, le_div_iff₀ hcell] at h5
  refine h5.trans (le_trans ?_ h8)
  refine mul_le_mul_of_nonneg_right ?_ hN.le
  linarith

/-- **Almost every point, without assumptions on the limits.** One function V serves all densities,
and V(L)/L has a positive limit for large L. -/
theorem exists_cell_variance : ∃ (V : ℝ → ℝ) (σ : ℝ), WindowLimit V ∧ 0 < σ ∧
    (∀ ϑ : ℝ, 0 < ϑ → ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L, L₁ ≤ L → |V L/L - σ^2| ≤ ϑ) ∧
    ∀ f : ℝ → ℝ, H1Density f → Continuous f → ∀ᵐ x, x ∈ Ioo (0:ℝ) 1 → 0 < f x → deriv f x ≠ 0 →
      ∀ (lam : ℝ) (u v : ℕ → ℝ), 0 < lam → NearSeq x lam u v → ∀ win, IsWin win →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (V (cellUnits f (deriv f x) x lam) - ε)*cellMass f (deriv f x) x n ≤
          Var[win f n (u n) (v n); poissonSample (densLaw f) n] := by
  obtain ⟨V, hV⟩ := exists_windowLimit window_near
  obtain ⟨σ, hσ, hrate⟩ := exists_rate hV
  refine ⟨V, σ, hV, hσ, hrate, fun f hf hfc => ?_⟩
  filter_upwards [ae_lebesguePt hf] with x h hx hfx ha lam u v hl hs win hw ε hε
  exact cell_variance hV hf hfc hx (h hx).1 ha hfx (h hx).2 hs hl hw hε

end OracleCount.VarRough
