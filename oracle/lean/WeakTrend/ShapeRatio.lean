module

public import WeakTrend.ShapeLimit
import Mathlib.Tactic

/-! # What it costs not to know the sign of a weak trend, for a general shape

`shape_ratio`: for the densities 1 ± b_n h the best worst ratio of the risk to that of the oracle
tends to ∫h²/D(h). `zeroLoss_pos`: D(h) > 0 unless h vanishes. `zeroLoss_line`: D is 1/60 for the
line x - 1/2. -/

open MeasureTheory Set Finset Filter OracleCount.GeneralPilot
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {b : ℕ → ℝ} {K : ℝ} {h : ℝ → ℝ}

theorem thirds_pos {p : ℝ × ℝ} (hp : p ∈ tri) : 0 < thirds p := by
  rw [thirds, indicator_of_mem hp]
  have h1 := mul_pos (mul_pos hp.1 hp.2.1) (show 0 < 1-p.1-p.2 by linarith [hp.2.2])
  have := Real.sqrt_pos.mpr h1
  have := Real.pi_pos
  positivity

theorem vari_nonneg (hh : Continuous h) {p : ℝ × ℝ} (hp : p ∈ tri) : 0 ≤ vari h p.1 (p.1+p.2) := by
  have h1 : p.1 < p.1 + p.2 := by linarith [hp.2.1]
  rw [vari_eq hh h1]
  exact div_nonneg (spread_nonneg h1.le) (by linarith)

theorem vari_le (hh : Shape K h) {p : ℝ × ℝ} (hp : p ∈ tri) : vari h p.1 (p.1+p.2) ≤ K^2 := by
  have h1 : p.1 < p.1 + p.2 := by linarith [hp.2.1]
  rw [vari_eq hh.cont h1, div_le_iff₀ (by linarith)]
  have := spread_bound hh.cont h1 (M := K) fun x hx =>
    hh.bound ⟨hp.1.le.trans hx.1, hx.2.trans hp.2.2.le⟩
  linarith

theorem vari_int (hh : Shape K h) : Integrable fun p => thirds p * vari h p.1 (p.1+p.2) := by
  refine Integrable.mono' (thirds_integrable.mul_const (K^2))
    (thirds_meas.mul ((vari_meas hh.cont).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd)))).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ tri
  · rw [Real.norm_of_nonneg (mul_nonneg (thirds_nonneg p) (vari_nonneg hh.cont hp))]
    exact mul_le_mul_of_nonneg_left (vari_le hh hp) (thirds_nonneg p)
  · simp [thirds, indicator_of_notMem hp]

theorem Shape.congr_zero (hh : Shape K h) (h0 : 0 < power h) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ 0 < spread h s t := by
  -- otherwise h is constant on (0,1)
  by_contra hne
  push Not at hne
  have hc := hh.cont
  have h1 (s t : ℝ) (hs : 0 < s) (hst : s < t) (ht : t < 1) : ∀ x ∈ Set.Icc s t, h x = avg h s t := by
    have h2 : spread h s t = 0 := le_antisymm (hne s t hs hst ht) (spread_nonneg hst.le)
    intro x hx
    by_contra hx'
    have h3 := intervalIntegral.integral_pos hst (f := fun x => (h x - avg h s t)^2)
      (by fun_prop) (fun x _ => sq_nonneg _) ⟨x, hx, by
        have := sub_ne_zero.mpr hx'; positivity⟩
    rw [spread] at h2; linarith
  have h2 : ∀ x ∈ Set.Ioo (0:ℝ) 1, h x = h (1/2) := by
    intro x hx
    have a1 : 0 < min x (1/4) := lt_min hx.1 (by norm_num)
    have a2 : max x (3/4) < 1 := max_lt hx.2 (by norm_num)
    have a3 : min x (1/4) < max x (3/4) :=
      (min_le_right _ _).trans_lt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have a4 := h1 _ _ a1 a3 a2
    rw [a4 x ⟨min_le_left _ _, le_max_left _ _⟩, a4 (1/2)
      ⟨(min_le_right _ _).trans (by norm_num), le_trans (by norm_num) (le_max_right _ _)⟩]
  have h3 : ∀ x ∈ Set.Icc (0:ℝ) 1, h x = h (1/2) := by
    have h4 : Set.EqOn h (fun _ => h (1/2)) (closure (Set.Ioo (0:ℝ) 1)) :=
      Set.EqOn.closure h2 hc continuous_const
    rwa [closure_Ioo zero_ne_one] at h4
  have h4 : h (1/2) = 0 := by
    have h5 := hh.mean
    rw [intervalIntegral.integral_congr (g := fun _ => h (1/2)) fun x hx => h3 x (by
      rwa [Set.uIcc_of_le zero_le_one] at hx)] at h5
    simpa using h5
  have h5 : power h = 0 := by
    rw [power, intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => by
      simp only [h3 x (by rwa [Set.uIcc_of_le zero_le_one] at hx), h4]; norm_num]
    simp
  linarith

/-- **D(h) is positive** unless h vanishes. -/
theorem zeroLoss_pos (hh : Shape K h) (h0 : 0 < power h) : 0 < zeroLoss h := by
  obtain ⟨s, t, hs, hst, ht, hpos⟩ := hh.congr_zero h0
  rw [zeroLoss_eq hh.cont]
  have hae : ∀ p, 0 ≤ thirds p * vari h p.1 (p.1+p.2) := fun p => by
    by_cases hp : p ∈ tri
    · exact mul_nonneg (thirds_nonneg p) (vari_nonneg hh.cont hp)
    · simp [thirds, indicator_of_notMem hp]
  rw [integral_pos_iff_support_of_nonneg hae (vari_int hh)]
  -- the integrand is positive near (s,t-s)
  have h1 := prim_cont hh.cont
  have h2 := prim_cont (hh.cont.pow 2)
  have h3 : ContinuousAt (fun p : ℝ × ℝ => vari h p.1 (p.1+p.2)) (s, t-s) := by
    unfold vari
    have hne : s + (t-s) - s ≠ 0 := by linarith
    have c1 : Continuous fun p : ℝ × ℝ => ∫ x in (0:ℝ)..(p.1+p.2), h x := h1.comp (by fun_prop)
    have c2 : Continuous fun p : ℝ × ℝ => ∫ x in (0:ℝ)..p.1, h x := h1.comp (by fun_prop)
    have c3 : Continuous fun p : ℝ × ℝ => ∫ x in (0:ℝ)..(p.1+p.2), h x^2 := h2.comp (by fun_prop)
    have c4 : Continuous fun p : ℝ × ℝ => ∫ x in (0:ℝ)..p.1, h x^2 := h2.comp (by fun_prop)
    have c5 : Continuous fun p : ℝ × ℝ => p.1 + p.2 - p.1 := by fun_prop
    exact ((c3.sub c4).continuousAt.sub
      (((c1.sub c2).pow 2).continuousAt.div c5.continuousAt hne)).div c5.continuousAt hne
  have h4 : 0 < vari h s (s+(t-s)) := by
    rw [add_sub_cancel, vari_eq hh.cont hst]; exact div_pos hpos (by linarith)
  have h5 : tri ∈ 𝓝 (s, t-s) := by
    have e : tri = {p : ℝ × ℝ | 0 < p.1} ∩ ({p | 0 < p.2} ∩ {p | p.1+p.2 < 1}) := rfl
    have ho : IsOpen tri := by
      rw [e]
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    exact ho.mem_nhds ⟨hs, by simp only; linarith, by simp only; linarith⟩
  have h6 : Function.support (fun p => thirds p * vari h p.1 (p.1+p.2)) ∈ 𝓝 (s, t-s) := by
    filter_upwards [h3.eventually_const_lt h4, h5] with p a1 a2
    exact (mul_pos (thirds_pos a2) a1).ne'
  exact Measure.measure_pos_of_mem_nhds _ h6

/-- There are slopes that tend to zero fast enough. -/
theorem exists_slopes : ∃ b : ℕ → ℝ, (∀ n, b n ≠ 0) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0) := by
  refine ⟨fun n => 1/((n:ℝ)+1), fun n => by positivity, ?_⟩
  have h : Tendsto (fun n : ℕ => 1/√(n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h1 : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) h0, h1]; linarith

/-- For the line D is 1/60. -/
theorem zeroLoss_line : zeroLoss (fun x => x - 1/2) = 1/60 := by
  obtain ⟨b, h1, h2⟩ := exists_slopes
  exact tendsto_nhds_unique (shape_limit line_shape h1 h2) (oracle_limit h1 h2)

/-- **The price of the sign, for any shape.** The best worst ratio over all estimators tends to
∫h²/D(h). -/
theorem shape_ratio (hh : Shape K h) (hp : 0 < power h) (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    Tendsto (fun n => ⨅ q : {q : (Fin n → ℝ) → Ω → ℝ → ℝ // Est q},
      worst P (tilt h (b n)) (tilt h (-b n)) (oracleRisk (tilt h (b n)) n)
        (oracleRisk (tilt h (-b n)) n) q.1) atTop (𝓝 (ENNReal.ofReal (power h/zeroLoss h))) := by
  refine ratio_tendsto hh hp (zeroLoss_pos hh hp) h0 hb (shape_limit hh h0 hb) ?_ P
  have h2 := shape_limit (b := fun n => -b n) hh (fun n => neg_ne_zero.mpr (h0 n)) (by
    simpa using hb.neg)
  simpa only [neg_sq] using h2

end OracleCount.WeakTrend
