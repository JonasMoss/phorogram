module

public import RegularSecond.Aggregate.Margin

/-! # Asymptotic calculus on events whose outer failure probability tends to zero -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

structure Draw where
  n : ℕ
  X : Fin n → ℝ

def typical (f : ℝ → ℝ) : Filter Draw where
  sets := {s | Likely f fun n X => Draw.mk n X ∈ s}
  univ_sets := by
    change Likely f fun n X => Draw.mk n X ∈ univ
    simp [Likely]
  sets_of_superset := fun h hs => Likely.mono h (.of_forall fun _ _ hX => hs hX)
  inter_sets := fun h h' => Likely.and h h'

def N (d : Draw) : ℝ := d.n
theorem sizes (f : ℝ → ℝ) : Tendsto Draw.n (typical f) atTop := by
  refine tendsto_atTop.2 fun k => ?_
  change Likely f fun n _ => k ≤ n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [hn]

theorem grows (f : ℝ → ℝ) : Tendsto N (typical f) atTop :=
  tendsto_natCast_atTop_atTop.comp (sizes f)

theorem inside (hf : UnitH1 f f') : ∀ᶠ d in typical f, Inside d.X :=
  likely_inside hf

def emp (d : Draw) (h : ℝ → ℝ) : ℝ := (∑ i, h (d.X i)) / N d
def pop (f h : ℝ → ℝ) : ℝ := ∫ x, h x ∂Spline.obs f

theorem vanish {r : ℝ} (hr : r < 0) : Tendsto (fun d => N d ^ r) (typical f) (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp (grows f)

/-- A fourth moment suffices for families of polynomial size. -/
theorem empirical_bound (hf : UnitH1 f f') (S : ℕ → Finset ℕ) (u : ℕ → ℝ → ℝ)
    (hu : ∀ i, Measurable (u i)) {B r t : ℝ} (hb : ∀ i x, |u i x| ≤ B)
    (hs : ∀ᶠ n : ℕ in atTop, ((S n).card : ℝ) ≤ (n:ℝ)^r) (ht : r + 4*t < 2) :
    ∀ᶠ d in typical f, ∀ i ∈ S d.n, |emp d (u i) - pop f (u i)| ≤ N d ^ (-t) := by
  change Likely f fun n X => ∀ i ∈ S n, |emp ⟨n,X⟩ (u i) - pop f (u i)| ≤ (n:ℝ) ^ (-t)
  have : IsProbabilityMeasure (Spline.obs f) := hf.isProbability
  have hsq (i) : ∫ x, u i x ^ 2 ∂Spline.obs f ≤ B^2 := by
    simpa using (integral_mono_of_nonneg (μ := Spline.obs f)
      (.of_forall fun x => sq_nonneg (u i x)) (integrable_const (B^2))
      (.of_forall fun x => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2))
  have hlim := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - (r+4*t))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_measure_of_le (u := fun n => 16 * B^4 * (n:ℝ)^(-(2-(r+4*t)) : ℝ))
    (by simpa using hlim.const_mul (16 * B^4)) ?_
  filter_upwards [hs, eventually_ge_atTop 1] with n hc hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let E := fun i => {X : Fin n → ℝ | (n:ℝ)^(-t) < |emp ⟨n,X⟩ (u i) - pop f (u i)|}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (S n) E).trans ?_)
  · intro X hX
    simp only [mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨i, hi, h⟩ := hX
    exact mem_iUnion₂.mpr ⟨i, hi, h⟩
  refine (Finset.sum_le_sum fun i _ => Spline.mean_tail (hu i) (hb i) (hsq i) hn
    (by positivity : 0 < (n:ℝ)^(-t))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 12 * B ^ 2 * B ^ 2 / (n:ℝ)^3 ≤ 12 * B ^ 2 * B ^ 2 / (n:ℝ)^2 := by
    gcongr
    norm_num
  refine (mul_le_mul hc (div_le_div_of_nonneg_right (add_le_add le_rfl h3) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hn0.le, show -(2-(r+4*t)) = r - 2 - -t * (4:ℕ) by push_cast; ring,
    Real.rpow_sub hn0, Real.rpow_sub hn0, Real.rpow_two]
  ring

end OracleCount.RegularSecond.Aggregate
