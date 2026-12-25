module

public import TameBins.EdgeInterface
public import TameBins.LongMonoEvent
import Mathlib.Tactic

/-!
# The noise from a fixed point on

`lineBound`: in the Poisson model, `exp (s N - (exp s - 1) V)` has mean 1 for the number `N` of
observations between `x` and `y` and its mean `V`, and it is a martingale in `y`. So its maximum is
above `exp b` with probability at most `exp (-b)`, on a grid (`line_grid`) and for all `y`
(`line_side`). The bound with `s = ±μ` gives a line of slope `μ`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge
open OracleCount (Batch poissonSample countIn measurable_countIn countIn_law countIn_independent
  poisson_log_max logWeight)
open OracleCount.CLT (count_ico)
open Long
open FreeCuts (below)

variable {f : ℝ → ℝ} {n : ℕ} {w : Batch} {s b x y μ a : ℝ}

/-- The logarithm of the martingale. -/
def lineLog (f : ℝ → ℝ) (n : ℕ) (s x : ℝ) (w : Batch) (y : ℝ) : ℝ :=
  s * countIn (span x y) w - (Real.exp s - 1) * |mass f n y - mass f n x|

theorem span_mass (hf : Density f) (n : ℕ) (x y : ℝ) :
    n * (law f).real (span x y) = |mass f n y - mass f n x| := by
  have h1 : (law f).real (span x y) = ∫ t in min x y..max x y, f t := by
    rw [intervalIntegral.integral_of_le min_le_max, ← integral_Ico_eq_integral_Ioc]
    exact hf.real_eq measurableSet_Ico
  have h2 := mass_sub hf n (min x y) (max x y)
  have hm := mass_mono hf n
  rw [h1, ← h2]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.2 (hm h))]
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hm h))]

theorem span_count (w : Batch) (x y : ℝ) :
    (countIn (span x y) w : ℝ) = |(below w.2 y : ℝ) - below w.2 x| := by
  have hm {u v : ℝ} (h : u ≤ v) : (0 : ℝ) ≤ below w.2 v - below w.2 u :=
    sub_nonneg.2 (Nat.cast_le.2 (FreeCuts.below_mono w.2 h))
  rw [span, count_ico _ min_le_max, count_below, count_below]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (hm h)]
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm, abs_of_nonneg (hm h)]

/-- The maximum on a grid. -/
theorem line_grid (hf : Density f) (n : ℕ) (s b : ℝ) {z : ℕ → ℝ} (hz : Monotone z ∨ Antitone z)
    (N : ℕ) : poissonSample (law f) n {w | ∃ k ≤ N, b ≤ lineLog f n s (z 0) w (z k)} ≤
      ENNReal.ofReal (Real.exp (-b)) := by
  have := hf.prob
  set A : ℕ → Set ℝ := fun i => span (z i) (z (i + 1))
  have hA (i) : MeasurableSet (A i) := measurableSet_span
  have key := poisson_log_max (P := poissonSample (law f) n) (n := N) (fun _ _ => s)
    (X := fun i => countIn (A i)) (r := fun i => n * ((law f) (A i)).toNNReal)
    (fun i _ => measurable_countIn (hA i)) (fun i _ => countIn_law _ n (hA i))
    (countIn_independent _ n (fun i : Fin N => hA i)
      fun i j hij => steps_disjoint hz fun h => hij (Fin.ext h)) b
  rw [← ofReal_measureReal (measure_ne_top (poissonSample (law f) n) _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_ (measure_ne_top _ _)) key)
  rintro w ⟨k, hk, h⟩
  refine ⟨k, hk, h.trans (le_of_eq ?_)⟩
  have e1 := sum_steps (F := fun S => (countIn S w : ℝ)) (by simp [countIn]) (fun a b c h h' => by
    rw [← Ico_union_Ico_eq_Ico h h', OracleCount.AlmostSure.countIn_union (by
      rw [Set.disjoint_left]; exact fun x hx hy => hx.2.not_ge hy.1)]; push_cast; rfl) hz k
  have e2 := sum_steps (F := fun S => (n:ℝ) * (law f).real S) (by simp) (fun a b c h h' => by
    rw [← Ico_union_Ico_eq_Ico h h', measureReal_union (by
      rw [Set.disjoint_left]; exact fun x hx hy => hx.2.not_ge hy.1) measurableSet_Ico]; ring) hz k
  have e3 (i : ℕ) : ((n * ((law f) (A i)).toNNReal : ℝ≥0) : ℝ) = n * (law f).real (A i) := by
    push_cast; rfl
  rw [lineLog, ← span_mass hf, e1, e2, logWeight, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [e3]; ring

/-- The event for `y` holds for all smaller places near `y`, with a smaller bound. -/
theorem lineLog_left (hf : Density f) {b' : ℝ} (hb : b < b') (h : b' ≤ lineLog f n s x w y) :
    ∀ᶠ r in 𝓝[<] y, b ≤ lineLog f n s x w r := by
  have hc : Continuous (mass f n) := (intervalIntegral.continuous_primitive (fun _ _ =>
    hf.integrable.intervalIntegrable) 0).const_mul _
  have h1 : Tendsto (fun r => s * |(below w.2 y : ℝ) - below w.2 x| -
      (Real.exp s - 1) * |mass f n r - mass f n x|) (𝓝[<] y) (𝓝 (lineLog f n s x w y)) := by
    rw [lineLog, span_count]
    exact (tendsto_const_nhds.sub (((hc.sub continuous_const).abs.const_mul _).tendsto y)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [h1.eventually (lt_mem_nhds (hb.trans_le h)), below_left w y] with r h2 h3
  rw [lineLog, span_count, h3]
  exact h2.le

/-- **All places on one side.** -/
theorem line_side (hf : Density f) (n : ℕ) (s b x : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    poissonSample (law f) n {w | ∃ t, 0 ≤ t ∧ b ≤ lineLog f n s x w (x + σ * t)} ≤
      ENNReal.ofReal (Real.exp (-b)) := by
  set Q := poissonSample (law f) n
  set z : ℕ → ℕ → ℝ := fun j k => x + σ * (k / 2 ^ j)
  have hz (j : ℕ) : Monotone (z j) ∨ Antitone (z j) := by
    rcases hσ with rfl | rfl
    · left; intro k l hkl; simp only [z]; gcongr
    · right; intro k l hkl
      have : (k:ℝ) / 2 ^ j ≤ l / 2 ^ j := by gcongr
      simp only [z]; linarith
  have z0 (j) : z j 0 = x := by simp [z]
  have shift (j k d : ℕ) : z (j + d) (k * 2 ^ d) = z j k := by
    simp only [z]; push_cast; rw [pow_add]; congr 2; field_simp
  -- the dyadic places
  have dy (b : ℝ) : Q {w | ∃ j k : ℕ, b ≤ lineLog f n s x w (z j k)} ≤
      ENNReal.ofReal (Real.exp (-b)) := by
    set E : ℕ → Set Batch := fun j => {w | ∃ k ≤ 4 ^ j, b ≤ lineLog f n s x w (z j k)}
    have hE (j : ℕ) : Q (E j) ≤ ENNReal.ofReal (Real.exp (-b)) := by
      have h1 := line_grid hf n s b (hz j) (4 ^ j)
      rwa [z0] at h1
    have hmono : Monotone E := by
      refine monotone_nat_of_le_succ fun j w ⟨k, hk, hP⟩ => ⟨k * 2 ^ 1, ?_, by rwa [shift j k 1]⟩
      rw [pow_succ]; omega
    have hsub : {w | ∃ j k : ℕ, b ≤ lineLog f n s x w (z j k)} ⊆ ⋃ j, E j := by
      rintro w ⟨j, k, hP⟩
      refine mem_iUnion.2 ⟨j + k, k * 2 ^ k, ?_, by rwa [shift j k k]⟩
      have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      calc k * 2 ^ k ≤ 2 ^ k * 2 ^ k := by gcongr
        _ = 4 ^ k := by rw [← mul_pow]; norm_num
        _ ≤ 4 ^ (j + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    exact iSup_le hE
  -- all places, with a smaller bound
  have all (b' : ℝ) (hb : b' < b) : Q {w | ∃ t, 0 ≤ t ∧ b ≤ lineLog f n s x w (x + σ * t)} ≤
      ENNReal.ofReal (Real.exp (-b')) := by
    refine (measure_mono ?_).trans (dy b')
    rintro w ⟨t, ht, h⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨0, 0, by simpa [z] using hb.le.trans h⟩
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (lineLog_left hf hb h)
    rcases hσ with rfl | rfl
    · obtain ⟨j, k, h1, h2⟩ := exists_dyadic (le_max_left 0 (l - x))
        (max_lt ht (by simp only [mem_Iio] at hl; linarith))
      exact ⟨j, k, hl' ⟨by have := le_max_right 0 (l - x); simp only [z]; linarith,
        by simp only [z]; linarith⟩⟩
    · obtain ⟨j, k, h1, h2⟩ := exists_dyadic ht.le
        (show t < x - l by simp only [mem_Iio] at hl; linarith)
      exact ⟨j, k, hl' ⟨by simp only [z]; linarith, by simp only [z]; linarith⟩⟩
  have lim : Tendsto (fun b' => ENNReal.ofReal (Real.exp (-b'))) (𝓝[<] b)
      (𝓝 (ENNReal.ofReal (Real.exp (-b)))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with b' hb using all b' hb)

/-- A count above the line of slope `μ`. -/
theorem line_cases {N v : ℝ} (hv : 0 ≤ v) (h0 : 0 < μ) (h1 : μ ≤ 1) (h : a + μ * v ≤ |N - v|) :
    μ * a ≤ μ * N - (Real.exp μ - 1) * v ∨ μ * a ≤ -μ * N - (Real.exp (-μ) - 1) * v := by
  have e1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := μ) (by rwa [abs_of_pos h0]))).2
  have e2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -μ) (by rwa [abs_neg, abs_of_pos h0]))).2
  have h2 := mul_le_mul_of_nonneg_left h h0.le
  rcases abs_cases (N - v) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h2
  · left; nlinarith [mul_le_mul_of_nonneg_right e1 hv]
  · right; nlinarith [mul_le_mul_of_nonneg_right e2 hv]

/-- **The noise from a fixed point on.** -/
theorem lineBound : LineBound := by
  intro f n x a μ hf _ h0 h1
  have hm := mass_mono hf n
  have key {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {E : Set Batch} (hE : ∀ w ∈ E, ∃ t, 0 ≤ t ∧
      a + μ * |mass f n (x + σ * t) - mass f n x| ≤
        |(countIn (span x (x + σ * t)) w : ℝ) - (|mass f n (x + σ * t) - mass f n x|)|) :
      poissonSample (law f) n E ≤ ENNReal.ofReal (2 * Real.exp (-(μ * a))) := by
    have hsub : E ⊆ {w | ∃ t, 0 ≤ t ∧ μ * a ≤ lineLog f n μ x w (x + σ * t)} ∪
        {w | ∃ t, 0 ≤ t ∧ μ * a ≤ lineLog f n (-μ) x w (x + σ * t)} := fun w hw => by
      obtain ⟨t, ht, h⟩ := hE w hw
      rcases line_cases (abs_nonneg _) h0 h1 h with h | h
      exacts [.inl ⟨t, ht, h⟩, .inr ⟨t, ht, h⟩]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact add_le_add (line_side hf n _ _ x hσ) (line_side hf n _ _ x hσ)
  constructor
  · refine key (.inl rfl) fun w ⟨y, hy, h⟩ => ⟨y - x, sub_nonneg.2 hy, ?_⟩
    rw [show x + 1 * (y - x) = y by ring, span, min_eq_left hy, max_eq_right hy,
      abs_of_nonneg (sub_nonneg.2 (hm hy))]
    exact h
  · refine key (.inr rfl) fun w ⟨y, hy, h⟩ => ⟨x - y, sub_nonneg.2 hy, ?_⟩
    rw [show x + -1 * (x - y) = y by ring, span, min_eq_right hy, max_eq_left hy,
      abs_sub_comm (mass f n y), abs_of_nonneg (sub_nonneg.2 (hm hy))]
    exact h

end TameBins.Edge
