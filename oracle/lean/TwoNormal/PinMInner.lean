module

public import TwoNormal.PinMStat
public import TwoNormal.PinBClt
import Mathlib.Tactic

/-!
# The mean for a given number in the zone

`given F d m k x` is the mean of a statistic for `m` observations, `k` of them in the zone, and the
gain `x` near the bump. Then the number on the left is binomial with chance 1/2. If `k` is near its
mean `m q`, this is near the limit for a normal deviation (`Stat.limit`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal

variable {F : ℝ → ℕ → ℕ → ℕ → ℝ → ℝ} {h G : ℝ → ℝ}

/-- The mean for given `k` and `x`. -/
def given (F : ℝ → ℕ → ℕ → ℕ → ℝ → ℝ) (d : ℝ) (m k : ℕ) (x : ℝ) : ℝ :=
  binMean (1 / 2) (m - k) fun a => F d m a (m - a - k) x

/-- The deviation of the mean from `d`. -/
def shift (d : ℝ) (m k : ℕ) : ℝ := (((m : ℝ) - k) / 2 - d) / √m

theorem half_mean {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) :
    binMean (1 / 2) (m - k) (fun a => (((a : ℝ) - (m - k) / 2) / √m) ^ 2) ≤ 1 ∧
    binMean (1 / 2) (m - k) (fun a => (((a : ℝ) - (m - k) / 2) / √m) ^ 4) ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  have hN : ((m - k : ℕ) : ℝ) = m - k := Nat.cast_sub hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
  have e2 : (fun a : ℕ => (((a : ℝ) - (m - k) / 2) / √m) ^ 2) = fun a : ℕ =>
      (1 / (m : ℝ)) • ((a : ℝ) - (m - k : ℕ) * (1 / 2)) ^ 2 := by
    funext a; rw [div_pow, hs2, hN, smul_eq_mul]; ring
  have e4 : (fun a : ℕ => (((a : ℝ) - (m - k) / 2) / √m) ^ 4) = fun a : ℕ =>
      (1 / (m : ℝ) ^ 2) • ((a : ℝ) - (m - k : ℕ) * (1 / 2)) ^ 4 := by
    funext a
    rw [div_pow, show √(m : ℝ) ^ 4 = (√(m : ℝ) ^ 2) ^ 2 by ring, hs2, hN, smul_eq_mul]; ring
  constructor
  · rw [e2, binMean_smul, bin_var, smul_eq_mul, one_div_mul_eq_div, div_le_one hm0, hN]
    linarith
  · rw [e4, binMean_smul, smul_eq_mul, one_div_mul_eq_div, div_le_one (by positivity)]
    refine (bin_fourth (by norm_num) (by norm_num) _).trans ?_
    rw [hN]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem Stat.point (S : Stat F h G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (m k : ℕ) (x : ℝ), 0 < m → k ≤ m →
    ∀ a ≤ m - k, |F d m a (m - a - k) x| ≤
      C * (1 + (((a : ℝ) - (m - k) / 2) / √m) ^ 2 + shift d m k ^ 2) := by
  obtain ⟨C, hC, H⟩ := S.bound
  refine ⟨2 * C, by positivity, fun d m k x hm hk a ha => (H d m a _ x hm (by omega)
    (by omega)).trans ?_⟩
  have hb : ((m - a - k : ℕ) : ℝ) = m - a - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [hb, mul_comm 2 C, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (b := 1 +
    2 * (((a : ℝ) - (m - k) / 2) / √m) ^ 2 + 2 * shift d m k ^ 2) ?_ (by linarith)) hC
  unfold shift; ring

/-- Bounds for the first two moments. -/
theorem Stat.quad (S : Stat F h G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (m k : ℕ) (x : ℝ), 0 < m → k ≤ m →
    |given F d m k x| ≤ C * (1 + shift d m k ^ 2) ∧
    binMean (1 / 2) (m - k) (fun a => F d m a (m - a - k) x ^ 2) ≤ C * (1 + shift d m k ^ 4) := by
  obtain ⟨C, hC, H⟩ := S.point
  refine ⟨2 * C + 6 * C ^ 2, by positivity, fun d m k x hm hk => ?_⟩
  obtain ⟨m2, m4⟩ := half_mean hk hm
  have q0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have q1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set e := shift d m k
  constructor
  · have h1 := (norm_binMean_le q0 q1 (m - k) fun a => F d m a (m - a - k) x).trans
      (binMean_mono q0 q1 _ (H d m k x hm hk))
    have h2 : (fun a : ℕ => C * (1 + (((a : ℝ) - (m - k) / 2) / √m) ^ 2 + e ^ 2)) = fun a : ℕ =>
        C • (((a : ℝ) - (m - k) / 2) / √m) ^ 2 + C * (1 + e ^ 2) := by
      funext a; rw [smul_eq_mul]; ring
    rw [h2, binMean_add, binMean_smul, binMean_const, smul_eq_mul] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left m2 hC
    nlinarith [mul_nonneg hC (sq_nonneg e), mul_nonneg (sq_nonneg C) (sq_nonneg e), sq_nonneg C]
  · refine (binMean_mono q0 q1 _ (g := fun a : ℕ => (3 * C ^ 2) •
      (((a : ℝ) - (m - k) / 2) / √m) ^ 4 + 3 * C ^ 2 * (1 + e ^ 4)) fun a ha => ?_).trans ?_
    · have := H d m k x hm hk a ha
      rw [← sq_abs, smul_eq_mul]
      set u := ((a : ℝ) - (m - k) / 2) / √m
      refine (pow_le_pow_left₀ (abs_nonneg _) this 2).trans ?_
      rw [mul_pow]
      have h3 : (1 + u ^ 2 + e ^ 2) ^ 2 ≤ 3 * (u ^ 4 + (1 + e ^ 4)) := by
        nlinarith [sq_nonneg (u ^ 2 - 1), sq_nonneg (e ^ 2 - 1), sq_nonneg (u ^ 2 - e ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg C)]
    · rw [binMean_add, binMean_smul, binMean_const, smul_eq_mul]
      have h3 := mul_le_mul_of_nonneg_left m4 (sq_nonneg C)
      have h4 : 0 ≤ e ^ 4 := by positivity
      nlinarith [mul_nonneg hC h4, mul_nonneg (sq_nonneg C) h4, sq_nonneg C]

/-- **The limit along sequences.** -/
theorem Stat.limit (S : Stat F h G) {m k : ℕ → ℕ} {d x : ℕ → ℝ} {y : ℝ} (hm : Tendsto m atTop atTop)
    (hm0 : ∀ i, 0 < m i) (hk : ∀ i, k i ≤ m i)
    (hk0 : Tendsto (fun i => (k i : ℝ) / m i) atTop (𝓝 0))
    (hd : Tendsto (fun i => shift (d i) (m i) (k i)) atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun i => given F (d i) (m i) (k i) (x i)) atTop (𝓝 (G (√y / 2))) := by
  obtain ⟨C, hC, H⟩ := S.quad
  have pos (i) : (0 : ℝ) < m i := by exact_mod_cast hm0 i
  have spos (i) : 0 < √(m i : ℝ) := Real.sqrt_pos.2 (pos i)
  have hN (i : ℕ) : ((m i - k i : ℕ) : ℝ) = m i - k i := Nat.cast_sub (hk i)
  have s0 : Tendsto (fun i => (√(m i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (sqrt_top hm)
  let φ (i : ℕ) (z : ℝ) : ℝ := let a := ⌊z * √(m i) + d i⌋₊
    F (d i) (m i) a (m i - a - k i) (x i)
  have hφ (i a : ℕ) : φ i (((a : ℝ) - d i) / √(m i)) =
      F (d i) (m i) a (m i - a - k i) (x i) := by
    simp only [φ]
    rw [div_mul_cancel₀ _ (spos i).ne', sub_add_cancel, Nat.floor_natCast]
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, C * (1 + shift (d i) (m i) (k i) ^ 4) ≤ K := by
    obtain ⟨K, hK⟩ := (((hd.pow 4).const_add 1).const_mul C).bddAbove_range
    exact ⟨K, fun i => hK ⟨i, rfl⟩⟩
  have dm : Tendsto (fun i => d i / m i) atTop (𝓝 (1 / 2)) := by
    have h1 := ((hk0.const_sub 1).div_const 2).sub (hd.mul s0)
    rw [sub_zero, mul_zero, sub_zero] at h1
    refine h1.congr fun i => ?_
    have := pos i
    have h2 := Real.sq_sqrt (pos i).le
    unfold shift
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt (pos i).le]
    field_simp; ring
  rw [S.mean]
  refine (bin_limit (N := fun i => m i - k i) (q := fun _ => 1 / 2) (c := fun i => (√(m i))⁻¹)
    (β := fun i => shift (d i) (m i) (k i)) (V := 1 / 4) (b := 0) (K := K) (φ := φ)
    (ψ := fun t => h (pin (√y / 2) |t|)) (Z := fun i a => ((a : ℝ) - d i) / √(m i))
    (fun i a => ?_) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) s0 ?_ hd
    (fun i => ?_) ?_).2.congr fun i => ?_
  · simp only [hN, shift]; ring
  · have h1 := (hk0.const_sub 1).div_const 4
    rw [sub_zero] at h1
    refine (h1.congr fun i => ?_).trans_eq (by push_cast; norm_num)
    have := pos i
    rw [hN, inv_pow, Real.sq_sqrt this.le]
    field_simp; ring
  · simp only [hφ]
    exact (H _ _ _ _ (hm0 i) (hk i)).2.trans (hK i)
  · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1 / 4) (by norm_num)
    filter_upwards [(toFinite {√y / 2, -(√y / 2)}).countable.ae_notMem (gaussianReal 0 (1 / 4))]
      with t ht a ha hZ
    simp only [hφ]
    have am : Tendsto (fun i => (a i : ℝ) / m i) atTop (𝓝 (1 / 2)) := by
      have h1 := (hZ.mul s0).add dm
      rw [mul_zero, zero_add] at h1
      refine h1.congr fun i => ?_
      have := pos i
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt (pos i).le]
      field_simp; ring
    have hb (i) : ((m i - a i - k i : ℕ) : ℝ) = m i - a i - k i := by
      have := ha i
      have := hk i
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    refine S.lim m a (fun i => m i - a i - k i) d x t y hm am ?_ hZ ?_ hx fun e => ht ?_
    · have h1 := (am.const_sub 1).sub hk0
      norm_num at h1
      refine (h1.congr fun i => ?_).trans_eq (by norm_num)
      have := pos i
      rw [hb]; field_simp
    · have h1 := (hd.const_mul 2).sub hZ
      rw [mul_zero, zero_sub] at h1
      refine h1.congr fun i => ?_
      rw [hb]; unfold shift; ring
    · have h1 : √y = 2 * |t| := by
        rw [← e, show 4 * t ^ 2 = (2 * |t|) ^ 2 by rw [mul_pow, sq_abs]; ring]
        exact Real.sqrt_sq (by positivity)
      have h2 : √y / 2 = |t| := by linarith
      rw [h2]
      rcases abs_choice t with h | h
      · exact .inl h.symm
      · exact .inr (by simp [h])
  · simp only [hφ]; rfl

end TwoNormal
