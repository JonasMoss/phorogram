module

public import SquareRisk.Facts.Levels

/-! # Lemma 5

The roughness of f² at x is at most A³ on [c,e], and the intervals in question lie in [c,e]. Then
`stepSum` and `falseSum` are at most a constant times A² (1 + log(1 + 3A²)) and A². -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f : ℝ → ℝ} {c e A x : ℝ} {K m j : ℕ}

/-- cnt, rel and toll in the units of `step_point`. -/
theorem units (K : ℕ) (hm : 0 < m) {M w a : ℝ} (hM : M = (m:ℝ)^(1/3:ℝ)) (hw : w = (1/2)^j)
    (ha : a = (∫ y in (lo j x)..(lo j x + w), f y)/w) : cnt f m j x = M^3*(w*a) ∧
      rel f m j x = a/(M*w) ∧ toll f K m j x = K*(1 + Real.log (1 + a/(M*w)))*a/M^3 := by
  obtain ⟨h3, -, h4⟩ := pow_third m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM0 : 0 < M := by rw [hM]; positivity
  have hw0 : 0 < w := by rw [hw]; positivity
  rw [← hM] at h3 h4
  have e1 : cnt f m j x = M^3*(w*a) := by
    rw [cnt, h3, ← hw, ha]; field_simp
  have e2 : rel f m j x = a/(M*w) := by
    rw [rel, e1, ← h4, ← hw]; field_simp
  refine ⟨e1, e2, ?_⟩
  rw [toll, e2, e1, ← hw, ← h3]
  field_simp

/-- **Lemma 5, the sum S.** -/
theorem step_sum (h : Nice f) (hL : Leb (sq f) x) (hA : 0 < A) (hF : Flat (sq f) c e (A^3) x)
    (hm : 0 < m) (hK : 0 < K) (hI : ∀ j, start K m ≤ j → c ≤ lo j x ∧ lo j x + (1/2)^j ≤ e) :
    stepSum f K m x ≤ ENNReal.ofReal (72*K*(1 + Real.log (1 + 3*A^2))*A^2) := by
  set M := (m:ℝ)^(1/3:ℝ) with hM
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM0 : 0 < M := by positivity
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hx := h.nonneg x
  have hlog := Real.log_nonneg (by nlinarith [sq_nonneg A] : 1 ≤ 1 + 3*A^2)
  set C := 4*(K:ℝ)*(1 + Real.log (1 + 3*A^2))*A^2
  have hC : 0 ≤ C := by positivity
  have hA2 : √A^2 = A := Real.sq_sqrt hA.le
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  refine le_trans (tsum_le_tsum fun j => ?_) ((both_sum (t := f x/(M*A^2)) (s := 1/(M*√A)) hC hC
    (by positivity) (by positivity)).trans_eq (by congr 1; simp only [C]; ring))
  have t1 := two_nonneg (by positivity : 0 ≤ f x/(M*A^2)*2^j)
  have t2 := two_nonneg (by positivity : 0 ≤ 1/(M*√A)*√2^j)
  split_ifs with hj
  swap
  · exact zero_le
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨i1, i2⟩ := hI j hj
  set w : ℝ := (1/2)^j with hw
  have hw0 : 0 < w := by positivity
  have hwj : w * 2^j = 1 := by rw [hw, ← mul_pow]; norm_num
  obtain ⟨a1, a2, a3, a4⟩ := interval h hL hA hF hw0 i1 i2 (lo_lt j x).le (le_hi j x) rfl
  rw [(units (f := f) (x := x) K hm hM hw rfl).2.2, ← (pow_third m).2.1, ← hM]
  have hs : (1/(M*√A)*√2^j)^2*(M^2*A*w) = 1 := by
    have e1 : (√2^j)^2 = 2^j := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [mul_pow, e1, div_pow, mul_pow, hA2, one_pow]
    calc _ = w*2^j := by field_simp
      _ = 1 := hwj
  have := step_point hA hK' hM0 hw0 a1 hx (lineErr_nonneg hw0.le) a2 a3 a4 (by positivity) hs
  have e1 : f x/(M*w*A^2) = f x/(M*A^2)*2^j := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(f x*M*A^2)) * hwj
  have e2 : M^2*2^j = M^2/w := by
    rw [eq_div_iff hw0.ne', mul_assoc, mul_comm (2^j), hwj, mul_one]
  rw [e1] at this
  rw [e2, ← mul_add]
  exact this

/-- **Lemma 5, the sum F.** -/
theorem false_sum (h : Nice f) (hx1 : x ∈ Ioc (0:ℝ) 1) (hL : Leb (sq f) x) (hA : 1 ≤ A)
    (hF : Flat (sq f) 0 1 (A^3) x) (hm : 0 < m) : falseSum f m x ≤ ENNReal.ofReal (48*A^2) := by
  set M := (m:ℝ)^(1/3:ℝ) with hM
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM0 : 0 < M := by positivity
  have hx := h.nonneg x
  refine le_trans (tsum_le_tsum fun j => ?_) ((both_sum (a := 2) (b := 3*A^2) (t := f x/M)
    (s := 1/M) zero_le_two (by positivity) (by positivity) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (by nlinarith)))
  refine ENNReal.ofReal_le_ofReal ?_
  set w : ℝ := (1/2)^j with hw
  have hw0 : 0 < w := by positivity
  have hwj : w * 2^j = 1 := by rw [hw, ← mul_pow]; norm_num
  obtain ⟨a1, a2, a3, a4⟩ := interval h hL (by linarith) hF hw0 (lo_nonneg j hx1.1)
    (hi_le j hx1.2) (lo_lt j x).le (le_hi j x) rfl
  obtain ⟨u1, u2, -⟩ := units (f := f) (x := x) 1 hm hM hw rfl
  rw [u1, u2]
  have hs : (1/M*√2^j)^2*(M^2*w) = 1 := by
    have e1 : (√2^j)^2 = 2^j := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [mul_pow, e1, div_pow, one_pow]
    calc _ = w*2^j := by field_simp
      _ = 1 := hwj
  have := false_point hA hM0 hw0 a1 hx a4 (by positivity) hs
  have e1 : f x/(M*w) = f x/M*2^j := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(f x*M)) * hwj
  rw [e1] at this
  exact this

end OracleCount.SquareRisk.Facts
