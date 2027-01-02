module

public import RegularSecond.Continuous.FarCost

/-! # The geometric gain on shells of small pieces

On shell k, with s = 2^k log n, take d = 2^(k/12). Pieces with
cost ≥ d⁻³ are treated individually, so only log n enters the
region bound. The others together cost a geometric factor d⁻¹.
Throughout u = n^(1/6), and the largest shell has s ≤ 2u². -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Far
open Upper

variable {f : ℝ → ℝ} {n m : ℕ} {L s u κ r τ F T z A : ℝ}

def d (k : ℕ) : ℝ := ((2:ℝ)^(1/12:ℝ))^k

theorem d_one (k : ℕ) : 1 ≤ d k :=
  one_le_pow₀ (one_le_rpow (by norm_num) (by norm_num))

theorem d_pos (k : ℕ) : 0 < d k := zero_lt_one.trans_le (d_one k)

theorem d_pow (k : ℕ) : d k ^ 12 = 2^k := by
  unfold d
  rw [← pow_mul,Nat.mul_comm,pow_mul,← rpow_natCast ((2:ℝ)^(1/12:ℝ)),← rpow_mul (by norm_num)]
  norm_num

theorem geometric : Summable fun k => 1 / d k := by
  have h : 1 < (2:ℝ)^(1/12:ℝ) := one_lt_rpow (by norm_num) (by norm_num)
  simpa only [one_div,d,inv_pow] using
    summable_geometric_of_lt_one (show 0 ≤ ((2:ℝ)^(1/12:ℝ))⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ h)

theorem large_piece (hz : 0 ≤ z) (h : 1 ≤ d m ^ 3 * z)
    (ha : (2^m * L * A * r^2)^3 ≤ 8*z^5) : L * A * r^2 ≤ (2*z)^2 := by
  have hd := d_pos m
  have h1 := h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (d_one m) (by norm_num : (3:ℕ) ≤ 36)) hz)
  rw [← d_pow] at ha
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (sq_nonneg _) ?_
  refine le_of_mul_le_mul_left ?_ (show 0 < d m ^ 36 by positivity)
  calc _ = (d m ^ 12 * L * A * r^2)^3 := by ring
    _ ≤ 8 * z^5 := ha
    _ ≤ 8 * z^5 * (d m ^ 36 * z) := le_mul_of_one_le_right (by positivity) h1
    _ ≤ _ := by nlinarith [show 0 ≤ d m ^ 36 * z^6 by positivity]

theorem small_piece (hz : 0 ≤ z) (h : d m ^ 3 * z ≤ 1)
    (ha : (s * A * r^2)^3 ≤ 8*z^5) : s * A * r^2 * d m ^ 2 ≤ 2*z := by
  have hd := d_pos m
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  calc _ ≤ 8 * z^5 * (d m ^ 2)^3 := by rw [mul_pow];gcongr
    _ = (2*z)^3 * (d m ^ 3 * z)^2 := by ring
    _ ≤ (2*z)^3 * 1 := by gcongr;exact pow_le_one₀ (by positivity) h
    _ = _ := mul_one _

theorem small_shell {I : Finset ℤ} {z : ℤ → ℝ}
    (ha : ∀ i ∈ I, s * (peak f i * pm f i) * r^2 * d m ^ 2 ≤ 2*z i)
    (h : ∑ i ∈ I, z i ≤ τ^2) :
    s * (∑ i ∈ I, peak f i * pm f i) * r^2 ≤ (2*τ/d m)^2 := by
  have hd := d_pos m
  rw [div_pow,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (show 2 * ∑ i ∈ I, z i ≤ (2*τ)^2 by nlinarith)
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum ha

theorem minor_terms (hF : 0 ≤ F) (hL : 1 ≤ L) (hrL : r^2 ≤ L)
    (hu : 1 ≤ u) (hτ : 0 < τ) (he : 2 * L * (5+F)^2 ≤ u * τ^2)
    (hs : 2^m * L ≤ 2*u^2) : r * (5+F) * d m ^ 3 ≤ u * τ := by
  have hp : 0 < u := by linarith
  have hd := d_pos m
  have h : d m ^ 6 ≤ 2*u := by
    rw [← d_pow] at hs
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [← pow_mul]
    exact (le_mul_of_one_le_right (by positivity) hL).trans (hs.trans (by nlinarith))
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  calc _ = r^2 * (5+F)^2 * d m ^ 6 := by ring
    _ ≤ L * (5+F)^2 * (2*u) := by gcongr
    _ = 2*L * (5+F)^2 * u := by ring
    _ ≤ u * τ^2 * u := by gcongr
    _ = _ := by ring

theorem large_error (hF : 0 ≤ F) (hr : 0 < r) (hu : 0 < u)
    (hτ : τ ≤ 1) (he : r * (5+F) * d m ^ 3 ≤ u * τ)
    (hz : 0 ≤ z) (h : 1 ≤ d m ^ 3 * z) : r * (5+F) ≤ u * (2*z) := by
  have hd := d_pos m
  calc _ ≤ r * (5+F) * (d m ^ 3 * z) := le_mul_of_one_le_right (by positivity) h
    _ = r * (5+F) * d m ^ 3 * z := by ring
    _ ≤ u * τ * z := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le hτ) hz]

theorem small_error (hF : 0 ≤ F) (hr : 0 < r) (hu : 0 < u)
    (hτ : 0 < τ) (he : r * (5+F) * d m ^ 3 ≤ u * τ) : r * (5+F) ≤ u * (2*τ/d m) := by
  have hd := d_pos m
  rw [← mul_div_assoc,le_div_iff₀ hd]
  have h1 : d m ≤ d m ^ 3 := by simpa using pow_le_pow_right₀ (d_one m) (by decide : (1:ℕ) ≤ 3)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (he.trans (by nlinarith))

theorem region_bill {I : Finset ℤ} (hu : 1 ≤ u) (hn : (n:ℝ) = u ^ 6)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hs : 0 ≤ s) (hsu : s ≤ 2 * u^2)
    (hF : 0 ≤ F) (hr : 0 < r) (hT : 0 ≤ T)
    (hP : ∑ i ∈ I, pm f i ≤ 1)
    (ha : s * (∑ i ∈ I, peak f i * pm f i) * r^2 ≤ T^2)
    (he : r * (5+F) ≤ u * T) :
    bill f n I s (κ/u^2) F ≤ 2*T / (κ * u ^ 5 * r) := by
  have hu0 : 0 < u := by linarith
  let P := ∑ i ∈ I, pm f i
  let A := ∑ i ∈ I, peak f i * pm f i
  have h1 : √s * √A ≤ T/r := by
    rw [← sqrt_mul hs,sqrt_le_iff]
    exact ⟨by positivity,by rw [div_pow,le_div_iff₀ (by positivity)];exact ha⟩
  have h2 : √s * √P ≤ 2 * u := by
    rw [← sqrt_mul hs,sqrt_le_iff]
    exact ⟨by positivity,(mul_le_of_le_one_right hs hP).trans (by nlinarith)⟩
  have h3 : √s ≤ 2 * u := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h4 : √s * (√A / u ^ 5 + √P / u ^ 7 + 1 / u ^ 10) ≤
      T / r / u^5 + 2 / u^6 + 2 / u^6 := by
    calc _ = √s * √A / u^5 + √s * √P / u^7 + √s / u^10 := by ring
      _ ≤ T/r / u^5 + 2*u / u^7 + (2*u) / u^10 := by gcongr
      _ = T/r / u^5 + 2 / u^6 + 2 / u^9 := by field_simp
      _ ≤ _ := by gcongr;norm_num
  have h5 : F / n ≤ 1/κ * (F/u^6) := by
    rw [hn]
    exact le_mul_of_one_le_left (by positivity) ((le_div_iff₀ hκ).mpr (by linarith))
  have h6 : P / (n ^ 2 * (κ/u^2)) ≤ 1/κ * (1/u^6) := by
    calc _ ≤ 1 / ((u^6)^2 * (κ/u^2)) := by rw [hn];gcongr
      _ = 1/κ * (1/u^10) := by field_simp
      _ ≤ _ := by gcongr;norm_num
  unfold bill
  calc _ ≤ 1/κ * (T / r / u^5 + 2 / u^6 + 2 / u^6) +
        1/κ * (F/u^6) + 1/κ * (1/u^6) := by
          exact add_le_add (add_le_add ((rate_le hu hn hκ hκ1 I s).trans
            (mul_le_mul_of_nonneg_left h4 (by positivity))) h5) h6
    _ ≤ _ := by field_simp;linarith

end OracleCount.RegularSecond.Continuous.Far
