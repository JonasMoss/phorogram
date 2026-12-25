module

public import RegularSecond.Upper.Xi
public import RegularSecond.Upper.Local

/-! # The cost of one region in units of the target

All powers of n are powers of u = n^{1/6}. The target is √(log n)/u⁵. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

variable {f f' : ℝ → ℝ} {n : ℕ} {I : Finset ℤ} {i : ℤ} {u κ s L : ℝ}

theorem rate_le (hu : 1 ≤ u) (hn : (n:ℝ) = u ^ 6) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (I : Finset ℤ) (s : ℝ) : rate f n I s (κ / u ^ 2) ≤
      1 / κ * (√s * (√(∑ i ∈ I, peak f i * pm f i) / u ^ 5 + √(∑ i ∈ I, pm f i) / u ^ 7 +
        1 / u ^ 10)) := by
  have hu0 : 0 < u := by linarith
  have e1 : √(n:ℝ) = u ^ 3 := by
    rw [hn, show u ^ 6 = (u ^ 3) ^ 2 by ring, sqrt_sq (by positivity)]
  have e2 : κ / u ≤ √(κ / u ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow]
    gcongr
    nlinarith
  unfold rate
  set sA := √(∑ i ∈ I, peak f i * pm f i)
  set sP := √(∑ i ∈ I, pm f i)
  have hA : 0 ≤ sA := sqrt_nonneg _
  have hP : 0 ≤ sP := sqrt_nonneg _
  have t1 : sA / (n * √(κ / u ^ 2)) ≤ 1 / κ * (sA / u ^ 5) := by
    calc _ ≤ sA / (n * (κ / u)) := by
          have : (0:ℝ) < n := by rw [hn]; positivity
          gcongr
      _ = _ := by rw [hn]; field_simp
  have t2 : sP / (n * √n * (κ / u ^ 2)) = 1 / κ * (sP / u ^ 7) := by rw [e1, hn]; field_simp
  have t3 : 1 / ((n:ℝ) ^ 2 * (κ / u ^ 2)) = 1 / κ * (1 / u ^ 10) := by rw [hn]; field_simp
  rw [t2, t3]
  calc _ ≤ √s * (1 / κ * (sA / u ^ 5) + 1 / κ * (sP / u ^ 7) + 1 / κ * (1 / u ^ 10)) := by gcongr
    _ = _ := by ring

theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)
  nlinarith [sq_sqrt hx, sq_sqrt hy]

/-- What `region_bound` gives for a region, up to the constant. -/
def bill (f : ℝ → ℝ) (n : ℕ) (I : Finset ℤ) (s H Φ : ℝ) : ℝ :=
  rate f n I s H + Φ / n + (∑ i ∈ I, pm f i) / (n ^ 2 * H)

theorem sqrt_le_amgm {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) : √y ≤ 1 / t + t * y := by
  have h1 : √y ^ 2 = y := sq_sqrt hy
  have h2 : 0 ≤ (√t * √y - 1 / √t) ^ 2 := sq_nonneg _
  have h3 : √t ^ 2 = t := sq_sqrt ht.le
  have h4 : 0 < √t := sqrt_pos.mpr ht
  have h5 : (√t * √y - 1 / √t) ^ 2 = t * y - 2 * √y + 1 / t := by
    have : (√t * √y - 1 / √t) ^ 2 = √t ^ 2 * √y ^ 2 - 2 * √y + 1 / √t ^ 2 := by field_simp; ring
    rw [this, h1, h3]
  have := sqrt_nonneg y
  linarith

/-- A large piece. -/
theorem bill_large (hf : Density f f') (hu : 1 ≤ u) (hn : (n:ℝ) = u ^ 6) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hL : 1 ≤ L) (hi : lg i ≤ u ^ 4) (h : 1 ≤ size f i * lg i) :
    bill f n {i} L (κ / u ^ 2) (peak f i) ≤
      √L / (κ * u ^ 5) * (9 * cost f f' i + 2 * pm f i) := by
  have hu0 : 0 < u := by linarith
  have hP := pm_nonneg hf i
  have hz := cost_nonneg hf i
  have hr := rate_le (f := f) hu hn hκ hκ1 {i} L
  simp only [Finset.sum_singleton] at hr
  have h1 : √(peak f i * pm f i) ≤ 2 * cost f f' i := size_large hf h
  have h2 : 1 ≤ 2 * u ^ 4 * cost f f' i := (one_le_large hf h).trans (by gcongr)
  have h3 : root i ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hu0.le ?_
    rw [root_pow]; exact hi
  have h4 : peak f i ≤ 3 * u * cost f f' i := (peak_large hf h).trans (by gcongr)
  have h5 : √(pm f i) ≤ u ^ 2 * (2 * cost f f' i + pm f i) := by
    have a1 := sqrt_le_amgm hP (show 0 < u ^ 2 by positivity)
    have a2 : 1 / u ^ 2 ≤ u ^ 2 * (2 * cost f f' i) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hsL : 1 ≤ √L := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
  set z := cost f f' i
  set P := pm f i
  have h6 : √(peak f i * P) / u ^ 5 + √P / u ^ 7 + 1 / u ^ 10 ≤ (6 * z + P) / u ^ 5 := by
    have b1 : √P / u ^ 7 ≤ (2 * z + P) / u ^ 5 := by
      calc _ ≤ u ^ 2 * (2 * z + P) / u ^ 7 := by gcongr
        _ = _ := by field_simp
    have b2 : 1 / u ^ 10 ≤ 2 * z / u ^ 5 := by
      calc _ ≤ 2 * u ^ 4 * z / u ^ 10 := by gcongr
        _ = 2 * z / u ^ 6 := by field_simp
        _ ≤ _ := by gcongr; norm_num
    calc _ ≤ 2 * z / u ^ 5 + (2 * z + P) / u ^ 5 + 2 * z / u ^ 5 := by gcongr
      _ = _ := by ring
  have h7 : peak f i / n ≤ √L / (κ * u ^ 5) * (3 * z) := by
    calc _ ≤ 3 * u * z / u ^ 6 := by rw [hn]; gcongr
      _ = 1 / (1 * u ^ 5) * (3 * z) := by field_simp
      _ ≤ _ := by gcongr
  have h8 : P / (n ^ 2 * (κ / u ^ 2)) ≤ √L / (κ * u ^ 5) * P := by
    calc _ = 1 / (κ * u ^ 10) * P := by rw [hn]; field_simp
      _ ≤ _ := by gcongr; norm_num
  unfold bill
  simp only [Finset.sum_singleton]
  calc _ ≤ 1 / κ * (√L * ((6 * z + P) / u ^ 5)) + √L / (κ * u ^ 5) * (3 * z) +
        √L / (κ * u ^ 5) * P := by
        gcongr
        exact hr.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- A shell of small pieces. Here e is the extra term of the first shell. -/
theorem bill_small (hf : Density f f') (hu : 1 ≤ u) (hn : (n:ℝ) = u ^ 6) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hL : 1 ≤ L) (hLu : L ≤ 3 * u ^ 2) (hs : s ≤ 3 * u ^ 4) (hs0 : 0 ≤ s) {F z e : ℝ} (hF : 0 ≤ F)
    (hz : 0 ≤ z) (he : 0 ≤ e) (h : s * ∑ i ∈ I, peak f i * pm f i ≤ 4 * z + L * e) :
    bill f n I s (κ / u ^ 2) F ≤ √L / (κ * u ^ 5) *
      ((7 + 2 * F) / L + 4 * z + 3 * ∑ i ∈ I, pm f i + √e) := by
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by linarith
  have hr := rate_le (f := f) hu hn hκ hκ1 I s
  have hP : 0 ≤ ∑ i ∈ I, pm f i := Finset.sum_nonneg fun i _ => pm_nonneg hf i
  set A := ∑ i ∈ I, peak f i * pm f i
  set P := ∑ i ∈ I, pm f i
  set l := √L
  have hl2 : l ^ 2 = L := sq_sqrt hL0.le
  have hl1 : 1 ≤ l := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
  have hl0 : 0 < l := by linarith
  have hlu : l ≤ 2 * u := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsu : √s ≤ 2 * u ^ 2 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith [pow_pos hu0 4]⟩
  have am {y : ℝ} (hy : 0 ≤ y) : √y ≤ l * (1 / L + y) := by
    refine (sqrt_le_amgm hy hl0).trans (le_of_eq ?_)
    rw [← hl2]; field_simp
  have h1 : √s * √A ≤ l * (1 / L + 4 * z + √e) := by
    rw [← sqrt_mul hs0]
    calc _ ≤ √(4 * z + L * e) := sqrt_le_sqrt h
      _ ≤ √(4 * z) + √(L * e) := sqrt_add_le (by positivity) (by positivity)
      _ ≤ l * (1 / L + 4 * z) + l * √e := by
          gcongr
          · exact am (by positivity)
          · rw [sqrt_mul hL0.le]
      _ = _ := by ring
  have h2 : √s * √P ≤ 2 * u ^ 2 * (l * (1 / L + P)) := by gcongr; exact am hP
  have h3 : √s ≤ l * (4 / L) * u ^ 5 := by
    have : l * (4 / L) = 4 / l := by rw [← hl2]; field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hl0]
    have e2 : u ^ 3 ≤ u ^ 5 := pow_le_pow_right₀ hu (by norm_num)
    calc √s * l ≤ 2 * u ^ 2 * (2 * u) := by gcongr
      _ = 4 * u ^ 3 := by ring
      _ ≤ _ := by gcongr
  have h4 : F / n ≤ l / (κ * u ^ 5) * (2 * F / L) := by
    have e1 : l / (κ * u ^ 5) * (2 * F / L) = 2 * F / (κ * u ^ 5 * l) := by
      rw [← hl2]; field_simp
    rw [e1, hn, div_le_div_iff₀ (by positivity) (by positivity)]
    calc F * (κ * u ^ 5 * l) ≤ F * (1 * u ^ 5 * (2 * u)) := by gcongr
      _ = _ := by ring
  have h5 : P / (n ^ 2 * (κ / u ^ 2)) ≤ l / (κ * u ^ 5) * P := by
    calc _ = 1 / (κ * u ^ 10) * P := by rw [hn]; field_simp
      _ ≤ _ := by gcongr; norm_num
  have h6 : √s * (√A / u ^ 5 + √P / u ^ 7 + 1 / u ^ 10) ≤
      l * (7 / L + 4 * z + 2 * P + √e) / u ^ 5 := by
    calc _ = √s * √A / u ^ 5 + √s * √P / u ^ 7 + √s / u ^ 10 := by ring
      _ ≤ l * (1 / L + 4 * z + √e) / u ^ 5 + 2 * u ^ 2 * (l * (1 / L + P)) / u ^ 7 +
          l * (4 / L) * u ^ 5 / u ^ 10 := by gcongr
      _ = _ := by field_simp; ring
  unfold bill
  calc _ ≤ 1 / κ * (l * (7 / L + 4 * z + 2 * P + √e) / u ^ 5) + l / (κ * u ^ 5) * (2 * F / L) +
        l / (κ * u ^ 5) * P := by
        gcongr
        exact hr.trans (by gcongr)
    _ = _ := by field_simp; ring

end OracleCount.RegularSecond.Upper
