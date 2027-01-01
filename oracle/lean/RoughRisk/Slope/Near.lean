module

public import RoughRisk.Slope.Cover

/-! # Near a flat point f is close to its value there

At a flat Lebesgue point x, shrink an interval around x to x by halving. The means change by a
geometric series. So ∫_I (f - f x)² ≤ 17 K² |I|³, and f is Lipschitz on the set of these points. -/

open MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f : ℝ → ℝ} {M c e K x y l r a b : ℝ}

/-- The mean of f on (l,r]. -/
def avg (f : ℝ → ℝ) (l r : ℝ) : ℝ := (prim f r - prim f l) / (r - l)

/-- The means over the intervals around x go to f x, if they shrink by halving. -/
def Leb (f : ℝ → ℝ) (x : ℝ) : Prop := ∀ l r, l < r → l ≤ x → x ≤ r →
  Tendsto (fun i : ℕ => avg f (x - (x-l)/2^i) (x + (r-x)/2^i)) atTop (𝓝 (f x))

theorem ae_leb (h : BDens f M) : ∀ᵐ x, Leb f x := by
  have hi : LocallyIntegrable f volume := fun x =>
    ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), by
      have := h.int (x-1) (x+1)
      rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at this⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hi 1] with x hx l r hlr hl hr
  have h2 : Tendsto (fun i : ℕ => (r-l)/2/(2:ℝ)^i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => ?_⟩
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
        (by norm_num)).const_mul ((r-l)/2)
      simpa [div_eq_mul_inv] using this
    · have := sub_pos.mpr hlr
      simp only [mem_Ioi]; positivity
  have h3 := hx (l := atTop) (fun i : ℕ => x + ((r-x) - (x-l))/2/2^i) (fun i => (r-l)/2/(2:ℝ)^i) h2
    (Eventually.of_forall fun i => by
      rw [Real.closedBall_eq_Icc]
      have h4 : 0 ≤ (x-l)/2^i := div_nonneg (by linarith) (by positivity)
      have h5 : 0 ≤ (r-x)/2^i := div_nonneg (by linarith) (by positivity)
      have e1 : x + ((r-x) - (x-l))/2/2^i - 1 * ((r-l)/2/(2:ℝ)^i) = x - (x-l)/2^i := by ring
      have e2 : x + ((r-x) - (x-l))/2/2^i + 1 * ((r-l)/2/(2:ℝ)^i) = x + (r-x)/2^i := by ring
      rw [e1, e2]; exact ⟨by linarith, by linarith⟩)
  refine h3.congr fun i => ?_
  have e1 : x + ((r-x) - (x-l))/2/2^i - ((r-l)/2/(2:ℝ)^i) = x - (x-l)/2^i := by ring
  have e2 : x + ((r-x) - (x-l))/2/2^i + ((r-l)/2/(2:ℝ)^i) = x + (r-x)/2^i := by ring
  have h6 : x - (x-l)/2^i ≤ x + (r-x)/2^i := by
    have : 0 ≤ (r-l)/2^i := div_nonneg (by linarith) (by positivity)
    have e3 : x + (r-x)/2^i - (x - (x-l)/2^i) = (r-l)/2^i := by ring
    linarith
  rw [Real.closedBall_eq_Icc, e1, e2, setAverage_eq, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h6, ← h.prim_sub, smul_eq_mul, avg]
  exact (div_eq_inv_mul _ _).symm

/-- The means on an interval and on a part of it. -/
theorem avg_sub_sq (h : BDens f M) (h1 : l ≤ a) (h2 : a < b) (h3 : b ≤ r) :
    (b-a) * (avg f a b - avg f l r)^2 ≤ bias f l r := by
  have h4 : ∫ y in a..b, (f y - avg f l r)^2 ≤ bias f l r :=
    intervalIntegral.integral_mono_interval h1 h2.le h3 (ae_of_all _ fun _ => sq_nonneg _)
      (h.sq_int _ _ _)
  rw [h.sq_dist h2] at h4
  have h5 := bias_nonneg (f := f) h2.le
  have h6 := sub_pos.mpr h2
  have h7 : (prim f b - prim f a - avg f l r * (b-a))^2/(b-a) =
      (b-a) * (avg f a b - avg f l r)^2 := by
    rw [avg, avg]; field_simp
  linarith

/-- The mean is close to the value at a flat point. -/
theorem avg_near (h : BDens f M) (hK : 0 ≤ K) (hF : Flat f c e K x) (hL : Leb f x) (hc : c ≤ l)
    (hlr : l < r) (he : r ≤ e) (hl : l ≤ x) (hr : x ≤ r) : |avg f l r - f x| ≤ 4*K*(r-l) := by
  have h0 := sub_pos.mpr hlr
  have h1 := dist_le_of_le_geometric_two_of_tendsto₀ (C := 4*K*(r-l)) (fun i : ℕ => ?_) (hL l r hlr hl hr)
  · simpa [Real.dist_eq] using h1
  have hp : (0:ℝ) < 2^i := by positivity
  have e1 : (x-l)/2^(i+1) = (x-l)/2^i/2 := by rw [pow_succ]; field_simp
  have e2 : (r-x)/2^(i+1) = (r-x)/2^i/2 := by rw [pow_succ]; field_simp
  have h4 : 0 ≤ (x-l)/2^i := div_nonneg (by linarith) hp.le
  have h5 : 0 ≤ (r-x)/2^i := div_nonneg (by linarith) hp.le
  have h4' : (x-l)/2^i ≤ x-l := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  have h5' : (r-x)/2^i ≤ r-x := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  have e3 : (x-l)/2^i + (r-x)/2^i = (r-l)/2^i := by ring
  have h6 : 0 < (r-l)/2^i := by positivity
  rw [e1, e2, Real.dist_eq, abs_sub_comm]
  have h7 := avg_sub_sq (f := f) h (l := x - (x-l)/2^i) (a := x - (x-l)/2^i/2)
    (b := x + (r-x)/2^i/2) (r := x + (r-x)/2^i) (by linarith) (by linarith) (by linarith)
  have h8 := hF (x - (x-l)/2^i) (x + (r-x)/2^i) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have e4 : 4*K*(r-l)/2/2^i = 2*K*((r-l)/2^i) := by ring
  rw [e4]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  set δ := (r-l)/2^i
  rw [show x + (r-x)/2^i/2 - (x - (x-l)/2^i/2) = δ/2 by linarith] at h7
  rw [show x + (r-x)/2^i - (x - (x-l)/2^i) = δ by linarith] at h8
  have h9 := h7.trans h8
  refine le_of_mul_le_mul_left (h9.trans ?_) (half_pos h6)
  have : 0 ≤ K^2*δ^3 := by positivity
  nlinarith

/-- **f is close to f x in the mean square, near a flat point x.** -/
theorem sq_near (h : BDens f M) (hK : 0 ≤ K) (hF : Flat f c e K x) (hL : Leb f x) (hc : c ≤ l)
    (hlr : l < r) (he : r ≤ e) (hl : l ≤ x) (hr : x ≤ r) :
    ∫ y in l..r, (f y - f x)^2 ≤ 17*K^2*(r-l)^3 := by
  have h0 := sub_pos.mpr hlr
  have h1 := avg_near h hK hF hL hc hlr he hl hr
  have h2 := hF l r hc hlr he hl hr
  rw [h.sq_dist hlr]
  have h3 : (prim f r - prim f l - f x * (r-l))^2/(r-l) = (r-l) * (avg f l r - f x)^2 := by
    rw [avg]; field_simp
  have h4 : (avg f l r - f x)^2 ≤ (4*K*(r-l))^2 := by
    rw [← sq_abs]; gcongr
  have h5 := mul_le_mul_of_nonneg_left h4 h0.le
  rw [h3]
  nlinarith

/-- f is Lipschitz on the set of flat Lebesgue points. -/
theorem flat_lip (h : BDens f M) (hK : 0 ≤ K) (hx : x ∈ Ioo c e) (hy : y ∈ Ioo c e)
    (hFx : Flat f c e K x) (hLx : Leb f x) (hFy : Flat f c e K y) (hLy : Leb f y) (hxy : x < y) :
    |f x - f y| ≤ 8*K*(y-x) := by
  have h1 := avg_near h hK hFx hLx hx.1.le hxy hy.2.le le_rfl hxy.le
  have h2 := avg_near h hK hFy hLy hx.1.le hxy hy.2.le hxy.le le_rfl
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end OracleCount.RoughRisk
