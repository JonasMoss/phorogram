import PrunedTree.GoodBasic
import RoughRisk.Slope.Classes
import SquareRisk.Main
import TameRisk.Interface

/-! # One bin of a density with a rough square

For section 6 of `oracle/entries/roughness.md`, Theorem 10. On an interval of length r let v be the squared distance of
f ≥ 0 from its average m, and B the same for f². Then m² v ≤ B and v² ≤ r B. So if v is above the price s m + s²/r, then
the cubes of both parts of the price are at most s² B. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.PrunedTree.Good

variable {f : ℝ → ℝ} {l r : ℝ}

/-- The squared distance of f from its average on a dyadic interval. -/
def rest (f : ℝ → ℝ) (i : ℕ × ℕ) : ℝ := (∫ x in cell i, f x ^ 2) - 2^i.1 * mass f i ^ 2

/-- The squared distance from any constant, here c, is at least the one from the average. -/
theorem dist_const (hlr : l < r) (h1 : IntervalIntegrable f volume l r)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume l r) (c : ℝ) :
    (∫ x in l..r, f x ^ 2) - (∫ x in l..r, f x)^2 / (r-l) ≤ ∫ x in l..r, (f x - c)^2 := by
  have h : 0 < r - l := sub_pos.mpr hlr
  have e := (SharpRisk.int_sub_sq h1 h2 c).2
  rw [e, sub_le_iff_le_add, ← sub_le_iff_le_add', div_eq_mul_inv]
  have : 0 ≤ (r-l) * (c - (∫ x in l..r, f x) / (r-l))^2 := by positivity
  have e2 : (r-l) * (c - (∫ x in l..r, f x) / (r-l))^2 =
      (r-l)*c^2 - 2*c*(∫ x in l..r, f x) + (∫ x in l..r, f x)^2 * (r-l)⁻¹ := by field_simp; ring
  linarith

/-- **The two inequalities.** -/
theorem two_ineq (hlr : l < r) (h0 : ∀ x ∈ Ioc l r, 0 ≤ f x) (h1 : IntervalIntegrable f volume l r)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume l r) (h4 : IntervalIntegrable (fun x => f x ^ 4) volume l r)
    {v m B : ℝ} (hm : m = (∫ x in l..r, f x) / (r-l)) (hv : v = (∫ x in l..r, f x ^ 2) - (∫ x in l..r, f x)^2 / (r-l))
    (hB : B = ∫ x in l..r, (f x ^ 2 - (∫ x in l..r, f x ^ 2) / (r-l))^2) :
    0 ≤ v ∧ m^2 * v ≤ B ∧ v^2 ≤ (r-l) * B := by
  have h : 0 < r - l := sub_pos.mpr hlr
  set q := (∫ x in l..r, f x ^ 2) / (r-l) with hq
  have hv0 : 0 ≤ v := by
    have e := dist_const hlr h1 h2 ((∫ x in l..r, f x) / (r-l))
    have s1 := RoughRisk.sq_int_le h1 h2 hlr
    rw [hv, sub_nonneg, div_le_iff₀ h]; linarith
  have hq0 : 0 ≤ q := div_nonneg (intervalIntegral.integral_nonneg hlr.le fun _ _ => sq_nonneg _) h.le
  have hmq : m^2 ≤ q := by
    have : v = (r-l) * (q - m^2) := by rw [hv, hq, hm]; field_simp
    by_contra hc
    nlinarith [mul_pos h (sub_pos.mpr (not_le.mp hc))]
  set c := √q with hc
  have hc2 : c^2 = q := Real.sq_sqrt hq0
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hd := dist_const hlr h1 h2 c
  rw [← hv] at hd
  have i1 := (SharpRisk.int_sub_sq h1 h2 c).1
  have i2 : IntervalIntegrable (fun x => (f x ^ 2 - q)^2) volume l r := by
    refine ((h4.sub (h2.const_mul (2*q))).add (intervalIntegrable_const (c := q^2))).congr fun x _ => ?_
    ring
  have i3 : IntervalIntegrable (fun x => |f x ^ 2 - q|) volume l r :=
    (h2.sub (intervalIntegrable_const (c := q))).abs
  refine ⟨hv0, ?_, ?_⟩
  · calc m^2 * v ≤ q * ∫ x in l..r, (f x - c)^2 := by gcongr
      _ = ∫ x in l..r, q * (f x - c)^2 := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ x in l..r, (f x ^ 2 - q)^2 := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hlr.le (i1.const_mul _) i2 fun x hx => ?_
          have hx0 := h0 x ⟨hx.1, hx.2.le⟩
          have e : (f x ^ 2 - q)^2 = (f x + c)^2 * (f x - c)^2 := by rw [← hc2]; ring
          rw [e, ← hc2]
          gcongr; linarith
      _ = B := hB.symm
  · have a1 : v ≤ ∫ x in l..r, |f x ^ 2 - q| := by
      refine hd.trans (intervalIntegral.integral_mono_on_of_le_Ioo hlr.le i1 i3 fun x hx => ?_)
      have hx0 := h0 x ⟨hx.1, hx.2.le⟩
      have e : f x ^ 2 - q = (f x - c) * (f x + c) := by rw [← hc2]; ring
      rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ f x + c), ← sq_abs, pow_two]
      gcongr
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hx0, abs_of_nonneg hc0])
    have a2 := RoughRisk.sq_int_le i3 (by simpa only [sq_abs] using i2) hlr
    simp only [sq_abs] at a2
    rw [← hB] at a2
    exact (pow_le_pow_left₀ hv0 a1 2).trans a2

/-- The cubes of both parts of the price of a bin that is cut. -/
theorem cube_price {s m v B d : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hd : 0 < d) (h1 : m^2 * v ≤ B) (h2 : v^2 ≤ d⁻¹ * B)
    (h : s * m + s^2 * d < v) : (s * m)^3 ≤ s^2 * B ∧ (s^2 * d)^3 ≤ s^2 * B := by
  have hy : 0 ≤ s * m := by positivity
  have hx : 0 < s^2 * d := by positivity
  constructor
  · have a1 : m^2 * (s * m) ≤ B := (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)).trans h1
    calc _ = s^2 * (m^2 * (s * m)) := by ring
      _ ≤ _ := by gcongr
  · have a1 : (s^2 * d)^2 ≤ d⁻¹ * B := (pow_le_pow_left₀ hx.le (by linarith) 2).trans h2
    calc _ = s^2 * (d * (s^2*d)^2) := by ring
      _ ≤ s^2 * (d * (d⁻¹ * B)) := by gcongr
      _ = _ := by field_simp

/-! ### Dyadic intervals -/

open SquareRisk (QDens)

theorem _root_.OracleCount.SquareRisk.QDens.int_one (h : QDens f) : IntegrableOn f (Ioc 0 1) := h.memLp.integrable one_le_two

theorem _root_.OracleCount.SquareRisk.QDens.int_two (h : QDens f) : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1) := h.memLp.integrable_sq

theorem _root_.OracleCount.SquareRisk.QDens.int_four (h : QDens f) : IntegrableOn (fun x => f x ^ 4) (Ioc 0 1) := by
  have h1 := (integrable_norm_rpow_iff h.meas.aestronglyMeasurable (by norm_num) (by norm_num)).mpr h.four
  refine Integrable.congr h1 (ae_of_all _ fun x => ?_)
  change ‖f x‖ ^ (4:ENNReal).toReal = f x ^ 4
  rw [Real.norm_of_nonneg (h.nonneg x), show (4:ENNReal).toReal = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

open TameRisk (L2Dens)

theorem _root_.OracleCount.TameRisk.L2Dens.int_one (h : L2Dens f) : IntegrableOn f (Ioc 0 1) := h.two.integrable one_le_two

theorem _root_.OracleCount.TameRisk.L2Dens.int_two (h : L2Dens f) : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1) :=
  h.two.integrable_sq

theorem _root_.OracleCount.SquareRisk.QDens.l2 (h : QDens f) : L2Dens f := ⟨h.meas, h.nonneg, h.memLp, h.mass⟩

/-- The squared distance of f² from its average on a dyadic interval. -/
def wild (f : ℝ → ℝ) (i : ℕ × ℕ) : ℝ := SharpRisk.bias (SquareRisk.sq f) ((i.2:ℝ) / 2^i.1) (((i.2:ℝ)+1) / 2^i.1)

/-- The two inequalities for a dyadic interval. The integral of f need not be 1. -/
theorem rest_ineq_of (h0 : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ f x) (i1 : IntegrableOn f (Ioc 0 1))
    (i2 : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1)) (i4 : IntegrableOn (fun x => f x ^ 4) (Ioc 0 1)) {j k : ℕ}
    (hk : k < 2^j) : 0 ≤ rest f (j,k) ∧ 0 ≤ wild f (j,k) ∧
    (2^j * mass f (j,k))^2 * rest f (j,k) ≤ wild f (j,k) ∧ rest f (j,k)^2 ≤ (2^j)⁻¹ * wild f (j,k) := by
  have h2 : (0:ℝ) < 2^j := by positivity
  have hlr : (k:ℝ)/2^j < ((k:ℝ)+1)/2^j := by gcongr; linarith
  have hs : Ioc ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) ⊆ Ioc 0 1 := cell_sub hk
  have hi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) : IntervalIntegrable g volume ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le).mpr (hg.mono_set hs)
  have e0 : ((k:ℝ)+1)/2^j - (k:ℝ)/2^j = (2^j)⁻¹ := by ring
  have e1 : mass f (j,k) = ∫ x in (k:ℝ)/2^j..((k:ℝ)+1)/2^j, f x := (intervalIntegral.integral_of_le hlr.le).symm
  have e2 : ∫ x in cell (j,k), f x ^ 2 = ∫ x in (k:ℝ)/2^j..((k:ℝ)+1)/2^j, f x ^ 2 :=
    (intervalIntegral.integral_of_le hlr.le).symm
  have hz {y : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1) : IntervalIntegrable (fun x => f x ^ 2) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr (i2.mono_set (Ioc_subset_Ioc_right h1))
  have hr1 : ((k:ℝ)+1)/2^j ≤ 1 := (div_le_one h2).mpr (by exact_mod_cast hk)
  have e3 : wild f (j,k) = ∫ x in (k:ℝ)/2^j..((k:ℝ)+1)/2^j,
      (f x ^ 2 - (∫ x in (k:ℝ)/2^j..((k:ℝ)+1)/2^j, f x ^ 2) / (((k:ℝ)+1)/2^j - (k:ℝ)/2^j))^2 := by
    rw [← intervalIntegral.integral_interval_sub_left (hz (by positivity) hr1) (hz (by positivity) (hlr.le.trans hr1))]
    rfl
  have := two_ineq (m := 2^j * mass f (j,k)) (v := rest f (j,k)) hlr (fun x hx => h0 x (hs hx)) (hi i1)
    (hi i2) (hi i4) (by rw [e0, e1, div_inv_eq_mul, mul_comm])
    (by rw [rest, e0, e2, e1, div_inv_eq_mul, mul_comm]) e3
  rw [e0] at this
  exact ⟨this.1, SharpRisk.bias_nonneg hlr.le, this.2⟩

theorem rest_ineq (h : QDens f) {j k : ℕ} (hk : k < 2^j) : 0 ≤ rest f (j,k) ∧ 0 ≤ wild f (j,k) ∧
    (2^j * mass f (j,k))^2 * rest f (j,k) ≤ wild f (j,k) ∧ rest f (j,k)^2 ≤ (2^j)⁻¹ * wild f (j,k) :=
  rest_ineq_of (fun x _ => h.nonneg x) h.int_one h.int_two h.int_four hk

/-- **The price of a bin that is cut** is at most 2 (log n / n)^(2/3) times b(f²)^(2/3). -/
theorem price_cut (h : QDens f) {n j k : ℕ} (hk : k < 2^j) {s : ℝ} (hs : Real.log n / n = s) (h0 : 0 < s)
    (hc : price f n (j,k) < rest f (j,k)) : price f n (j,k) ≤ 2 * s^(2/3:ℝ) * wild f (j,k)^(1/3:ℝ) := by
  obtain ⟨-, hw, h1, h2⟩ := rest_ineq h hk
  have hm := mass_nonneg (fun x _ => h.nonneg x) hk
  have e : price f n (j,k) = s * (2^j * mass f (j,k)) + s^2 * 2^j := by rw [price, ← hs]; ring
  rw [e] at hc ⊢
  obtain ⟨h3, h4⟩ := cube_price h0 (by positivity) (by positivity) h1 h2 hc
  have key {y : ℝ} (h5 : y^3 ≤ s^2 * wild f (j,k)) : y ≤ s^(2/3:ℝ) * wild f (j,k)^(1/3:ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (h5.trans_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast hw]
    norm_num
  linarith [key h3, key h4]

/-- The squared distance of a dyadic interval is the one of its halves and the squared coefficient. -/
theorem rest_split (h : L2Dens f) {j k : ℕ} (hk : k < 2^j) :
    rest f (j,k) = coef f (j,k)^2 + (rest f (j+1, 2*k) + rest f (j+1, 2*k+1)) := by
  have e1 := mass_split h.int_one hk
  have e2 : ∫ x in cell (j,k), f x ^ 2 = (∫ x in cell (j+1, 2*k), f x ^ 2) + ∫ x in cell (j+1, 2*k+1), f x ^ 2 :=
    mass_split h.int_two hk
  simp only [rest]
  rw [e1, e2, coef, mul_pow, Real.sq_sqrt (by positivity), pow_succ]; ring

end OracleCount.PrunedTree.Good
