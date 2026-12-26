module

public import RegularSecond.Spline.Error

/-! # The three bounds for `exc` -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {R : Resolution} {f f' v : ℝ → ℝ} {A C c : ℝ} {m n J : ℕ}

/-- A good sample for the random part. -/
def Fine (f : ℝ → ℝ) (R : Resolution) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  dnorm f (R.count n) (gc (R.count n) X) ≤ (n:ℝ) ^ (-(1 / 8) + 1 / 200 : ℝ) ∧
  ∀ m ∈ menu n, |rho f m (err f (R.count n) X) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)

theorem fine_likely (hf : UnitDensity f f') (hc : 0 < c) : Likely f fun _ X => Fine f (standard hc) X := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  exact (dnorm_likely hf.toUnitH1 h hp hc).and (rho_likely hf hc)

theorem dnorm_ord {X : Fin n → ℝ} (h : Fine f R X) :
    Ord n (dnorm f (R.count n) (gc (R.count n) X)) 1 (-(1 / 8) + 1 / 200) :=
  ⟨sqrt_nonneg _, by rw [one_mul]; exact h.1⟩

theorem rho_ord {X : Fin n → ℝ} (h : Fine f R X) (hm : m ∈ menu n) :
    Ord n |rho f m (err f (R.count n) X) X| 1 (-(5 / 6 + 1 / 100)) :=
  ⟨abs_nonneg _, by rw [one_mul]; exact h.2 m hm⟩

/-- `exc_le` with orders. -/
theorem exc_ord (h : Slope v A C) (hp : Prim f v) {Kr Kw Ks Kd k a q w d r : ℝ}
    (O : Ords f' C R n) {X : Fin n → ℝ} (hX : Fine f R X) (hm : m ∈ menu n)
    (h1 : Ord n (rest A C (R.count n) m (dnorm f (R.count n) (gc (R.count n) X))) Kr (-(19 / 100)))
    (h2 : Ord n |wave v (R.count n) m| Kw w)
    (h3 : Ord n (√A * (2 * (dnorm f (R.count n) (gc (R.count n) X) + √(C / R.count n)))) Ks (-(12 / 100)))
    (h4 : Ord n |(m:ℝ) - bestCount f' n| Kd d) (hi : Ord n (m:ℝ)⁻¹ k (-q)) (hq : q ≤ 1 / 3)
    (ha : a = ((slopeEnergy f' / 6) ^ (1/3 : ℝ))⁻¹)
    (r1 : -(19 / 100) - 2 * q ≤ r) (r2 : w - 2 * q ≤ r) (r3 : -(12 / 100) + d - 2 * q - 1 / 3 ≤ r)
    (r4 : -(5 / 6 + 1 / 100) ≤ r) :
    |exc f f' v (R.count n) m X| ≤ (2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) +
      Ks * (Kd * (k * a ^ 2 + k ^ 2 * a)) + 2 * 1) * (n:ℝ) ^ r := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hm0 := (O.menu m hm).1
  have two : Ord (n:ℝ) 2 2 0 := Ord.const (by norm_num)
  have hI := O.Mi
  rw [← ha] at hI
  have b1 := two.mul hn (h1.mul hn (hi.pow hn 2))
  have b2 := two.mul hn (h2.mul hn (hi.pow hn 2))
  have b3 := h3.mul hn (h4.mul hn ((hi.mul hn (hI.pow hn 2)).add hn1 ((hi.pow hn 2).mul hn hI)
    (c := -2 * q - 1 / 3) (by push_cast; linarith) (by push_cast; linarith)))
  have b4 := two.mul hn (rho_ord hX hm)
  have := ((b1.add hn1 b2 (c := r) (by push_cast; linarith) (by push_cast; linarith)).add hn1 b3
    (c := r) le_rfl (by linarith)).add hn1 b4 (c := r) le_rfl (by linarith)
  exact (exc_le h hp O.cell hm0 O.Mpos X).trans this.2

section
variable (hA : 0 < slopeEnergy f') (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (R : Resolution)
include hA h hp

/-- **On the menu.** -/
theorem exc_menu {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Fine f R X →
    ∀ m ∈ menu n, |exc f f' v (R.count n) m X| ≤ κ * smoothRisk f' n m := by
  obtain ⟨Kr, h1⟩ := rest_ord (A := slopeEnergy f') (R := R) h.pos
  obtain ⟨Kw, h2⟩ := wave_ord (R := R) h.pos hA 1 (p := 1 / 3 - 1 / 100) le_rfl (by norm_num)
  obtain ⟨Ks, h3⟩ := sg_ord (A := slopeEnergy f') (R := R) h.pos
  set a := (slopeEnergy f' / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  filter_upwards [resolution_ords hA C R, menu_ord, ord_small (2 * (Kr * 1 ^ 2) + 2 * (Kw * 1 ^ 2) +
      Ks * ((1 + a) * (1 * a⁻¹ ^ 2 + 1 ^ 2 * a⁻¹)) + 2 * 1) (a := -(75 / 100)) (b := -(2 / 3))
      (ε := κ * a) (by norm_num) (by positivity)] with n O h4 h5 X hX m hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hm0, hmu, hmi⟩ := h4 m hm
  have hd : Ord n |(m:ℝ) - bestCount f' n| (1 + a) (1 / 3 + 1 / 100) := by
    have := hmu.add hn1 O.M (c := 1 / 3 + 1 / 100) le_rfl (by norm_num)
    refine ⟨abs_nonneg _, le_trans ?_ this.2⟩
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos O.Mpos]
  have h6 := exc_ord h hp O hX hm (h1 O hmi (dnorm_ord hX)) (h2 h O hm0 hmi)
    (h3 O (dnorm_ord hX)) hd hmi (by norm_num) (a := a⁻¹) rfl (r := -(75 / 100))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (h5 _ ⟨abs_nonneg _, h6⟩).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have h7 := gap_nonneg hA (n := n) (by exact_mod_cast hn) (x := (m:ℝ)) (by exact_mod_cast hm0)
  rw [gap, floorRisk, bestCount_eq hA] at h7
  have e : 3 / 2 * (a * (n:ℝ) ^ (1/3 : ℝ)) / n = 3 / 2 * (a * (n:ℝ) ^ (-(2/3) : ℝ)) := by
    rw [show (-(2/3) : ℝ) = 1 / 3 - 1 by norm_num, rpow_sub_one hn.ne']; ring
  rw [e] at h7
  have : 0 ≤ a * (n:ℝ) ^ (-(2/3) : ℝ) := by positivity
  linarith

/-- **Near m₀.** -/
theorem exc_near : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Fine f R X →
    ∀ m, CloseTo f' n m → |exc f f' v (R.count n) m X| ≤ K * (n:ℝ) ^ (-(5 / 6) : ℝ) +
      K * (n:ℝ) ^ (-(112 / 100) : ℝ) * |(m:ℝ) - bestCount f' n| := by
  set a := (slopeEnergy f' / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  obtain ⟨Kr, h1⟩ := rest_ord (A := slopeEnergy f') (R := R) h.pos
  obtain ⟨Kw, h2⟩ := wave_ord (R := R) h.pos hA (2 * a⁻¹) (p := 1 / 3) (by norm_num) le_rfl
  obtain ⟨Ks, h3⟩ := sg_ord (A := slopeEnergy f') (R := R) h.pos
  set k := 2 * a⁻¹
  refine ⟨|2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) + 2 * 1| + |Ks * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)|,
    by positivity, ?_⟩
  filter_upwards [resolution_ords hA C R] with n O X hX m hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hmm, hmi⟩ := O.close m hm
  obtain ⟨hm0, hmi1⟩ := O.menu m hmm
  have two : Ord (n:ℝ) 2 2 0 := Ord.const (by norm_num)
  have b1 := two.mul hn ((h1 O hmi1 (dnorm_ord hX)).mul hn (hmi.pow hn 2))
  have b2 := two.mul hn ((h2 h O hm0 hmi).mul hn (hmi.pow hn 2))
  have b3 := (h3 O (dnorm_ord hX)).mul hn ((hmi.mul hn (O.Mi.pow hn 2)).add hn1
    ((hmi.pow hn 2).mul hn O.Mi) (c := -1) (by norm_num) (by norm_num))
  have b4 := two.mul hn (rho_ord hX hmm)
  have b5 := (b1.add hn1 b2 (c := -(5 / 6)) (by norm_num) (by norm_num)).add hn1 b4
    (c := -(5 / 6)) le_rfl (by norm_num)
  have h8 := exc_le h hp O.cell hm0 O.Mpos X
  rw [show (-(12 / 100) + -1 : ℝ) = -(112 / 100) by norm_num] at b3
  set P := (n:ℝ) ^ (-(5 / 6) : ℝ)
  set Q := (n:ℝ) ^ (-(112 / 100) : ℝ)
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have c1 := mul_le_mul_of_nonneg_right (le_abs_self (2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) + 2 * 1)) hP
  have c2 := mul_le_mul_of_nonneg_right (le_abs_self (Ks * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹))) hQ
  have c3 := mul_le_mul_of_nonneg_right (b3.2.trans c2) (abs_nonneg ((m:ℝ) - bestCount f' n))
  have c4 := b5.2.trans c1
  set T := |2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) + 2 * 1|
  set U := |Ks * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)|
  have c5 : 0 ≤ U * P := by positivity
  have c6 : 0 ≤ T * Q * |(m:ℝ) - bestCount f' n| := by positivity
  refine h8.trans ?_
  nlinarith

/-- **Where `wave` is small.** -/
theorem exc_off (K₀ : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Fine f R X →
    ∀ m ∈ window f' (1 / 20) n, |wave v (R.count n) m| ≤ K₀ * (n:ℝ) ^ (-(1 / 6 + 1 / 120) : ℝ) →
      |exc f f' v (R.count n) m X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 200) : ℝ) := by
  set a := (slopeEnergy f' / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  obtain ⟨Kr, h1⟩ := rest_ord (A := slopeEnergy f') (R := R) h.pos
  obtain ⟨Ks, h3⟩ := sg_ord (A := slopeEnergy f') (R := R) h.pos
  set k := 2 * a⁻¹
  filter_upwards [resolution_ords hA C R, window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4),
    ord_small (2 * (Kr * k ^ 2) + 2 * (K₀ * k ^ 2) + Ks * (a ^ (4/5 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) +
      2 * 1) (a := -(5 / 6 + 1 / 120)) (b := -(5 / 6 + 1 / 200)) (ε := 1) (by norm_num) one_pos]
    with n O h4 h5 X hX m hm hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hmm, hmi⟩ := O.close m (h4 m hm)
  obtain ⟨hm0, hmi1⟩ := O.menu m hmm
  have hd : Ord n |(m:ℝ) - bestCount f' n| (a ^ (4/5 : ℝ)) (4 / 15) := by
    refine ⟨abs_nonneg _, (mem_window.mp hm).trans_eq ?_⟩
    rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num
  have h6 := exc_ord h hp O hX hmm (h1 O hmi1 (dnorm_ord hX))
    ⟨abs_nonneg _, hw⟩ (h3 O (dnorm_ord hX)) hd hmi le_rfl (a := a⁻¹) rfl
    (r := -(5 / 6 + 1 / 120)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h5 _ ⟨abs_nonneg _, h6⟩
end

end OracleCount.RegularSecond.Spline
