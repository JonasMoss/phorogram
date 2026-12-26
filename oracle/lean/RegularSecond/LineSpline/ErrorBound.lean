module

public import RegularSecond.LineSpline.Error
public import RegularSecond.Select.Localize

/-! # Bounds for the error of the criterion

On the menu it is a small multiple of the risk. Near m₀ it is $O(n^{-5/6})$ plus a small multiple of
$|m-m_0|$, and it is $o(\sqrt{m_0}/(n\sqrt{\log n}))$ when also `wave` is small. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (Ord ord_small menu_ord Ords ords below_gap)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {f v : ℝ → ℝ} {C c τ : ℝ} {m n : ℕ}

theorem Fine.nrm_ord {g d : ℝ → ℝ} {r : ℕ → ℝ} (F : Fine U f v c τ n g d r) :
    Ord n (nrm d) 1 (-(1 / 8) + 1 / 200) := ⟨sqrt_nonneg _, by rw [one_mul]; exact F.slim⟩

/-- The bound for r with orders. -/
theorem Fine.rand_ord {g d : ℝ → ℝ} {r : ℕ → ℝ} (F : Fine U f v c τ n g d r) (D : Dens U f v C)
    (O : Nums v c n) (hτ : τ ∈ Icc (0:ℝ) 1) (hm : m ∈ menu n) {k p q : ℝ} (hmi : Ord n (m:ℝ)⁻¹ k (-p))
    (h1 : -(5 / 6 + 1 / 100) ≤ q) (h2 : -p - 1 / 2 ≤ q) :
    Ord n |r m| (2 + 7 * k * c⁻¹ ^ 2 * 2) q := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast (O.menu m hm).1
  have b1 := fac_ord O hmi
  have b2 : Ord n (spread f (1 / m)) 2 0 := ⟨spread_nonneg _ _, by
    rw [rpow_zero, mul_one]; exact spread_le D (by positivity)⟩
  have b3 := b1.mul hn b2
  have b4 : Ord n (2 * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)) 2 (-(5 / 6 + 1 / 100)) := ⟨by positivity, le_rfl⟩
  have b5 := b4.add hn1 b3 (c := q) h1 (by linarith)
  refine ⟨abs_nonneg _, (F.rand m hm).trans (le_trans ?_ b5.2)⟩
  have := mul_le_mul_of_nonneg_right hτ.2 b3.1
  linarith

/-- `exc_le` with orders. -/
theorem exc_ord (D : Dens U f v C) {Kr Kw Ks Kd Kx k a q w d₀ x r₀ : ℝ} (O : Nums v c n)
    {g d : ℝ → ℝ} {r : ℕ → ℝ} (F : Fine U f v c τ n g d r) (hm : m ∈ menu n)
    (h1 : Ord n (rest (∫ x, v x ^ 2) C (gap4 c n) m (nrm d)) Kr (-(19 / 100)))
    (h2 : Ord n |wave v (gap4 c n) m| Kw w)
    (h3 : Ord n (√(∫ x, v x ^ 2) * (2 * (nrm d + √(2 * C * gap4 c n)))) Ks (-(12 / 100)))
    (h4 : Ord n |(m:ℝ) - bestCount (pr v) n| Kd d₀) (hi : Ord n (m:ℝ)⁻¹ k (-q)) (hq : q ≤ 1 / 3)
    (h5 : Ord n x Kx r₀)
    (ha : a = ((slopeEnergy (pr v) / 6) ^ (1/3 : ℝ))⁻¹)
    (r1 : -(19 / 100) - 2 * q ≤ r₀) (r2 : w - 2 * q ≤ r₀) (r3 : -(12 / 100) + d₀ - 2 * q - 1 / 3 ≤ r₀) :
    |exc f v d c (fun x => g x - f x) r n m| ≤ (2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) +
      Ks * (Kd * (k * a ^ 2 + k ^ 2 * a)) + 2 * Kx) * (n:ℝ) ^ r₀ + (2 * |r m| - 2 * x) := by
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
  have b4 := two.mul hn h5
  have := ((b1.add hn1 b2 (c := r₀) (by push_cast; linarith) (by push_cast; linarith)).add hn1 b3
    (c := r₀) le_rfl (by linarith)).add hn1 b4 (c := r₀) le_rfl (by linarith)
  have h6 := exc_le D F.err O.pos O.le hm0 O.Mpos r
  linarith [this.2]

section
variable (D : Dens U f v C) (hc : 0 < c) (hτ : τ ∈ Icc (0:ℝ) 1)
include D hc

include hτ in
/-- **On the menu.** -/
theorem exc_menu {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n : ℕ in atTop, ∀ g d r, Fine U f v c τ n g d r →
    ∀ m ∈ menu n, |exc f v d c (fun x => g x - f x) r n m| ≤ κ * smoothRisk (pr v) n m := by
  have hA := D.energy_pos
  obtain ⟨Kr, h1⟩ := rest_ord (c := c) D
  obtain ⟨Kw, h2⟩ := wave_ord (c := c) D 1 (p := 1 / 3 - 1 / 100) (by norm_num)
  obtain ⟨Ks, h3⟩ := sg_ord (c := c) D
  set a := (slopeEnergy (pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  filter_upwards [nums D hc, menu_ord, ord_small (2 * (Kr * 1 ^ 2) + 2 * (Kw * 1 ^ 2) +
      Ks * ((1 + a) * (1 * a⁻¹ ^ 2 + 1 ^ 2 * a⁻¹)) + 2 * (2 + 7 * 1 * c⁻¹ ^ 2 * 2)) (a := -(75 / 100))
      (b := -(2 / 3)) (ε := κ * a) (by norm_num) (by positivity)] with n O h4 h5 g d r F m hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hm0, hmu, hmi⟩ := h4 m hm
  have hd : Ord n |(m:ℝ) - bestCount (pr v) n| (1 + a) (1 / 3 + 1 / 100) := by
    have := hmu.add hn1 O.M (c := 1 / 3 + 1 / 100) le_rfl (by norm_num)
    refine ⟨abs_nonneg _, le_trans ?_ this.2⟩
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos O.Mpos]
  have h6 := exc_ord D O F hm (h1 O hmi F.nrm_ord) (h2 O hm hmi)
    (h3 O F.nrm_ord) hd hmi (by norm_num) (F.rand_ord D O hτ hm hmi (q := -(75 / 100)) (by norm_num)
      (by norm_num)) (a := a⁻¹) rfl (by norm_num) (by norm_num) (by norm_num)
  rw [sub_self, add_zero] at h6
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

include hτ in
/-- **Near m₀.** -/
theorem exc_near : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ g d r, Fine U f v c τ n g d r →
    ∀ m, CloseTo (pr v) n m → |exc f v d c (fun x => g x - f x) r n m| ≤ K * (n:ℝ) ^ (-(5 / 6) : ℝ) +
      K * (n:ℝ) ^ (-(112 / 100) : ℝ) * |(m:ℝ) - bestCount (pr v) n| := by
  have hA := D.energy_pos
  set a := (slopeEnergy (pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  obtain ⟨Kr, h1⟩ := rest_ord (c := c) D
  obtain ⟨Kw, h2⟩ := wave_ord (c := c) D (2 * a⁻¹) (p := 1 / 3) le_rfl
  obtain ⟨Ks, h3⟩ := sg_ord (c := c) D
  set k := 2 * a⁻¹
  set Kx := 2 + 7 * k * c⁻¹ ^ 2 * 2
  refine ⟨|2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) + 2 * Kx| + |Ks * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)|,
    by positivity, ?_⟩
  filter_upwards [nums D hc] with n O g d r F m hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hmm, hmi⟩ := O.close m hm
  obtain ⟨hm0, hmi1⟩ := O.menu m hmm
  have two : Ord (n:ℝ) 2 2 0 := Ord.const (by norm_num)
  have b1 := two.mul hn ((h1 O hmi1 F.nrm_ord).mul hn (hmi.pow hn 2))
  have b2 := two.mul hn ((h2 O hmm hmi).mul hn (hmi.pow hn 2))
  have b3 := (h3 O F.nrm_ord).mul hn ((hmi.mul hn (O.Mi.pow hn 2)).add hn1
    ((hmi.pow hn 2).mul hn O.Mi) (c := -1) (by norm_num) (by norm_num))
  have b4 := two.mul hn (F.rand_ord D O hτ hmm hmi (q := -(5 / 6)) (by norm_num) (by norm_num))
  have b5 := (b1.add hn1 b2 (c := -(5 / 6)) (by norm_num) (by norm_num)).add hn1 b4
    (c := -(5 / 6)) le_rfl (by norm_num)
  have h8 := exc_le D F.err O.pos O.le hm0 O.Mpos r
  rw [show (-(12 / 100) + -1 : ℝ) = -(112 / 100) by norm_num] at b3
  set P := (n:ℝ) ^ (-(5 / 6) : ℝ)
  set Q := (n:ℝ) ^ (-(112 / 100) : ℝ)
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have c1 := mul_le_mul_of_nonneg_right (le_abs_self (2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) + 2 * Kx)) hP
  have c2 := mul_le_mul_of_nonneg_right (le_abs_self (Ks * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹))) hQ
  have c3 := mul_le_mul_of_nonneg_right (b3.2.trans c2) (abs_nonneg ((m:ℝ) - bestCount (pr v) n))
  have c4 := b5.2.trans c1
  set T := |2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) + 2 * Kx|
  set W := |Ks * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)|
  have c5 : 0 ≤ W * P := by positivity
  have c6 : 0 ≤ T * Q * |(m:ℝ) - bestCount (pr v) n| := by positivity
  refine h8.trans ?_
  nlinarith

/-- **Where `wave` is small.** If $\tau\ne0$ the L¹ distances must be $o(1/\sqrt{\log n})$. -/
theorem exc_off (hτ : τ ∈ Icc (0:ℝ) 1) (K₀ : ℝ) (hL : ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    CloseTo (pr v) n m → τ * spread f (1 / m) ≤ η / √(log n)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ g d r, Fine U f v c τ n g d r → ∀ m ∈ window (pr v) (1 / 20) n,
      |wave v (gap4 c n) m| ≤ K₀ * (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) →
        2 * |exc f v d c (fun x => g x - f x) r n m| ≤ η * Gap.gapScale (pr v) n := by
  have hA := D.energy_pos
  set a := (slopeEnergy (pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  have hsa : 0 < √a := sqrt_pos.mpr ha
  obtain ⟨Kr, h1⟩ := rest_ord (c := c) D
  obtain ⟨Ks, h3⟩ := sg_ord (c := c) D
  set k := 2 * a⁻¹ with hk
  have hk0 : 0 < k := by positivity
  set Kf := 7 * k * c⁻¹ ^ 2 with hKf
  have hKf0 : 0 < Kf := by positivity
  filter_upwards [nums D hc, window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4),
    ord_small (2 * (Kr * k ^ 2) + 2 * (K₀ * k ^ 2) + Ks * (a ^ (4/5 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) +
      2 * 2) (a := -(5 / 6 + 1 / 100)) (b := -(5 / 6 + 1 / 200)) (ε := 1) (by norm_num) one_pos,
    below_gap hA (show 0 < η / 2 by positivity), hL (η * √a / (8 * Kf)) (by positivity)]
    with n O h4 h5 h6 h7 g d r F m hm hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hcl := h4 m hm
  obtain ⟨hmm, hmi⟩ := O.close m hcl
  obtain ⟨hm0, hmi1⟩ := O.menu m hmm
  have hd : Ord n |(m:ℝ) - bestCount (pr v) n| (a ^ (4/5 : ℝ)) (4 / 15) := by
    refine ⟨abs_nonneg _, (mem_window.mp hm).trans_eq ?_⟩
    rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num
  have b4 : Ord n (2 * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)) 2 (-(5 / 6 + 1 / 100)) := ⟨by positivity, le_rfl⟩
  have h8 := exc_ord D O F hmm (h1 O hmi1 F.nrm_ord)
    ⟨abs_nonneg _, hw⟩ (h3 O F.nrm_ord) hd hmi le_rfl b4 (a := a⁻¹) rfl
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := F.rand m hmm
  set S := (2 * (Kr * k ^ 2) + 2 * (K₀ * k ^ 2) + Ks * (a ^ (4/5 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) +
      2 * 2) * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)
  have h10 : S ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 200) : ℝ) := by
    rcases le_total 0 S with h | h
    · simpa using h5 S ⟨h, le_rfl⟩
    · exact h.trans (by positivity)
  have h11 : τ * (fac c n m * spread f (1 / m)) ≤ η / 8 * Gap.gapScale (pr v) n := by
    have o := fac_ord O hmi
    rw [show (-(1 / 3) - 1 / 2 : ℝ) = -(5 / 6) by norm_num, ← hKf] at o
    have e : Gap.gapScale (pr v) n = √a * (n:ℝ) ^ (-(5 / 6) : ℝ) / √(log n) := by
      rw [Spline.five_sixths hA O.one, Gap.gapScale, ← mul_assoc, mul_inv_cancel₀ hsa.ne', one_mul, div_div]
    calc _ = fac c n m * (τ * spread f (1 / m)) := by ring
      _ ≤ (Kf * (n:ℝ) ^ (-(5 / 6) : ℝ)) * (η * √a / (8 * Kf) / √(log n)) :=
          mul_le_mul o.2 (h7 m hcl) (mul_nonneg hτ.1 (spread_nonneg _ _)) (o.1.trans o.2)
      _ = _ := by rw [e]; field_simp
  linarith
end

end OracleCount.RegularSecond.LineSpline
