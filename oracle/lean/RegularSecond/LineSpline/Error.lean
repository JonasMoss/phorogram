module

public import RegularSecond.LineSpline.Drift
public import RegularSecond.Spline.Local

/-! # The error of the criterion as an estimate of the loss, up to a common term

Everything about $m_0$ depends on f' only through $A=\int f'^2$, so the facts on [0,1] apply to the
constant function `pr v` $=\sqrt A$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (Ord ord_small menu_ord Ords ords)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {f v d e : ℝ → ℝ} {C c : ℝ} {m n : ℕ}

/-- A function on [0,1] with the same energy. -/
def pr (v : ℝ → ℝ) : ℝ → ℝ := fun _ => √(∫ x, v x ^ 2)

theorem pr_energy (v : ℝ → ℝ) : slopeEnergy (pr v) = ∫ x, v x ^ 2 := by
  have : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  simp only [slopeEnergy, pr, sq_sqrt this]; simp

theorem pr_count (v : ℝ → ℝ) (n : ℕ) : bestCount (pr v) n = lineCount v n := by
  rw [bestCount, lineCount, pr_energy]

/-- f is not flat. -/
theorem Dens.energy_pos (D : Dens U f v C) : 0 < slopeEnergy (pr v) := by
  rw [pr_energy]
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
  have hf (x : ℝ) : f x ≤ 0 := by
    have h1 (h : ℝ) (hh : 0 < h) : f x ≤ 1 / h := by
      have h2 := D.h1.osc_sup D.dom hh x
      rw [← h0, mul_zero] at h2
      have h3 : dev f h x = 0 := by nlinarith [sq_nonneg (dev f h x)]
      rw [dev, sub_eq_zero] at h3
      rw [h3, avg]
      gcongr
      rw [← D.mass]
      exact setIntegral_le_integral D.integrable (.of_forall D.nonneg)
    by_contra hc
    have hc := not_le.mp hc
    have := h1 (2 / f x) (by positivity)
    rw [one_div_div] at this
    linarith
  have := D.mass
  have h2 : ∫ x, f x ≤ 0 := integral_nonpos hf
  linarith

/-- The error of the criterion. r is the random part. -/
def exc (f v d : ℝ → ℝ) (c : ℝ) (e : ℝ → ℝ) (r : ℕ → ℝ) (n m : ℕ) : ℝ :=
  2 * cross f (1 / m) e + 2 * r m - sig v d (gap4 c n) / (6 * bestCount (pr v) n ^ 2)

/-- What is used about a sample. e is the error of the pilot. -/
structure Fine (U : Set ℝ) (f v : ℝ → ℝ) (c τ : ℝ) (n : ℕ) (g d : ℝ → ℝ) (r : ℕ → ℝ) : Prop where
  err : Err U (gap4 c n) f v g d
  slim : nrm d ≤ (n:ℝ) ^ (-(1 / 8) + 1 / 200 : ℝ)
  rand : ∀ m ∈ menu n, |r m| ≤ 2 * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + τ * (fac c n m * spread f (1 / m))

theorem spread_nonneg (f : ℝ → ℝ) (h : ℝ) : 0 ≤ spread f h := integral_nonneg fun _ => abs_nonneg _

theorem spread_le (D : Dens U f v C) {h : ℝ} (hh : 0 < h) : spread f h ≤ 2 := by
  have h1 := integrable_avg (a := 0) hh D.integrable
  have h0 (x : ℝ) : 0 ≤ avg f h 0 x := div_nonneg (mass_nonneg D.nonneg _) hh.le
  calc _ ≤ ∫ x, (f x + avg f h 0 x) := integral_mono (D.integrable.sub h1).abs (D.integrable.add h1)
        fun x => (abs_sub _ _).trans (by rw [abs_of_nonneg (D.nonneg x), abs_of_nonneg (h0 x)])
    _ = _ := by rw [integral_add D.integrable h1, integral_avg hh D.integrable, D.mass]; norm_num

theorem exc_le (D : Dens U f v C) {g : ℝ → ℝ} (E : Err U (gap4 c n) f v g d) (hδ : 0 < gap4 c n)
    (hδ1 : gap4 c n ≤ 1) (hm : 0 < m) (hM : 0 < bestCount (pr v) n) (r : ℕ → ℝ) :
    |exc f v d c (fun x => g x - f x) r n m| ≤
      2 * (rest (∫ x, v x ^ 2) C (gap4 c n) m (nrm d) * (m:ℝ)⁻¹ ^ 2) +
      2 * (|wave v (gap4 c n) m| * (m:ℝ)⁻¹ ^ 2) +
      √(∫ x, v x ^ 2) * (2 * (nrm d + √(2 * C * gap4 c n))) *
        (|(m:ℝ) - bestCount (pr v) n| * ((m:ℝ)⁻¹ * (bestCount (pr v) n)⁻¹ ^ 2 +
          (m:ℝ)⁻¹ ^ 2 * (bestCount (pr v) n)⁻¹)) + 2 * |r m| := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := cross_exp D E hδ hδ1 hm
  have h2 := sig_le D E hδ hδ1
  set M := bestCount (pr v) n
  set a := cross f (1 / m) fun x => g x - f x
  set s := sig v d (gap4 c n)
  have e : exc f v d c (fun x => g x - f x) r n m = 2 * (a - s / (12 * m ^ 2)) +
      s / 6 * ((M - m) * ((m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹)) + 2 * r m := by
    change 2 * a + 2 * r m - s / (6 * M ^ 2) = _
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    ring
  · have hq : 0 ≤ (m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹ := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_sub_comm M]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := abs_nonneg s
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Orders for one n. -/
structure Nums (v : ℝ → ℝ) (c : ℝ) (n : ℕ) : Prop extends Ords (pr v) 0 (Spline.standard one_pos) n where
  pos : 0 < gap4 c n
  le : gap4 c n ≤ 1
  d : Ord n (gap4 c n) c (-(1 / 4))
  di : Ord n (gap4 c n)⁻¹ c⁻¹ (1 / 4)
  fits : ∀ m ∈ OracleCount.RegularSecond.menu n, 1 / (m:ℝ) ≤ gap4 c n

theorem nums (D : Dens U f v C) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, Nums v c n := by
  filter_upwards [ords D.energy_pos 0 one_pos, gap4_ord hc, menu_ord, ord_small 1
    (a := -(1 / 3 - 1 / 100)) (b := -(1 / 4)) (ε := c) (by norm_num) hc]
    with n h1 ⟨h2, h3, h4, h5⟩ h6 h7
  refine ⟨h1, h2, h3, h4, h5, fun m hm => ?_⟩
  have := h7 _ (h6 m hm).2.2
  rwa [one_div]

section
variable (D : Dens U f v C)
include D

theorem rest_ord : ∃ K, ∀ {n m : ℕ} {x : ℝ}, Nums v c n →
    Ord n (m:ℝ)⁻¹ 1 (-(1 / 3 - 1 / 100)) → Ord n x 1 (-(1 / 8) + 1 / 200) →
    Ord n (rest (∫ x, v x ^ 2) C (gap4 c n) m x) K (-(19 / 100)) := by
  have hC := D.mod.pos
  refine ⟨?_, fun {n m x} O hm hx => ?_⟩
  rotate_left
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
    have hn : (0:ℝ) < n := by linarith
    have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
    have a1 := (((k (2 * C) (by positivity)).mul hn O.d).sqrt hn)
    have a2 := ((hm.mul hn O.di).mul hn (k √(∫ x, v x ^ 2) (sqrt_nonneg _)))
    have a3 := (((k (2 * C) (by positivity)).mul hn hm).sqrt hn)
    simp only [rest, one_div, div_eq_mul_inv (m:ℝ)⁻¹]
    exact ((a1.add hn1 a2 (c := -(7 / 100)) (by norm_num) (by norm_num)).mul hn hx).add hn1
      ((k 2 (by norm_num)).mul hn (a3.mul hn ((k 2 (by norm_num)).mul hn
        (hx.add hn1 a1 (c := -(12 / 100)) (by norm_num) (by norm_num))))) (c := -(19 / 100))
      (by norm_num) (by norm_num)

theorem sg_ord : ∃ K, ∀ {n : ℕ} {x : ℝ}, Nums v c n → Ord n x 1 (-(1 / 8) + 1 / 200) →
    Ord n (√(∫ x, v x ^ 2) * (2 * (x + √(2 * C * gap4 c n)))) K (-(12 / 100)) := by
  have hC := D.mod.pos
  refine ⟨√(∫ x, v x ^ 2) * (2 * (1 + √(2 * C * c))), fun {n x} O hx => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have a1 := (((k (2 * C) (by positivity)).mul hn O.d).sqrt hn)
  have r := (k √(∫ x, v x ^ 2) (sqrt_nonneg _)).mul hn ((k 2 (by norm_num)).mul hn
      (hx.add hn1 a1 (c := -(12 / 100)) (by norm_num) (by norm_num)))
  exact r.mono hn1 (by norm_num)

/-- `wave` on the menu (p = 1/3 - 1/100) and near m₀ (p = 1/3). -/
theorem wave_ord (k : ℝ) {p : ℝ} (hp' : p ≤ 1 / 3) :
    ∃ K, ∀ {n m : ℕ}, Nums v c n → m ∈ menu n →
      Ord n (m:ℝ)⁻¹ k (-p) → Ord n |wave v (gap4 c n) m| K (-(p / 2)) := by
  have hC := D.mod.pos
  refine ⟨2 * √(2 * C * k) * √(∫ x, v x ^ 2) + C * c, fun {n m} O hm hmi => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have h1 := wave_uniform D.mod D.dom O.pos O.le (O.menu m hm).1 (O.fits m hm)
  rw [one_div] at h1
  have a1 := ((k 2 (by norm_num)).mul hn (((k (2 * C) (by positivity)).mul hn hmi).sqrt hn)).mul hn
    (k √(∫ x, v x ^ 2) (sqrt_nonneg _))
  have a2 := (k C hC).mul hn O.d
  have := a1.add hn1 a2 (c := -(p / 2)) (by linarith) (by linarith)
  exact ⟨abs_nonneg _, h1.trans this.2⟩

omit D in
/-- The factor of `spread`. -/
theorem fac_ord {k p : ℝ} (O : Nums v c n) (hm : Ord n (m:ℝ)⁻¹ k (-p)) :
    Ord n (fac c n m) (7 * k * c⁻¹ ^ 2) (-p - 1 / 2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hi : Ord n (n:ℝ)⁻¹ 1 (-1) := by simpa using Ord.inv hn one_pos (x := (n:ℝ)) (a := 1) (by simp)
  have e : fac c n m = 7 * (m:ℝ)⁻¹ * (gap4 c n)⁻¹ ^ 2 * (n:ℝ)⁻¹ := by
    rw [fac, one_div, div_eq_mul_inv, div_eq_mul_inv, inv_pow]
  have := (((Ord.const (N := (n:ℝ)) (K := 7) (by norm_num)).mul hn hm).mul hn (O.di.pow hn 2)).mul hn hi
  rw [mul_one] at this
  rw [e]
  exact this.mono hn1 (by push_cast; linarith)
end

end OracleCount.RegularSecond.LineSpline
