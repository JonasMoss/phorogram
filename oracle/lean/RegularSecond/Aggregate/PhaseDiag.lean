module

public import RegularSecond.Aggregate.PhaseDiagL1
public import RegularSecond.Spline.RhoLikely

/-! # The random terms on the whole menu -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Spline (Ord ord_small tailSum tailSum_ord menu_ord)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline.Shift

variable {U Ω : Set ℝ} {f v : ℝ → ℝ} {k : ℕ → ℝ → ℝ → ℝ} {C c : ℝ}

theorem rho_menu_scaled_at (a : ℕ → ℝ) (D : Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ z : ℝ, 1 ≤ z →
    sampleLaw f n {X | ¬ |Shift.rhoOut (a m) f (1 / m) (k n) X| ≤ z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) ∧
    sampleLaw f n {X | ¬ |(∑ i, dq (a m) (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread (a m) f (1 / m)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) := by
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  have hC := D.mod.pos
  have hF := top_pos v
  set F := top v
  obtain ⟨L, hL⟩ := tailSum_ord (Kb := 7 * 1 * c⁻¹ ^ 2) (KR := F * (48 * 1 ^ 2 * c⁻¹ ^ 3))
    (KV := F * (1 ^ 2 * (196 * C * c))) (Ks := 1 * (196 * C * c))
  refine ⟨L, ?_⟩
  have hB := ord_small (3 * √(F * (48 * 1 ^ 2 * c⁻¹ ^ 3)) + 6 * 1 ^ 2 * c⁻¹ ^ 3)
    (a := 1 / 12 + 2 / 100) (b := 1 / 6 - 1 / 100) (ε := 1 / 4) (by norm_num) (by norm_num)
  filter_upwards [gap4_ord hc, menu_ord, eventually_ge_atTop 1, hB] with n ⟨hδ, hδ1, hJ, hJi⟩ h2 h3 hB m hm z hz
  have hz0 : 0 < z := by linarith
  obtain ⟨hm0, hmu, hmi⟩ := h2 m hm
  have hn0 : 0 < n := h3
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h3
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hh : (0:ℝ) < 1 / m := by positivity
  rw [← one_div] at hmi
  have K := K n hn0
  obtain ⟨p, p1, p2⟩ := exists_proj P hδ D.h1.sq
  have H : Proj univ (gap4 c n) f p := ⟨p1, p2⟩
  have hfac : fac c n m = 7 * (1 / m) / gap4 c n ^ 2 / n := rfl
  set δ := gap4 c n
  set h := (1:ℝ) / m
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have ob : Ord n (7 * h / δ ^ 2 : ℝ) (7 * 1 * c⁻¹ ^ 2) (1 / 6 + 1 / 100) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact (((k 7 (by norm_num)).mul hn hmi).mul hn (hJi.pow hn 2)).mono hn1 (by norm_num)
  have oR : Ord n (F * (48 * h ^ 2 / δ ^ 3) : ℝ) (F * (48 * 1 ^ 2 * c⁻¹ ^ 3)) (1 / 12 + 2 / 100) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact ((k F hF.le).mul hn (((k 48 (by norm_num)).mul hn (hmi.pow hn 2)).mul hn (hJi.pow hn 3))).mono
      hn1 (by norm_num)
  have oV : Ord n (F * (h ^ 2 * (196 * C * δ)) : ℝ) (F * (1 ^ 2 * (196 * C * c))) (-(11 / 12) + 2 / 100) :=
    ((k F hF.le).mul hn ((hmi.pow hn 2).mul hn ((k (196 * C) (by positivity)).mul hn hJ))).mono
      hn1 (by norm_num)
  have os : Ord n (h * (196 * C * δ) : ℝ) (1 * (196 * C * c)) (-(7 / 12) + 1 / 100) :=
    (hmi.mul hn ((k (196 * C) (by positivity)).mul hn hJ)).mono hn1 (by norm_num)
  have oJ : Ord n (6 * h ^ 2 / δ ^ 3 : ℝ) (6 * 1 ^ 2 * c⁻¹ ^ 3) (1 / 12 + 2 / 100) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact (((k 6 (by norm_num)).mul hn (hmi.pow hn 2)).mul hn (hJi.pow hn 3)).mono hn1 (by norm_num)
  set t := (1 / 4 : ℝ) * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have oT : Ord n t⁻¹ 4 (5 / 6 + 1 / 100) := by
    have := Ord.inv hn (by norm_num : (0:ℝ) < 1 / 4) (x := t) (a := -(5 / 6 + 1 / 100)) le_rfl
    rw [neg_neg] at this
    simpa using this
  have oB := hB _ (((k 3 (by norm_num)).mul hn (oR.sqrt hn)).add hn1 oJ (c := 1 / 12 + 2 / 100)
    (by norm_num) le_rfl)
  have hsq : √(h * (196 * C * δ)) ^ 2 = h * (196 * C * δ) := sq_sqrt (by positivity)
  have oE := hL hn1 ht0 ob oR oV (s := √(h * (196 * C * δ))) (by rw [hsq]; exact os) oT
  have scaled : tailSum n (7*h/δ^2) (F*(48*h^2/δ^3)) (F*(h^2*(196*C*δ))) √(h*(196*C*δ)) (z*t)
      ≤ L * (n:ℝ)^(-(42/100):ℝ) / z^4 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right oE.2 (by positivity))
    unfold tailSum
    exact le_of_eq (by simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]; ring)
  have key := Shift.rho_tail D K H hδ hh (Or.inr rfl : Aligned univ (a m)) hδ1 hn0 (mul_pos hz0 ht0) rfl rfl rfl rfl
  have key2 := diag_tail D K hδ hh (a m) hn0 (mul_pos hz0 ht0) rfl
  set b := 7 * h / δ ^ 2
  set R := F * (48 * h ^ 2 / δ ^ 3)
  set V := F * (h ^ 2 * (196 * C * δ))
  set s := √(h * (196 * C * δ))
  have hR0 : 0 ≤ R := oR.1
  have hV0 : 0 ≤ V := oV.1
  have h5 : 1 / 4 * (n:ℝ) ^ (1 / 6 - 1 / 100 : ℝ) / n = t := by
    rw [ht, mul_div_assoc, ← rpow_sub_one hn.ne']; norm_num
  have h6 := div_le_div_of_nonneg_right oB hn.le
  rw [h5, add_div] at h6
  have h7 : 0 ≤ 3 * √R / n := by positivity
  have h8 : 0 ≤ 6 * h ^ 2 / δ ^ 3 / n := by positivity
  have h9 : (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) = 4 * t := by rw [ht]; ring
  rw [h9]
  have hzt := mul_le_mul_of_nonneg_right hz ht0.le
  have T1 : 0 ≤ 16 * (n:ℝ) ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) /
      (n ^ 2) ^ 4 / (z*t) ^ 4 := by positivity
  have T2 : 0 ≤ (4 * (9 * b ^ 2) ^ 2 / (n:ℝ) ^ 2 + 12 * (3 * b) ^ 2 * (9 * b ^ 2) / n ^ 3) / (n * (z*t)) ^ 4 := by
    positivity
  have T3 : 0 ≤ (4 * V ^ 2 / (n:ℝ) ^ 2 + 12 * s ^ 2 * V / n ^ 3) / (z*t) ^ 4 := by positivity
  constructor
  · refine (measure_mono fun X hX => ?_).trans (key.trans ?_)
    · have := not_le.mp hX
      exact lt_of_le_of_lt (by linarith) this
    · rw [← ENNReal.ofReal_add T1 T3]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ scaled)
      rw [tailSum]; linarith
  · refine (measure_mono fun X hX => ?_).trans (key2.trans ?_)
    · have := not_le.mp hX
      refine lt_of_le_of_lt ?_ this
      have e : (6 * h ^ 2 / δ ^ 3 + b * spread (a m) f h) / n = 6 * h ^ 2 / δ ^ 3 / n + fac c n m * spread (a m) f h := by
        rw [hfac]; ring
      rw [e]; linarith
    · refine ENNReal.ofReal_le_ofReal (le_trans ?_ scaled)
      have : (4 * (b ^ 2) ^ 2 / (n:ℝ) ^ 2 + 12 * b ^ 2 * b ^ 2 / n ^ 3) / (n * (z*t)) ^ 4 ≤
          (4 * (9 * b ^ 2) ^ 2 / (n:ℝ) ^ 2 + 12 * (3 * b) ^ 2 * (9 * b ^ 2) / n ^ 3) / (n * (z*t)) ^ 4 := by
        have hb0 : 0 ≤ b := ob.1
        gcongr <;> nlinarith [sq_nonneg b]
      rw [tailSum]; linarith

/-- **On the whole menu.** -/
theorem rho_rate (a : ℕ → ℝ) (D : Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) : ∃ L : ℝ,
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ ∀ m ∈ menu n,
    |rhoOut (a m) f (1 / m) (k n) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) ∧
    |(∑ i, dq (a m) (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread (a m) f (1 / m)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(7 / 100) : ℝ)) := by
  obtain ⟨L, hL⟩ := rho_menu_scaled_at a D hc K
  have h1 := menu_tail (f := f) (A := fun n m z X => |rhoOut (a m) f (1 / m) (k n) X| ≤
    z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)) (hL.mono fun n h m hm z hz => (h m hm z hz).1)
  have h2 := menu_tail (f := f) (A := fun n m z X => |(∑ i, dq (a m) (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread (a m) f (1 / m))
    (hL.mono fun n h m hm z hz => (h m hm z hz).2)
  refine ⟨2 * |L|, ?_⟩
  filter_upwards [h1,h2] with n ha hb
  have hsum := (measure_union_le _ _).trans (add_le_add (ha 1 le_rfl) (hb 1 le_rfl))
  refine (measure_mono ?_).trans (hsum.trans ?_)
  · simp only [one_mul]
    intro X hX
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hX fun m hm => ⟨h.1 m hm,h.2 m hm⟩
  · rw [mul_assoc,two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    simp

theorem rho_likely (a : ℕ → ℝ) (D : Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) : Likely f fun n X => ∀ m ∈ menu n,
    |rhoOut (a m) f (1 / m) (k n) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) ∧
    |(∑ i, dq (a m) (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread (a m) f (1 / m) := by
  obtain ⟨L,hL⟩ := rho_rate a D hc K
  exact tendsto_measure_of_le (u := fun n : ℕ => L * (n:ℝ) ^ (-(7 / 100) : ℝ))
    (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul L) hL

theorem spread_le (a : ℝ) (D : Dens univ f v C) {h : ℝ} (hh : 0 < h) : spread a f h ≤ 2 := by
  have h1 := integrable_avg (a := a) hh D.integrable
  have h0 (x : ℝ) : 0 ≤ avg f h a x := div_nonneg (mass_nonneg D.nonneg _) hh.le
  calc _ ≤ ∫ x, (f x + avg f h a x) := integral_mono (D.integrable.sub h1).abs (D.integrable.add h1)
        fun x => (abs_sub _ _).trans (by rw [abs_of_nonneg (D.nonneg x), abs_of_nonneg (h0 x)])
    _ = _ := by rw [integral_add D.integrable h1, integral_avg hh D.integrable, D.mass]; norm_num

theorem spread_nonneg (a : ℝ) (f : ℝ → ℝ) (h : ℝ) : 0 ≤ spread a f h :=
  integral_nonneg fun _ => abs_nonneg _

end OracleCount.RegularSecond.LineSpline.Shift
