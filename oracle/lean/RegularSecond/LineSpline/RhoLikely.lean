module

public import RegularSecond.LineSpline.Diag
public import RegularSecond.Spline.RhoLikely

/-! # The random terms on the whole menu -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Spline (Ord ord_small tailSum tailSum_ord menu_ord)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {f v : ℝ → ℝ} {k : ℕ → ℝ → ℝ → ℝ} {C c : ℝ}

/-- The knot spacing. -/
def gap4 (c : ℝ) (n : ℕ) : ℝ := c * (n:ℝ) ^ (-(1 / 4) : ℝ)

theorem gap4_ord (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, 0 < gap4 c n ∧ gap4 c n ≤ 1 ∧
    Ord n (gap4 c n) c (-(1 / 4)) ∧ Ord n (gap4 c n)⁻¹ c⁻¹ (1 / 4) := by
  filter_upwards [eventually_ge_atTop 1, ord_small c (a := -(1 / 4)) (b := 0) (ε := 1) (by norm_num)
    one_pos] with n h1 h2
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have h0 : 0 < gap4 c n := by unfold gap4; positivity
  have o : Ord n (gap4 c n) c (-(1 / 4)) := ⟨h0.le, le_rfl⟩
  refine ⟨h0, by simpa using h2 _ o, o, ?_⟩
  have := Ord.inv hn hc (x := gap4 c n) (a := -(1 / 4)) le_rfl
  rwa [neg_neg] at this

/-- A union bound over the menu. -/
theorem menu_tail {A : ∀ n : ℕ, ℕ → ℝ → (Fin n → ℝ) → Prop} {K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ z : ℝ, 1 ≤ z → sampleLaw f n {X | ¬ A n m z X} ≤
      ENNReal.ofReal (K * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4)) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ ∀ m ∈ menu n, A n m z X} ≤
        ENNReal.ofReal (|K| * (n:ℝ)^(-(7/100):ℝ) / z^4) := by
  classical
  filter_upwards [h, menu_ord, eventually_ge_atTop 1] with n h2 h3 h4 z hz
  have hz0 : 0 < z := by linarith
  have hn : (0:ℝ) < n := by exact_mod_cast h4
  set S := (Finset.Icc 1 ⌊(n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ)⌋₊).filter (· ∈ menu n)
  have hcard : (S.card : ℝ) ≤ (n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ) := by
    calc _ ≤ ((⌊(n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by
          have := Finset.card_filter_le (Finset.Icc 1 ⌊(n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ)⌋₊) (· ∈ menu n)
          rw [Nat.card_Icc, Nat.add_sub_cancel] at this
          exact_mod_cast this
      _ ≤ _ := Nat.floor_le (by positivity)
  have hun : {X : Fin n → ℝ | ¬ ∀ m ∈ menu n, A n m z X} ⊆ ⋃ m ∈ S, {X | ¬ A n m z X} := by
    intro X hX
    simp only [mem_ofPred_eq, not_forall] at hX
    obtain ⟨m, hm, hlt⟩ := hX
    have := (h3 m hm).2.1.2
    rw [one_mul] at this
    exact mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(h3 m hm).1, Nat.le_floor this⟩,
      hm⟩, hlt⟩
  refine (measure_mono hun).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun m hm => (h2 m (Finset.mem_filter.mp hm).2 z hz).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity)))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ ≤ (n:ℝ) ^ (1 / 3 + 1 / 100 : ℝ) * (|K| * (n:ℝ) ^ (-(42 / 100) : ℝ)) := by gcongr
    _ = |K| * (n:ℝ) ^ (1 / 3 + 1 / 100 + -(42 / 100) : ℝ) := by
        rw [rpow_add hn (1 / 3 + 1 / 100) (-(42 / 100))]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast h4)
      (by norm_num)) (abs_nonneg _)

theorem menu_likely {A : ∀ n : ℕ, ℕ → (Fin n → ℝ) → Prop} {K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, sampleLaw f n {X | ¬ A n m X} ≤
      ENNReal.ofReal (K * (n:ℝ) ^ (-(42 / 100) : ℝ))) :
    Likely f fun n X => ∀ m ∈ menu n, A n m X := by
  classical
  refine tendsto_measure_of_le (u := fun n : ℕ => |K| * (n:ℝ) ^ (-(7 / 100) : ℝ)) ?_ ?_
  · have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.const_mul |K|
  have ht := menu_tail (f := f) (K := K) (A := fun n m z X => z = 1 → A n m X) (by
    filter_upwards [h] with n hn m hm z _
    by_cases hz : z = 1
    · simpa [hz] using hn m hm
    · simp [hz])
  filter_upwards [ht] with n hn
  simpa using hn 1 le_rfl

/-- The factor of the L¹ distance. -/
def fac (c : ℝ) (n m : ℕ) : ℝ := 7 * (1 / m) / gap4 c n ^ 2 / n

/-- Both tails for one m. -/
theorem rho_menu_scaled_at (a : ℕ → ℝ) (ha : ∀ m, Aligned U (a m)) (D : Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ z : ℝ, 1 ≤ z →
    sampleLaw f n {X | ¬ |Shift.rhoOut (a m) f (1 / m) (k n) X| ≤ z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) ∧
    sampleLaw f n {X | ¬ |(∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread f (1 / m)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) := by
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
  have H : Proj U (gap4 c n) f p := ⟨p1, p2⟩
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
  have key := Shift.rho_tail D K H hδ hh (ha m) hδ1 hn0 (mul_pos hz0 ht0) rfl rfl rfl rfl
  have key2 := diag_tail D K hδ hh hn0 (mul_pos hz0 ht0) rfl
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
      have e : (6 * h ^ 2 / δ ^ 3 + b * spread f h) / n = 6 * h ^ 2 / δ ^ 3 / n + fac c n m * spread f h := by
        rw [hfac]; ring
      rw [e]; linarith
    · refine ENNReal.ofReal_le_ofReal (le_trans ?_ scaled)
      have : (4 * (b ^ 2) ^ 2 / (n:ℝ) ^ 2 + 12 * b ^ 2 * b ^ 2 / n ^ 3) / (n * (z*t)) ^ 4 ≤
          (4 * (9 * b ^ 2) ^ 2 / (n:ℝ) ^ 2 + 12 * (3 * b) ^ 2 * (9 * b ^ 2) / n ^ 3) / (n * (z*t)) ^ 4 := by
        have hb0 : 0 ≤ b := ob.1
        gcongr <;> nlinarith [sq_nonneg b]
      rw [tailSum]; linarith

theorem rho_menu_scaled (D : Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ z : ℝ, 1 ≤ z →
    sampleLaw f n {X | ¬ |rhoOut f (1 / m) (k n) X| ≤ z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) ∧
    sampleLaw f n {X | ¬ |(∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread f (1 / m)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ) / z^4) := by
  exact rho_menu_scaled_at (fun _ => 0) (fun _ => Or.inl rfl) D P hc K

/-- Specialization at a fixed threshold. -/
theorem rho_menu (D : Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
    sampleLaw f n {X | ¬ |rhoOut f (1 / m) (k n) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ)) ∧
    sampleLaw f n {X | ¬ |(∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread f (1 / m)} ≤
      ENNReal.ofReal (L * (n:ℝ) ^ (-(42 / 100) : ℝ)) := by
  obtain ⟨L,hL⟩ := rho_menu_scaled D P hc K
  refine ⟨L, ?_⟩
  filter_upwards [hL] with n hn m hm
  simpa using hn m hm 1 le_rfl

/-- **On the whole menu.** -/
theorem rho_likely (D : Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) : Likely f fun n X => ∀ m ∈ menu n,
    |rhoOut f (1 / m) (k n) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) ∧
    |(∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread f (1 / m) := by
  obtain ⟨L, hL⟩ := rho_menu_scaled D P hc K
  have h1 := menu_tail (f := f) (A := fun n m z X => |rhoOut f (1 / m) (k n) X| ≤
    z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)) (hL.mono fun n h m hm z hz => (h m hm z hz).1)
  have h2 := menu_tail (f := f) (A := fun n m z X => |(∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      z * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * spread f (1 / m))
    (hL.mono fun n h m hm z hz => (h m hm z hz).2)
  refine tendsto_measure_of_le (u := fun n : ℕ => 2 * (|L| * (n:ℝ) ^ (-(7 / 100) : ℝ))) ?_ ?_
  · have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (this.const_mul |L|).const_mul 2
  filter_upwards [h1,h2] with n ha hb
  have hsum := (measure_union_le _ _).trans (add_le_add (ha 1 le_rfl) (hb 1 le_rfl))
  refine (measure_mono ?_).trans (hsum.trans ?_)
  · simp only [one_mul]
    intro X hX
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hX fun m hm => ⟨h.1 m hm,h.2 m hm⟩
  · rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    simp

end OracleCount.RegularSecond.LineSpline
