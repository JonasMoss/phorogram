module

public import WeakTrend.Weights
import Mathlib.Tactic

/-! # From a small height the path soon visits zero

`fail_le`: a path of M cells that starts at a and ends at 0 has no visit to 0 in the first m cells
with probability at most m/M + a²/k + 9√(k/m), for every 1 ≤ k ≤ m < M. This compares the mean
number of visits with that of a path from 0 (`hit_low`). -/

open Finset Real
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {a : ℤ} {k m M r : ℕ}

/-- The total weight is largest for a = 0. The weight of a visit is not much smaller than for 0. -/
theorem visit_bounds (hr : (r:ℤ) + a = M) (hk : 0 < k) (hkM : k ≤ M) :
    tot M r (fun _ => 1) ≤ W M ∧
      (1 - (a:ℝ)^2/k) * (W k * W (M-k)) ≤ tot M r (fun l => ind (At0 a k l)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hkM
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hM0 : (0:ℝ) < (k+N:ℕ) := by exact_mod_cast (by omega : 0 < k+N)
  rw [tot_one, tot_visit (by push_cast at hr; exact hr), Nat.add_sub_cancel_left]
  have hWN := W_pos N
  suffices h : (((k+N:ℕ):ℝ)^r/r.factorial ≤ W (k+N)) ∧ (1 - (a:ℝ)^2/k) * W k ≤
      (if 0 ≤ (k:ℤ) - a then (k:ℝ)^((k:ℤ)-a).toNat/((k:ℤ)-a).toNat.factorial else 0) by
    refine ⟨h.1, ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.2 hWN.le
  rcases le_total 0 a with ha | ha
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    -- the weight of c fewer observations
    have key (j : ℕ) (hj : 0 < j) (hc : c ≤ j) :
        (j:ℝ)^(j-c)/(j-c).factorial = W j * ((j.descFactorial c : ℕ) / (j:ℝ)^c) := by
      have h0 : (0:ℝ) < j := by exact_mod_cast hj
      have h1 : ((j-c).factorial : ℝ) * j.descFactorial c = j.factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial hc
      have h2 : (j:ℝ)^j = (j:ℝ)^(j-c) * (j:ℝ)^c := by rw [← pow_add, Nat.sub_add_cancel hc]
      have h3 : (0:ℝ) < (j-c).factorial := by exact_mod_cast (j-c).factorial_pos
      have h4 : (0:ℝ) < j.descFactorial c := by
        exact_mod_cast (Nat.descFactorial_pos.mpr hc)
      rw [W, ← h1, h2]; field_simp
    constructor
    · rw [show r = k+N-c by omega, key _ (by omega) (by omega)]
      refine mul_le_of_le_one_right (W_pos _).le ?_
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.descFactorial_le_pow _ _
    · split_ifs with h
      · have hc : c ≤ k := by omega
        rw [show ((k:ℤ)-(c:ℤ)).toNat = k-c by omega, key k hk hc, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (W_pos _).le
        have h1 : ((k+1-c : ℕ):ℝ)^c ≤ (k.descFactorial c : ℕ) := by
          exact_mod_cast Nat.pow_sub_le_descFactorial k c
        have h2 : ((k+1-c : ℕ):ℝ) = k + 1 - c := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hck : (c:ℝ) ≤ k := by exact_mod_cast hc
        have h3 := one_add_mul_le_pow (a := (1-(c:ℝ))/k) (by
          rw [le_div_iff₀ hk0]; linarith) c
        have h4 : (1 + (1-(c:ℝ))/k)^c = ((k+1-c : ℕ):ℝ)^c / (k:ℝ)^c := by
          rw [h2, ← div_pow]; congr 1; field_simp; ring
        rw [h4] at h3
        refine le_trans ?_ (h3.trans (by gcongr))
        have h5 : (c:ℝ) * ((1-c)/k) = c/k - (c:ℝ)^2/k := by ring
        rw [h5]; push_cast
        have : 0 ≤ (c:ℝ)/k := by positivity
        linarith
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (W_pos _).le
        have h1 : (k:ℝ) < c := by exact_mod_cast (by omega : (k:ℤ) < c)
        have h2 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
        rw [sub_nonpos, le_div_iff₀ hk0]
        push_cast; nlinarith
  · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr ha)
    obtain rfl : a = -(c:ℤ) := by omega
    have key (j : ℕ) (hj : 0 < j) :
        (j:ℝ)^(j+c)/(j+c).factorial = W j * ((j:ℝ)^c / ((j+1).ascFactorial c : ℕ)) := by
      have h1 : (j.factorial : ℝ) * (j+1).ascFactorial c = (j+c).factorial := by
        exact_mod_cast Nat.factorial_mul_ascFactorial j c
      have h3 : (0:ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      have h4 : (0:ℝ) < (j+1).ascFactorial c := by exact_mod_cast Nat.ascFactorial_pos _ _
      rw [W, ← h1, pow_add]; field_simp
    have hlow (j : ℕ) : (j:ℝ)^c ≤ ((j+1).ascFactorial c : ℕ) := by
      have h1 : (j+1)^c ≤ (j+1).ascFactorial c := Nat.pow_succ_le_ascFactorial _ _
      have h2 : j^c ≤ (j+1)^c := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast h2.trans h1
    constructor
    · rw [show r = k+N+c by omega, key _ (by omega)]
      refine mul_le_of_le_one_right (W_pos _).le ?_
      rw [div_le_one (by exact_mod_cast Nat.ascFactorial_pos _ _)]
      exact hlow _
    · rw [ite_eq_left (by omega), show ((k:ℤ)- -(c:ℤ)).toNat = k+c by omega, key k hk, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (W_pos _).le
      have h1 : (((k+1).ascFactorial c : ℕ):ℝ) ≤ ((k:ℝ)+c)^c := by
        exact_mod_cast Nat.ascFactorial_le_pow_add k c
      have hkc : (0:ℝ) < k + c := by positivity
      have h3 := one_add_mul_le_pow (a := -(c:ℝ)/(k+c)) (by
        rw [le_div_iff₀ hkc]; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]) c
      have h4 : (1 + -(c:ℝ)/(k+c))^c = (k:ℝ)^c / ((k:ℝ)+c)^c := by
        rw [← div_pow]; congr 1; field_simp; ring
      rw [h4] at h3
      have h5 : (0:ℝ) < (k+1).ascFactorial c := by exact_mod_cast Nat.ascFactorial_pos _ _
      refine le_trans ?_ (h3.trans (by gcongr))
      have h6 : (c:ℝ) * (-(c:ℝ)/(k+c)) = -((c:ℝ)^2/(k+c)) := by ring
      have h7 : (c:ℝ)^2/(k+c) ≤ (c:ℝ)^2/k := by gcongr; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
      rw [h6]; push_cast; rw [neg_sq]; linarith

/-- Sums of u. -/
theorem u_sum_le (k : ℕ) : ∑ i ∈ Icc 1 k, u i ≤ 2*√k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k+1), sum_insert (by simp)]
    have h1 := u_upper (show 0 < k+1 by omega)
    have h0 : (0:ℝ) < √((k+1:ℕ):ℝ) := by positivity
    have e1 : √((k+1:ℕ):ℝ)^2 = k+1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have e2 : √(k:ℝ)^2 = k := Real.sq_sqrt (by positivity)
    have h2 : 1/√((k+1:ℕ):ℝ) ≤ 2*√((k+1:ℕ):ℝ) - 2*√(k:ℝ) := by
      rw [div_le_iff₀ h0]
      nlinarith [sq_nonneg (√((k+1:ℕ):ℝ) - √(k:ℝ))]
    linarith

theorem u_sum_ge (m : ℕ) : √m/3 ≤ ∑ i ∈ Icc 1 m, u i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h0 : (0:ℝ) < √m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  calc √m/3 = ∑ i ∈ Icc 1 m, 1/(3*√m) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        field_simp; rw [Real.sq_sqrt (by positivity)]
    _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_Icc.mp hi
        refine le_trans ?_ (u_lower hi'.1)
        have : (0:ℝ) < √i := Real.sqrt_pos.mpr (by exact_mod_cast hi'.1)
        gcongr
        exact hi'.2

/-- **A path from a small height soon visits 0.** -/
theorem fail_le (hr : (r:ℤ) + a = M) (hk : 0 < k) (hkm : k ≤ m) (hm : m < M) :
    tot M r (fun l => ind (¬ ∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l)) ≤
      ((m:ℝ)/M + (a:ℝ)^2/k + 9*√(k/m)) * tot M r fun _ => 1 := by
  have hm0 : 0 < m := hk.trans_le hkm
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hmM : (m:ℝ) < M := by exact_mod_cast hm
  have hMR : (0:ℝ) < M := hmR.trans hmM
  set T := tot M r fun _ => 1
  have hT0 : 0 ≤ T := tot_nonneg fun _ => zero_le_one
  set H := tot M r fun l => ind (∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l)
  have e : tot M r (fun l => ind (¬ ∃ i, 0 < i ∧ i ≤ m ∧ At0 a i l)) = T - H := by
    simp only [ind_not]; exact tot_sub
  have hH0 : 0 ≤ H := tot_nonneg fun _ => ind_nonneg _
  rw [e]
  set x := (m:ℝ)/M
  set y := (a:ℝ)^2/k
  set z := 9*√((k:ℝ)/m)
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hz0 : 0 ≤ z := by positivity
  by_cases hbig : 1 ≤ x + y + z
  · have := mul_le_mul_of_nonneg_right hbig hT0; linarith
  push Not at hbig
  have hTW : T ≤ W M := (visit_bounds hr hk (hkm.trans hm.le)).1
  -- the mean number of visits
  set U := ∑ i ∈ Icc 1 m, u i
  set Uk := ∑ i ∈ Icc 1 k, u i
  have hU0 : 0 ≤ U := sum_nonneg fun i _ => (u_pos i).le
  have h1 : (1-y) * (U - Uk) * W M ≤ ∑ i ∈ Icc 1 m, tot M r (fun l => ind (At0 a i l)) := by
    have hs : Icc 1 k ⊆ Icc 1 m := Icc_subset_Icc_right hkm
    have e1 : U - Uk = ∑ i ∈ Icc 1 m \ Icc 1 k, u i := by
      have := sum_sdiff (f := u) hs
      simp only [U, Uk]; linarith
    rw [e1, mul_sum, sum_mul]
    refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun i _ _ => tot_nonneg fun _ => ind_nonneg _)
    simp only [mem_sdiff, mem_Icc] at hi
    have hik : k ≤ i := by omega
    have hikR : (k:ℝ) ≤ i := by exact_mod_cast hik
    refine le_trans ?_ (visit_bounds hr (by omega) (by omega)).2
    have h2 : (a:ℝ)^2/i ≤ y := by simp only [y]; gcongr
    have h3 : u i * W M ≤ W i * W (M-i) := by
      rw [W_u M, W_u i, W_u (M-i), Nat.cast_sub (by omega)]
      have h4 := u_anti (Nat.sub_le M i)
      calc u i * (u M * exp M) ≤ u i * (u (M-i) * exp M) := by
            have := u_pos i; have := exp_pos (M:ℝ); gcongr
        _ = _ := by
            rw [show (M:ℝ) = i + (M - i) by ring, exp_add]
            simp only [add_sub_cancel_left]; ring
    have h5 : 0 ≤ u i * W M := mul_nonneg (u_pos i).le (W_pos M).le
    calc (1-y) * u i * W M = (1-y) * (u i * W M) := by ring
      _ ≤ (1-(a:ℝ)^2/i) * (u i * W M) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
  -- visits after a visit
  set ρ := √((M:ℝ)/(M-m))
  have hMm : (0:ℝ) < M - m := by linarith
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have h2 := hit_low (a := a) hr hm.le (B := ρ * (1+U)) (fun j hj => by
    have hj' := mem_Icc.mp hj
    have h3 : ∑ k ∈ Icc j m, W (k-j) * W (M-k) ≤ ∑ k ∈ Icc j m, u (k-j) * (ρ * W (M-j)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_Icc.mp hi
      rw [W_u (i-j), W_u (M-i), W_u (M-j)]
      have h4 := u_ratio (m := i-j) (M := M-j) (by omega)
      rw [show M-j-(i-j) = M-i by omega] at h4
      have h5 : √(((M-j:ℕ):ℝ)/((M-j:ℕ)-(i-j:ℕ))) ≤ ρ := by
        refine Real.sqrt_le_sqrt ?_
        have a1 : (j:ℝ) ≤ i := by exact_mod_cast hi'.1
        have a2 : (i:ℝ) ≤ m := by exact_mod_cast hi'.2
        have a3 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        rw [Nat.cast_sub (by omega), Nat.cast_sub hi'.1, div_le_div_iff₀ (by linarith) hMm]
        nlinarith
      have h6 : exp ((i-j:ℕ):ℝ) * exp ((M-i:ℕ):ℝ) = exp ((M-j:ℕ):ℝ) := by
        rw [← exp_add, ← Nat.cast_add]; congr 3; omega
      calc _ = u (i-j) * u (M-i) * (exp ((i-j:ℕ):ℝ) * exp ((M-i:ℕ):ℝ)) := by ring
        _ ≤ u (i-j) * (ρ * u (M-j)) * (exp ((i-j:ℕ):ℝ) * exp ((M-i:ℕ):ℝ)) := by
            have := u_pos (i-j)
            have := u_pos (M-j)
            gcongr
            exact h4.trans (by gcongr)
        _ = _ := by rw [h6]; ring
    refine h3.trans ?_
    rw [← sum_mul]
    have h7 : ∑ k ∈ Icc j m, u (k-j) ≤ 1 + U := by
      have e1 : 1 + U = ∑ i ∈ range (m+1), u i := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), u_zero]
        congr 1
      rw [e1]
      rw [← sum_image (s := Icc j m) (g := fun k => k-j) (f := u) fun a ha b hb e => by
        have := mem_Icc.mp ha; have := mem_Icc.mp hb; simp only at e; omega]
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (u_pos i).le
      obtain ⟨i', hi', rfl⟩ := mem_image.mp hi
      have := mem_Icc.mp hi'
      exact mem_range.mpr (by omega)
    have := W_pos (M-j)
    calc _ ≤ (1+U) * (ρ * W (M-j)) := by gcongr
      _ = _ := by ring)
  have h3 : (1-y) * (U - Uk) * W M ≤ ρ * (1+U) * H := h1.trans h2
  have hU1 : 0 < 1 + U := by linarith
  -- the three errors
  have h4 : 1 - z ≤ (U - Uk)/(1+U) := by
    rw [le_div_iff₀ hU1]
    have a1 := u_sum_le k
    have a2 := u_sum_ge m
    have a3 : 1 ≤ √(k:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    have a4 : z * √(m:ℝ) = 9*√(k:ℝ) := by
      simp only [z]
      rw [Real.sqrt_div hkR.le]
      have : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
      field_simp
    have a5 : z * (√m/3) ≤ z * (1+U) := by gcongr; linarith
    have a6 : z * (√m/3) = 3*√(k:ℝ) := by linear_combination a4/3
    linarith
  have h5 : 1 - x ≤ 1/ρ := by
    have a1 : 1/ρ = √(1-x) := by
      simp only [ρ, x]
      rw [one_div, ← Real.sqrt_inv]; congr 1; field_simp
    have a2 : 0 ≤ 1 - x := by linarith
    rw [a1]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hW := W_pos M
  have h6 : (1-y) * ((U - Uk)/(1+U)) * (1/ρ) * W M ≤ H := by
    have : (1-y) * ((U - Uk)/(1+U)) * (1/ρ) * W M = ((1-y) * (U - Uk) * W M)/(ρ*(1+U)) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  have h7 : (1-x-y-z) ≤ (1-y) * ((U - Uk)/(1+U)) * (1/ρ) := by
    have b1 : 0 ≤ 1-y := by linarith
    have b2 : 0 ≤ 1-z := by linarith
    have b3 : 0 ≤ 1-x := by linarith
    have b4 : 0 ≤ (U - Uk)/(1+U) := b2.trans h4
    calc (1-x-y-z) ≤ (1-y)*(1-z)*(1-x) := by nlinarith [mul_nonneg hy0 hz0, mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg (mul_nonneg hy0 hz0) b3]
      _ ≤ _ := by gcongr
  have h8 : (1-x-y-z) * T ≤ H := by
    have b : 0 ≤ 1-x-y-z := by linarith
    calc _ ≤ (1-x-y-z) * W M := by gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_right h7 hW.le).trans h6
  linarith

end OracleCount.WeakTrend
