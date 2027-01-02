import SplineRule.Walk
import SplineRule.Parts

/-! # One window

What the loss of a fit in a small interval [l,l+u] must be, for any cuts. No probability here.

* `long_cell`: if there is no cut in a block [a,b), the loss there is at least of order D0² (b-a)^(2s+1), if f^(s)
  is close to D0 ≠ 0.
* `gap_small`: if there are `s` separated cuts in an interval, then `gap s` is small there, since it is zero at the
  cuts and close to a polynomial of degree below `s`.
* `bump`: the function ((x-l)(x-r))^s on [l,r), and 0 elsewhere. Its noise is an integral of `gap s`, see
  `rest_bump`.
* `many_cuts`: so if all blocks have a cut, the noise of `bump` is bounded by the loss and by the largest noise in
  short intervals. -/

open MeasureTheory Set Polynomial Filter
open scoped Nat Finset
noncomputable section
namespace SplineRule
variable {n s j : ℕ} {X : Fin n → ℝ} {f h d : Fun} {V : Submodule ℝ Fun} {Z : Finset ℝ}

/-! ## A block without cuts -/

theorem long_cell (hs : 1 ≤ s) (hf : Hs s f) (hh : h ∈ pieces s Z) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hZ : ∀ z ∈ Z, z ∉ Ico a b) {D0 : ℝ}
    (he : ∫ x in a..b, (iteratedDeriv s f x - D0) ^ 2 ≤ polyConst s * D0 ^ 2 * (b - a) / 4) :
    polyConst s * D0 ^ 2 * (b - a) ^ (2 * s + 1) / 4 ≤ ∫ x in a..b, (h x - f x) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hL : 0 < b - a := sub_pos.mpr hab
  have hsub : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
  have hhs := pieces_square hh
  have hfs := hf.continuousOn.square
  obtain ⟨p, hp, hh⟩ := hh
  set q := p #{z ∈ Z | z ≤ a}
  have hq : ∀ x ∈ Ico a b, h x = q.eval x := by
    intro x hx
    rw [hh x]
    congr 3
    ext z
    simp only [Finset.mem_filter, and_congr_right_iff]
    exact fun hz => ⟨fun h1 => by by_contra! h2; exact hZ z hz ⟨h2.le, h1.trans_lt hx.2⟩, fun h1 => h1.trans hx.1⟩
  obtain ⟨t, ht, hT⟩ := exists_taylor hf (show b ∈ Icc (0:ℝ) 1 from ⟨ha.trans hab.le, hb⟩)
  let e : Fun := fun x => iteratedDeriv (m + 1) f x - D0
  have hes : Square e := hf.square.sub (memLp_const D0)
  have hei := (hes.int.mono_set hsub)
  have hei2 : IntervalIntegrable (fun x => e x ^ 2) volume a b := by
    simpa only [← sq] using (hes.mul hes).mono_set hsub
  set I := ∫ x in a..b, e x ^ 2
  let r : Fun := fun y => (-1) ^ (m + 1) * ∫ t in y..b, (t - y) ^ m / m ! * e t
  let T : ℝ[X] := C ((-1) ^ (m + 1) * (D0 / (m + 1)!)) * (C b - Polynomial.X) ^ (m + 1)
  let Q : ℝ[X] := q - t - T
  have hlin : (C b - Polynomial.X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hlow {v : ℝ[X]} (hv : v ∈ degreeLT ℝ (m + 1)) : v.natDegree ≤ m + 1 ∧ v.coeff (m + 1) = 0 :=
    ⟨natDegree_le_of_degree_le (mem_degreeLT.mp hv).le, coeff_eq_zero_of_degree_lt (mem_degreeLT.mp hv)⟩
  have hQd : Q.natDegree ≤ m + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (hlow (hp _)).1 (hlow ht).1)) ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    simpa using natDegree_pow_le_of_le (m + 1) hlin
  have hTc : (((m + 1)! : ℝ) * Q.coeff (m + 1)) ^ 2 = D0 ^ 2 := by
    have h1 : ((C b - Polynomial.X : ℝ[X]) ^ (m + 1)).coeff (m + 1) = (-1) ^ (m + 1) := by
      have := coeff_pow_of_natDegree_le (m := m + 1) hlin
      rw [mul_one] at this
      rw [this]; simp
    have hq0 : q.coeff (m + 1) = 0 := (hlow (hp _)).2
    simp only [Q, T, coeff_sub, hq0, (hlow ht).2, coeff_C_mul, h1]
    have h2 : ((m + 1)! : ℝ) ≠ 0 := by positivity
    have h3 : ((-1:ℝ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    have h4 : ((m + 1)! : ℝ) * (0 - 0 - (-1) ^ (m + 1) * (D0 / (m + 1)!) * (-1) ^ (m + 1)) = -D0 := by
      calc _ = -(((-1:ℝ) ^ (m + 1)) * (-1) ^ (m + 1)) * (((m + 1)! : ℝ) * (D0 / (m + 1)!)) := by ring
        _ = _ := by rw [h3]; field_simp
    rw [h4, neg_sq]
  -- the remainder is small
  have hCS := sq_integral_abs_le hab hei.abs hei2
  have hr {y : ℝ} (hy : y ∈ Ioo a b) : r y ^ 2 ≤ (b - a) ^ (2 * m + 1) * I := by
    have h2 : |∫ t in y..b, (t - y) ^ m / m ! * e t| ≤ (b - a) ^ m * ∫ t in a..b, |e t| := by
      have h3 : IntervalIntegrable (fun t => |e t|) volume y b := hei.abs.mono_set (by
        rw [uIcc_of_le hy.2.le, uIcc_of_le hab.le]; exact Icc_subset_Icc hy.1.le le_rfl)
      calc _ ≤ ∫ t in y..b, (b - a) ^ m * |e t| := by
              rw [← Real.norm_eq_abs]
              refine intervalIntegral.norm_integral_le_of_norm_le hy.2.le (.of_forall fun t ht => ?_)
                (h3.const_mul _)
              have h4 : 0 ≤ t - y := by linarith [ht.1]
              have h5 : t - y ≤ b - a := by linarith [ht.2, hy.1]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
              gcongr
              refine (div_le_self (by positivity) ?_).trans (pow_le_pow_left₀ h4 h5 m)
              exact_mod_cast m.factorial_pos
        _ = (b - a) ^ m * ∫ t in y..b, |e t| := intervalIntegral.integral_const_mul _ _
        _ ≤ _ := by
              gcongr
              exact intervalIntegral.integral_mono_interval hy.1.le hy.2.le le_rfl
                (.of_forall fun _ => abs_nonneg _) hei.abs
    calc r y ^ 2 = |∫ t in y..b, (t - y) ^ m / m ! * e t| ^ 2 := by
            simp only [r]; rw [sq_abs, mul_pow, ← pow_mul, mul_comm (m + 1), pow_mul]; norm_num
      _ ≤ ((b - a) ^ m * ∫ t in a..b, |e t|) ^ 2 := by gcongr
      _ = (b - a) ^ (2 * m) * (∫ t in a..b, |e t|) ^ 2 := by ring
      _ ≤ (b - a) ^ (2 * m) * ((b - a) * I) := by gcongr
      _ = _ := by ring
  have hid {y : ℝ} (hy : y ∈ Ioo a b) : h y - f y = Q.eval y - r y := by
    have hy0 : y ∈ Icc 0 b := ⟨ha.trans hy.1.le, hy.2.le⟩
    have hyb : uIcc y b ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hy.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hy0.1 hb
    have h1 : ∫ t in y..b, (t - y) ^ m / m ! * iteratedDeriv (m + 1) f t =
        (∫ t in y..b, (t - y) ^ m / m ! * e t) + D0 * ((b - y) ^ (m + 1) / (m + 1)!) := by
      have h2 : ∫ t in y..b, D0 * ((t - y) ^ m / m !) = D0 * ((b - y) ^ (m + 1) / (m + 1)!) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_right (fun t => t ^ m), sub_self, integral_pow, Nat.factorial_succ]
        push_cast; field_simp; simp
      rw [← h2, ← intervalIntegral.integral_add ((hes.int.mono_set hyb).continuousOn_mul (by fun_prop))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      exact intervalIntegral.integral_congr fun t _ => by simp only [e]; ring
    rw [hq y ⟨hy.1.le, hy.2⟩, hT y hy0, h1]
    simp only [Q, T, r, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  have h1 := poly_far hQd hab.le
  rw [hTc] at h1
  have hi1 : IntervalIntegrable (fun x => (h x - f x) ^ 2) volume a b := by
    have h3 := Square.mul (hhs.sub hfs) (hhs.sub hfs)
    simpa only [← sq, Pi.sub_apply] using h3.mono_set hsub
  have h2 : ∫ x in a..b, Q.eval x ^ 2 ≤ ∫ x in a..b, 2 * (h x - f x) ^ 2 + 2 * ((b - a) ^ (2 * m + 1) * I) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hi1.const_mul 2).add intervalIntegrable_const) fun x hx => ?_
    have := hr hx
    rw [hid hx]
    nlinarith [sq_nonneg (Q.eval x - r x - r x)]
  rw [intervalIntegral.integral_add (hi1.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : (b - a) * (2 * ((b - a) ^ (2 * m + 1) * I)) ≤
      (b - a) ^ (2 * (m + 1)) * 2 * (polyConst (m + 1) * D0 ^ 2 * (b - a) / 4) := by
    calc _ = (b - a) ^ (2 * (m + 1)) * 2 * I := by ring
      _ ≤ _ := by gcongr
  have h4 : (b - a) ^ (2 * (m + 1)) * 2 * (polyConst (m + 1) * D0 ^ 2 * (b - a) / 4) =
      polyConst (m + 1) * D0 ^ 2 * (b - a) ^ (2 * (m + 1) + 1) / 2 := by ring
  linarith

/-! ## Many cuts -/

/-- A polynomial with a given derivative and a given value at `β`. -/
theorem exists_primitive {p : ℝ[X]} (hp : p ∈ degreeLT ℝ j) (β c : ℝ) :
    ∃ q ∈ degreeLT ℝ (j + 1), ∀ x, q.eval x = c + ∫ t in β..x, p.eval t := by
  rcases eq_or_ne p 0 with rfl | h0
  · exact ⟨C c, mem_degreeLT.mpr (degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos j)), fun x => by simp⟩
  have hd : p.natDegree < j := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hp)
  refine ⟨C c + ∑ k ∈ Finset.range j, C (p.coeff k / (k + 1)) * (Polynomial.X ^ (k + 1) - C (β ^ (k + 1))),
    add_mem (mem_degreeLT.mpr (degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos j)))
      (Submodule.sum_mem _ fun k hk => ?_), fun x => ?_⟩
  · rw [C_mul']
    refine Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_)
    rw [degree_X_pow_sub_C (Nat.succ_pos k)]
    exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.mp hk)
  · simp_rw [eval_eq_sum_range' hd]
    rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_sub, eval_pow, eval_X,
      intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem gap_local (hj : 1 ≤ j) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : Square h) {β Λ E : ℝ} (hβ : 0 ≤ β) (hΛ : 0 ≤ Λ)
    (hb : β + Λ ≤ 1) (hE : ∀ x ∈ Icc β (β + Λ), |gap 1 X h x - gap 1 X h β| ≤ E) :
    ∃ p ∈ degreeLT ℝ j, ∀ x ∈ Icc β (β + Λ), |gap j X h x - p.eval x| ≤ Λ ^ (j - 1) * E := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨C (gap 1 X h β), mem_degreeLT.mpr (degree_C_le.trans_lt (by norm_num)), fun x hx => ?_⟩
    simpa using hE x hx
  | succ j hj ih =>
    obtain ⟨p, hp, h1⟩ := ih
    obtain ⟨q, hq, h2⟩ := exists_primitive hp β (gap (j + 1) X h β)
    refine ⟨q, hq, fun x hx => ?_⟩
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hβ.trans hx.1, hx.2.trans hb⟩
    have hβ1 : β ∈ Icc (0:ℝ) 1 := ⟨hβ, by linarith⟩
    have hi := gap_intervalIntegrable hj hX hh
    have hi0 {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
        IntervalIntegrable (gap j X h) volume a b := hi.mono_set
      (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one]))
    have h3 : gap (j + 1) X h x - q.eval x = ∫ t in β..x, (gap j X h t - p.eval t) := by
      rw [intervalIntegral.integral_sub (hi0 hβ1 hx1) (p.continuous.intervalIntegrable _ _), h2,
        gap_integral hj hX hh hx1, gap_integral hj hX hh hβ1,
        ← intervalIntegral.integral_interval_sub_left (hi0 ⟨le_rfl, zero_le_one⟩ hx1)
          (hi0 ⟨le_rfl, zero_le_one⟩ hβ1)]
      ring
    have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE β ⟨le_rfl, by linarith⟩)
    rw [h3, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Λ ^ (j - 1) * E) fun t ht => ?_).trans ?_
    · rw [uIoc_of_le hx.1] at ht
      exact h1 t ⟨ht.1.le, ht.2.trans hx.2⟩
    · rw [abs_of_nonneg (by linarith [hx.1])]
      have h4 : x - β ≤ Λ := by linarith [hx.2]
      calc _ ≤ Λ ^ (j - 1) * E * Λ := by gcongr
        _ = _ := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
          simp only [Nat.add_sub_cancel]; ring

/-- A polynomial of degree below `s` that is small at `s` separated points is small. -/
theorem poly_small {p : ℝ[X]} (hp : p ∈ degreeLT ℝ s) {β δ ε : ℝ} (hδ : 0 < δ) {z : ℕ → ℝ}
    (hz : ∀ i < s, z i ∈ Icc (β + 2 * i * δ) (β + (2 * i + 1) * δ)) (hpz : ∀ i < s, |p.eval (z i)| ≤ ε) {x : ℝ}
    (hx : x ∈ Icc β (β + 2 * s * δ)) : |p.eval x| ≤ s * (2 * s) ^ s * ε := by
  have hsep {i k : ℕ} (hi : i < s) (hk : k < s) (hik : i ≠ k) : δ ≤ |z i - z k| := by
    have h1 := hz i hi; have h2 := hz k hk
    rcases lt_or_gt_of_ne hik with h | h
    · have h3 : (i:ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _)
      nlinarith [h1.2, h2.1]
    · have h3 : (k:ℝ) + 1 ≤ i := by exact_mod_cast h
      refine le_trans ?_ (le_abs_self _)
      nlinarith [h1.1, h2.2]
  have hinj : Set.InjOn z (Finset.range s : Finset ℕ) := by
    intro i hi k hk h
    by_contra hik
    have := hsep (Finset.mem_range.mp hi) (Finset.mem_range.mp hk) hik
    rw [h, sub_self, abs_zero] at this; linarith
  have h1 := Lagrange.eq_interpolate hinj (by simpa using mem_degreeLT.mp hp)
  rw [h1, Lagrange.interpolate_apply, eval_finsetSum]
  have hs1 (i : ℕ) (hi : i < s) : (1:ℝ) ≤ 2 * s := by
    have : (1:ℝ) ≤ s := by exact_mod_cast (Nat.zero_le i).trans_lt hi
    linarith
  have hε (i : ℕ) (hi : i < s) : 0 ≤ ε := (abs_nonneg _).trans (hpz i hi)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((2 * s) ^ s * ε) fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul, mul_assoc]))
  have hi' := Finset.mem_range.mp hi
  rw [eval_mul, eval_C, abs_mul, mul_comm]
  refine mul_le_mul ?_ (hpz i hi') (abs_nonneg _) (by positivity)
  rw [Lagrange.basis, eval_prod, Finset.abs_prod]
  refine ((Finset.prod_le_prod₀ (g := fun _ => 2 * (s:ℝ)) (fun _ _ => abs_nonneg _) fun k hk => ?_).trans
    (le_of_eq (Finset.prod_const _))).trans (pow_le_pow_right₀ (hs1 i hi') ((Finset.card_erase_le).trans (by simp)))
  obtain ⟨hk1, hk2⟩ := Finset.mem_erase.mp hk
  have h2 := hsep hi' (Finset.mem_range.mp hk2) hk1.symm
  have h3 := hz k (Finset.mem_range.mp hk2)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, abs_mul, abs_inv,
    inv_mul_le_iff₀ (hδ.trans_le h2)]
  have h4 : |x - z k| ≤ 2 * s * δ := by
    have h5 : (k:ℝ) + 1 ≤ s := by exact_mod_cast Finset.mem_range.mp hk2
    have h6 : 0 ≤ (k:ℝ) * δ := by positivity
    rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, h3.1, h3.2]
  refine h4.trans ?_
  rw [mul_comm]; gcongr

/-- **The gap is small** in an interval with `s` separated cuts. -/
theorem gap_small (hs : 1 ≤ s) (hV : IsSplineSpace s Z V) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hh : IsFit V X h)
    {β δ E : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hb : β + 2 * s * δ ≤ 1)
    (hE : ∀ x ∈ Icc β (β + 2 * s * δ), |gap 1 X h x - gap 1 X h β| ≤ E)
    (hZ : ∀ i < s, ∃ z ∈ Z, z ∈ Ico (β + 2 * i * δ) (β + (2 * i + 1) * δ)) {x : ℝ}
    (hx : x ∈ Icc β (β + 2 * s * δ)) :
    |gap s X h x| ≤ (1 + s * (2 * s) ^ s) * ((2 * s * δ) ^ (s - 1) * E) := by
  obtain ⟨p, hp, h1⟩ := gap_local hs (fun i => Ico_subset_Icc_self (hX i)) (hV.fitSpace.square _ hh.mem) hβ
    (by positivity) hb hE
  choose! z hzZ hz using hZ
  have hz0 := (gap_zeros hV hX hh).1
  have h2 := poly_small hp hδ (fun i hi => Ico_subset_Icc_self (hz i hi)) (ε := (2 * s * δ) ^ (s - 1) * E)
    (fun i hi => by
      have hi1 : (i:ℝ) + 1 ≤ s := by exact_mod_cast hi
      have h3 := h1 (z i) ⟨(le_add_of_nonneg_right (by positivity)).trans (hz i hi).1,
        (hz i hi).2.le.trans (by nlinarith)⟩
      rwa [hz0 _ (hzZ i hi), zero_sub, abs_neg] at h3) hx
  have h3 := h1 x hx
  have h4 := abs_add_le (gap s X h x - p.eval x) (p.eval x)
  rw [sub_add_cancel] at h4
  linarith

theorem rest_change (X : Fin n → ℝ) (hh : Square h) (hf : Square f) {v : Fun} (hv : Square v) :
    rest X h v = rest X f v - pair (h - f) v := by
  rw [rest, rest, pair_sub_left hh hf hv]; ring

/-- The first integral changes by the noise less the integral of the error. -/
theorem gap_step (X : Fin n → ℝ) (hh : Square h) (hf : Square f) {β x : ℝ} (hβ : 0 ≤ β) (hx : β ≤ x) (hx1 : x ≤ 1) :
    gap 1 X h x - gap 1 X h β = rest X f (ind β x) - ∫ y in β..x, (h y - f y) := by
  have e : (fun y => ramp (1 - 1) (x - y)) = (fun y => ramp (1 - 1) (β - y)) + ind β x := by
    funext y
    simp only [ramp, ind, Pi.add_apply, indicator, mem_Ico, sub_pos, Nat.sub_self, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    split_ifs <;> first | (exfalso; grind) | simp
  have h1 : gap 1 X h x = gap 1 X h β + rest X h (ind β x) := by
    rw [gap, e, rest_add X hh (ramp_square _ (hx.trans hx1)) (ind_square _ _)]; rfl
  rw [h1, rest_change X hh hf (ind_square _ _), pair_ind _ hβ hx hx1]
  simp

/-! ## The test function -/

/-- The polynomial ((x-l)(x-r))^s. -/
def bumpPoly (s : ℕ) (l r : ℝ) : ℝ[X] := (Polynomial.X - C l) ^ s * (Polynomial.X - C r) ^ s

/-- ((x-l)(x-r))^s on [l,r), and 0 elsewhere. -/
def bump (s : ℕ) (l r : ℝ) : Fun := (Ico l r).indicator fun x => (bumpPoly s l r).eval x

theorem bumpPoly_eval (s : ℕ) (l r x : ℝ) : (bumpPoly s l r).eval x = (-1) ^ s * ((x - l) ^ s * (r - x) ^ s) := by
  simp only [bumpPoly, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [← neg_sub r x, neg_pow]; ring

theorem bump_measurable (s : ℕ) (l r : ℝ) : Measurable (bump s l r) :=
  (bumpPoly s l r).continuous.measurable.indicator measurableSet_Ico

theorem bump_le (s : ℕ) (l r x : ℝ) : |bump s l r x| ≤ (r - l) ^ (2 * s) * ind l r x := by
  by_cases h : x ∈ Ico l r
  · have h1 : 0 ≤ x - l := by linarith [h.1]
    have h2 : 0 ≤ r - x := by linarith [h.2]
    simp only [bump, ind, indicator_of_mem h, mul_one, bumpPoly_eval]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), two_mul, pow_add]
    have h3 : 0 ≤ r - l := by linarith
    exact mul_le_mul (pow_le_pow_left₀ h1 (by linarith) s) (pow_le_pow_left₀ h2 (by linarith) s)
      (by positivity) (by positivity)
  · simp [bump, ind, h]

theorem bump_square (s : ℕ) {l r : ℝ} (hlr : l ≤ r) : Square (bump s l r) := by
  refine MemLp.of_bound (bump_measurable s l r).aestronglyMeasurable ((r - l) ^ (2 * s)) (.of_forall fun x => ?_)
  refine (bump_le s l r x).trans (mul_le_of_le_one_right (by have := sub_nonneg.mpr hlr; positivity) ?_)
  exact (le_abs_self _).trans (ind_abs l r x)

/-- The constant in the integral of the squared bump. -/
def bumpConst (s : ℕ) : ℝ := ((2 * s)! : ℝ) ^ 2 / (4 * s + 1)!

theorem bumpConst_pos (s : ℕ) : 0 < bumpConst s := by unfold bumpConst; positivity

theorem bump_integral (s : ℕ) {l r : ℝ} (hlr : l ≤ r) :
    ∫ x in l..r, bump s l r x ^ 2 = bumpConst s * (r - l) ^ (4 * s + 1) := by
  have h1 : ∫ x in l..r, bump s l r x ^ 2 = ∫ x in l..r, (x - l) ^ (2 * s) * (r - x) ^ (2 * s) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hlr fun x hx => ?_
    rw [bump, indicator_of_mem (show x ∈ Ico l r from ⟨hx.1.le, hx.2⟩), bumpPoly_eval, mul_pow, ← pow_mul, mul_comm s 2, pow_mul (-1 : ℝ)]
    norm_num; ring
  rw [h1, integral_beta, bumpConst, show 2 * s + 2 * s + 1 = 4 * s + 1 by ring]; ring

theorem bumpPoly_zero (s : ℕ) (l r : ℝ) (i : ℕ) (hi : i < s) :
    (derivative^[i] (bumpPoly s l r)).eval l = 0 ∧ (derivative^[i] (bumpPoly s l r)).eval r = 0 := by
  have key (b : ℝ) (hb : (Polynomial.X - C b) ^ s ∣ bumpPoly s l r) :
      (derivative^[i] (bumpPoly s l r)).eval b = 0 :=
    dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega)).trans (pow_sub_dvd_iterate_derivative_of_pow_dvd i hb))
  exact ⟨key l (dvd_mul_right _ _), key r (dvd_mul_left _ _)⟩

theorem bumpPoly_degree (s : ℕ) (l r : ℝ) : (bumpPoly s l r).natDegree ≤ 2 * s := by
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_pow_le_of_le s (natDegree_X_sub_C_le l)
  have h2 := natDegree_pow_le_of_le s (natDegree_X_sub_C_le r)
  omega

/-- The derivative of order `s` is at most (s+1)! u^s. -/
theorem bumpPoly_deriv_le (s : ℕ) {l r x : ℝ} (hx : x ∈ Icc l r) :
    |(derivative^[s] (bumpPoly s l r)).eval x| ≤ (s + 1)! * (r - l) ^ s := by
  have hlr : l ≤ r := hx.1.trans hx.2
  set w := bumpPoly s l r
  set L := derivative^[s] w
  have hLd : L.natDegree ≤ s := by
    have h1 := natDegree_iterate_derivative w s
    have h2 := bumpPoly_degree s l r
    exact h1.trans (by change w.natDegree ≤ _ at h2; omega)
  rcases hlr.eq_or_lt with h | hlt
  · obtain rfl : x = l := le_antisymm (hx.2.trans h.ge) hx.1
    subst h
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [L, w, bumpPoly]
    · have : (derivative^[s] ((Polynomial.X - C x) ^ s * (Polynomial.X - C x) ^ s)).eval x = 0 := by
        rw [← pow_add]
        have h1 := pow_sub_dvd_iterate_derivative_of_pow_dvd (p := (Polynomial.X - C x) ^ (s + s)) s (dvd_refl _)
        exact dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega)).trans h1)
      change |(derivative^[s] ((Polynomial.X - C x) ^ s * (Polynomial.X - C x) ^ s)).eval x| ≤ _
      rw [this, abs_zero]; positivity
  have hu : 0 < r - l := sub_pos.mpr hlt
  have hm : w.coeff (2 * s) = 1 := by
    have h1 : w.Monic := ((monic_X_sub_C l).pow s).mul ((monic_X_sub_C r).pow s)
    have h2 : w.natDegree = 2 * s := by
      change ((Polynomial.X - C l) ^ s * (Polynomial.X - C r) ^ s).natDegree = _
      rw [((monic_X_sub_C l).pow s).natDegree_mul ((monic_X_sub_C r).pow s), (monic_X_sub_C l).natDegree_pow,
        (monic_X_sub_C r).natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]; ring
    rw [← h2]; exact h1
  have hL : derivative^[s] L = C ((2 * s)! : ℝ) := by
    rw [← Function.iterate_add_apply, ← two_mul, top_derivative (bumpPoly_degree s l r), hm, mul_one]
  have h2 : ∫ x in l..r, L.eval x ^ 2 = (2 * s)! * ((s ! : ℝ) * s ! / (s + s + 1)! * (r - l) ^ (s + s + 1)) := by
    have h3 := integral_parts w s (fun i hi => (bumpPoly_zero s l r i hi).1)
      (fun i hi => (bumpPoly_zero s l r i hi).2) L
    rw [hL] at h3
    simp only [eval_C] at h3
    rw [intervalIntegral.integral_const_mul] at h3
    have h4 : ∫ x in l..r, w.eval x = (-1) ^ s * ∫ x in l..r, (x - l) ^ s * (r - x) ^ s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => bumpPoly_eval s l r x
    rw [h4, integral_beta] at h3
    have h5 : ((-1:ℝ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
    simp only [sq]
    rw [h3]
    linear_combination ((2 * s)! * ((s ! : ℝ) * s ! / (s + s + 1)! * (r - l) ^ (s + s + 1))) * h5
  have h3 := point_le (Nat.succ_pos s) (p := L) (mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hLd))) hx
  rw [h2] at h3
  have h4 : L.eval x ^ 2 ≤ ((s + 1)! * (r - l) ^ s) ^ 2 := by
    refine le_of_mul_le_mul_left (h3.trans ?_) hu
    have h5 : ((s + s + 1)! : ℝ) = (2 * s + 1) * (2 * s)! := by
      rw [← two_mul, Nat.factorial_succ]; push_cast; ring
    rw [h5, Nat.factorial_succ s]
    have h6 : (((s + 1 : ℕ) : ℝ)) ^ 2 * ((2 * s)! * ((s ! : ℝ) * s ! / ((2 * s + 1) * (2 * s)!) *
        (r - l) ^ (s + s + 1))) = ((s + 1 : ℕ) * s !) ^ 2 * (r - l) ^ (s + s + 1) / (2 * s + 1) := by
      field_simp
    have h7 : (r - l) * (((s + 1 : ℕ) * s ! : ℕ) * (r - l) ^ s) ^ 2 =
        ((s + 1 : ℕ) * s !) ^ 2 * (r - l) ^ (s + s + 1) := by push_cast; ring
    rw [Nat.succ_eq_add_one, h6, h7]
    exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)])
  exact abs_le_of_sq_le_sq h4 (by positivity)

/-- Integrate the derivative of order `s` of the bump `s` times, from the right. -/
theorem bump_primitive (hs : 1 ≤ s) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (y : ℝ) :
    ∫ t in (0:ℝ)..1, ramp (s - 1) (t - y) *
      (Ico l r).indicator (fun x => (derivative^[s] (bumpPoly s l r)).eval x) t = (-1) ^ s * bump s l r y := by
  set w := bumpPoly s l r
  have e1 : (fun t => ramp (s - 1) (t - y) * (Ico l r).indicator (fun x => (derivative^[s] w).eval x) t) =
      fun t => (ramp (s - 1) (t - y) * (derivative^[s] w).eval t) * ind l r t := by
    funext t; by_cases h : t ∈ Ico l r <;> simp [ind, h]
  have e2 := pair_ind (fun t => ramp (s - 1) (t - y) * (derivative^[s] w).eval t) hl hlr hr
  rw [pair] at e2
  rw [e1, e2]
  -- by parts from y to r
  have key (k : ℕ) (hk : k + 1 ≤ s) (y : ℝ) : ∫ t in y..r, (t - y) ^ k / k ! * (derivative^[k + 1] w).eval t =
      (-1) ^ (k + 1) * w.eval y := by
    induction k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add, Function.iterate_one,
        pow_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => w.hasDerivAt x)
        (w.derivative.continuous.intervalIntegrable _ _)]
      have := (bumpPoly_zero s l r 0 (by omega)).2
      simp only [Function.iterate_zero, id] at this
      rw [show w.eval r = 0 from this]; ring
    | succ k ih =>
      have hd (x : ℝ) : HasDerivAt (fun t => (t - y) ^ (k + 1) / (k + 1)!) ((x - y) ^ k / k !) x := by
        have := (((hasDerivAt_id' x).sub_const y).pow (k + 1)).div_const ((k + 1)! : ℝ)
        convert this using 1
        rw [Nat.factorial_succ]; push_cast; field_simp
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := y) (b := r)
        (fun x _ => hd x) (fun x _ => (derivative^[k + 1] w).hasDerivAt x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((derivative^[k + 1] w).derivative.continuous.intervalIntegrable _ _)
      have h2 : (derivative^[k + 1] w).eval r = 0 := (bumpPoly_zero s l r (k + 1) (by omega)).2
      rw [h2, ih (by omega), ← Function.iterate_succ_apply' derivative] at h1
      rw [h1]; simp; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel] at *
  rcases lt_or_ge y l with hy | hy
  · rw [bump, indicator_of_notMem (by simp [hy]), mul_zero]
    have h1 : ∫ t in l..r, ramp m (t - y) * (derivative^[m + 1] w).eval t =
        ∫ t in l..r, (C ((m ! : ℝ)⁻¹) * (Polynomial.X - C y) ^ m).eval t * (derivative^[m + 1] w).eval t := by
      refine intervalIntegral.integral_congr_Ioo_of_le hlr fun t ht => ?_
      rw [ramp, ite_eq_left (by linarith [ht.1])]; simp; left; ring
    have h2 : derivative^[m + 1] (C ((m ! : ℝ)⁻¹) * (Polynomial.X - C y) ^ m) = 0 := by
      refine iterate_derivative_eq_zero (Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans ?_))
      simp
    rw [h1, integral_parts w (m + 1) (fun i hi => (bumpPoly_zero _ l r i hi).1)
      (fun i hi => (bumpPoly_zero _ l r i hi).2), h2]
    simp
  · rcases lt_or_ge y r with hyr | hyr
    · rw [bump, indicator_of_mem (show y ∈ Ico l r from ⟨hy, hyr⟩), ← key m le_rfl y]
      have hi (a b : ℝ) : IntervalIntegrable (fun t => ramp m (t - y) * (derivative^[m + 1] w).eval t) volume a b := by
        refine IntervalIntegrable.mul_continuousOn ?_ (Polynomial.continuous _).continuousOn
        have h1 : IntervalIntegrable (fun t => |t - y| ^ m / m !) volume a b :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        refine h1.mono_fun ((ramp_measurable m).comp (by fun_prop)).aestronglyMeasurable (.of_forall fun t => ?_)
        simp only [ramp]
        split_ifs with h
        · rw [abs_of_pos h]
        · simp; positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi l y) (hi y r),
        intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hy fun t ht => by
          rw [ramp, ite_eq_right (by linarith [ht.2]), zero_mul],
        intervalIntegral.integral_zero, zero_add]
      exact intervalIntegral.integral_congr_Ioo_of_le hyr.le fun t ht => by
        rw [ramp, ite_eq_left (by linarith [ht.1])]
    · rw [bump, indicator_of_notMem (by simp [hyr]), mul_zero,
        intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hlr fun t ht => by
          rw [ramp, ite_eq_right (by linarith [ht.2]), zero_mul]]
      simp

/-- The noise of the bump, less the integral of the error against it, is an integral of the gap. -/
theorem rest_bump (hs : 1 ≤ s) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : Square h) {l r G : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) (hG : ∀ x ∈ Ico l r, |gap s X h x| ≤ G) :
    |rest X h (bump s l r)| ≤ (s + 1)! * (r - l) ^ (s + 1) * G := by
  set d : Fun := (Ico l r).indicator fun x => (derivative^[s] (bumpPoly s l r)).eval x
  have hd : Square d := by
    refine MemLp.of_bound ((Polynomial.continuous _).measurable.indicator measurableSet_Ico).aestronglyMeasurable
      ((s + 1)! * (r - l) ^ s) (.of_forall fun x => ?_)
    by_cases h : x ∈ Ico l r
    · simp only [d, indicator_of_mem h]; exact bumpPoly_deriv_le s (Ico_subset_Icc_self h)
    · simp only [d, indicator_of_notMem h, norm_zero]; have := sub_nonneg.mpr hlr; positivity
  have h1 := integral_rest (m := s - 1) hX hh hd
  simp only [d] at h1
  simp_rw [bump_primitive hs hl hlr hr] at h1
  have h2 : rest X h (fun y => (-1) ^ s * bump s l r y) = (-1) ^ s * rest X h (bump s l r) := by
    have : (fun y => (-1) ^ s * bump s l r y) = ((-1:ℝ) ^ s) • bump s l r := by funext y; simp
    rw [this, rest, rest, mean_smul, pair_comm, pair_smul_left, pair_comm h]; ring
  rw [h2] at h1
  have h3 : |rest X h (bump s l r)| = |(-1:ℝ) ^ s * rest X h (bump s l r)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [h3, ← h1]
  have h4 : ∫ t in (0:ℝ)..1, rest X h (fun y => ramp (s - 1) (t - y)) *
      (Ico l r).indicator (fun x => (derivative^[s] (bumpPoly s l r)).eval x) t =
      ∫ t in l..r, gap s X h t * (derivative^[s] (bumpPoly s l r)).eval t := by
    rw [← pair_ind _ hl hlr hr, pair]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases h : t ∈ Ico l r <;> simp [ind, h, gap]
  rw [h4, ← Real.norm_eq_abs]
  rcases hlr.eq_or_lt with h | hlt
  · subst h; simp
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG l ⟨le_rfl, hlt⟩)
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ => G * ((s + 1)! * (r - l) ^ s)) hlr ?_
    (by simp)).trans (le_of_eq ?_)
  · have h5 : ∀ᵐ t : ℝ, t ≠ r := Measure.ae_ne volume r
    filter_upwards [h5] with t ht1 ht
    have ht2 : t ∈ Ico l r := ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hG t ht2) (bumpPoly_deriv_le s (Ico_subset_Icc_self ht2)) (abs_nonneg _) hG0
  · simp; ring

/-! ## The window -/

theorem abs_int_le {e : Fun} (he : Square e) {l r a b : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (ha : l ≤ a) (hab : a ≤ b)
    (hb : b ≤ r) : ∫ x in a..b, |e x| ≤ √((r - l) * ∫ x in l..r, e x ^ 2) := by
  rcases (ha.trans (hab.trans hb)).eq_or_lt with h | h
  · obtain rfl : a = b := by linarith
    simp
  have hsub : uIcc l r ⊆ uIcc 0 1 := by
    rw [uIcc_of_le h.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr
  have h1 := (he.int.mono_set hsub).abs
  have h2 : IntervalIntegrable (fun x => e x ^ 2) volume l r := by
    simpa only [← sq] using (Square.mul he he).mono_set hsub
  exact (intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun _ => abs_nonneg _) h1).trans
    (Real.le_sqrt_of_sq_le (sq_integral_abs_le h h1 h2))

theorem pair_bump (s : ℕ) {e : Fun} (he : Square e) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |pair e (bump s l r)| ≤ (r - l) ^ (2 * s) * √((r - l) * ∫ x in l..r, e x ^ 2) := by
  have h0 : 0 ≤ r - l := sub_nonneg.mpr hlr
  have hsub : uIcc l r ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hlr, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr
  have h1 : pair e (bump s l r) = ∫ x in l..r, e x * bump s l r x := by
    rw [← pair_ind _ hl hlr hr, pair, pair]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases h : t ∈ Ico l r <;> simp [ind, h, bump]
  rw [h1, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => (r - l) ^ (2 * s) * |e x|) hlr
    (.of_forall fun x _ => ?_) ((he.int.mono_set hsub).abs.const_mul _)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, mul_comm]
    gcongr
    refine (bump_le s l r x).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact (le_abs_self _).trans (ind_abs l r x)
  · rw [intervalIntegral.integral_const_mul]
    gcongr
    exact abs_int_le he hl hr le_rfl hlr le_rfl

/-- The constant in `window_bound`. -/
def windowConst (s : ℕ) : ℝ := (s + 1)! * (1 + s * (2 * s) ^ s)

/-- **One window.** Cut [l,l+u] into `q` intervals, and each of them into 2s blocks of length `δ`. Either a block has
no cut, and then the bias is large. Or the noise of the bump is bounded by the loss in the window and by the largest
noise `S` in the `q` intervals. -/
theorem window_bound (hs : 1 ≤ s) (hV : IsSplineSpace s Z V) (hVZ : V ≤ pieces s Z) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hh : IsFit V X h) (hf : Hs s f) {l δ S D0 u : ℝ} {q : ℕ} (hq : 0 < q) (hl : 0 ≤ l) (hδ : 0 < δ)
    (hu : u = q * (2 * s * δ)) (hr : l + u ≤ 1)
    (hS : ∀ i < q, ∀ x ∈ Icc (l + i * (2 * s * δ)) (l + i * (2 * s * δ) + 2 * s * δ),
      |rest X f (ind (l + i * (2 * s * δ)) x)| ≤ S)
    (he : ∫ x in l..l + u, (iteratedDeriv s f x - D0) ^ 2 ≤ polyConst s * D0 ^ 2 * δ / 4) :
    polyConst s * D0 ^ 2 * δ ^ (2 * s + 1) / 4 ≤ ∫ x in l..l + u, (h x - f x) ^ 2 ∨
    |rest X f (bump s l (l + u))| ≤ u ^ (2 * s) *
      ((1 + windowConst s) * √(u * ∫ x in l..l + u, (h x - f x) ^ 2) + windowConst s * S) := by
  have hfs := hf.continuousOn.square
  have hhs := hV.fitSpace.square _ hh.mem
  have hes : Square (h - f) := hhs.sub hfs
  have hs0 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hq0 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hΛ : 0 < 2 * s * δ := by positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hsub {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ l + u) {e : Fun} (h : Square e) :
      ∫ x in a..b, e x ^ 2 ≤ ∫ x in l..l + u, e x ^ 2 := by
    refine intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun _ => sq_nonneg _) ?_
    have h1 := (Square.mul h h).mono_set (show uIcc l (l + u) ⊆ uIcc 0 1 by
      rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr)
    simpa only [← sq] using h1
  by_cases hk : ∃ k : ℕ, k < q * (2 * s) ∧ ∀ z ∈ Z, z ∉ Ico (l + k * δ) (l + (k + 1) * δ)
  · obtain ⟨k, hk, hZ⟩ := hk
    left
    have hk1 : (k:ℝ) + 1 ≤ q * (2 * s) := by exact_mod_cast hk
    have ha : l ≤ l + k * δ := le_add_of_nonneg_right (by positivity)
    have hab : l + k * δ < l + (k + 1) * δ := by nlinarith
    have hb : l + (k + 1) * δ ≤ l + u := by rw [hu]; nlinarith
    have e1 : l + (k + 1) * δ - (l + k * δ) = δ := by ring
    have h1 := long_cell hs hf (hVZ hh.mem) (hl.trans ha) hab (hb.trans hr) hZ (D0 := D0) (by
      rw [e1]; exact (hsub ha hab.le hb (hf.square.sub (memLp_const D0))).trans he)
    rw [e1] at h1
    exact h1.trans (hsub ha hab.le hb hes)
  · right
    push Not at hk
    set I := ∫ x in l..l + u, (h x - f x) ^ 2
    set R := √(u * I)
    have hI {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ l + u) : ∫ x in a..b, |h x - f x| ≤ R := by
      have := abs_int_le hes hl hr ha hab hb
      rwa [add_sub_cancel_left] at this
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 hq _ ⟨le_rfl, by linarith⟩)
    have hlast {i : ℕ} (hi : i < q) : l + i * (2 * s * δ) + 2 * s * δ ≤ l + u := by
      have : (i:ℝ) + 1 ≤ q := by exact_mod_cast hi
      rw [hu]; nlinarith
    have hG : ∀ x ∈ Ico l (l + u), |gap s X h x| ≤ (1 + s * (2 * s) ^ s) * (u ^ (s - 1) * (S + R)) := by
      intro x hx
      set i := ⌊(x - l) / (2 * s * δ)⌋₊
      have h0 : 0 ≤ (x - l) / (2 * s * δ) := div_nonneg (by linarith [hx.1]) hΛ.le
      have hi : i < q := (Nat.floor_lt h0).mpr (by rw [div_lt_iff₀ hΛ]; linarith [hx.2])
      have hi1 : i * (2 * s * δ) ≤ x - l := (le_div_iff₀ hΛ).mp (Nat.floor_le h0)
      have hi2 : x - l < (i + 1) * (2 * s * δ) := (div_lt_iff₀ hΛ).mp (Nat.lt_floor_add_one _)
      have hβ : l ≤ l + i * (2 * s * δ) := le_add_of_nonneg_right (by positivity)
      have h1 := gap_small hs hV hX hh (β := l + i * (2 * s * δ)) (E := S + R) (hl.trans hβ) hδ
        ((hlast hi).trans hr) (fun y hy => by
          rw [gap_step X hhs hfs (hl.trans hβ) hy.1 (hy.2.trans ((hlast hi).trans hr))]
          refine (abs_sub _ _).trans (add_le_add (hS i hi y hy) ?_)
          refine le_trans ?_ (hI hβ hy.1 (hy.2.trans (hlast hi)))
          exact intervalIntegral.abs_integral_le_integral_abs hy.1)
        (fun k hk' => by
          have h2 : i * (2 * s) + 2 * k < q * (2 * s) := by nlinarith
          obtain ⟨z, hz, hz1⟩ := hk _ h2
          refine ⟨z, hz, ?_⟩
          push_cast at hz1
          convert hz1 using 2 <;> ring)
        (x := x) ⟨by linarith, by linarith⟩
      refine h1.trans ?_
      have h3 : 2 * s * δ ≤ u := by rw [hu]; exact le_mul_of_one_le_left hΛ.le hq0
      gcongr
    have h1 := rest_bump hs (fun i => Ico_subset_Icc_self (hX i)) hhs hl (by linarith : l ≤ l + u) hr hG
    have h2 := pair_bump s hes hl (by linarith : l ≤ l + u) hr
    have h3 := rest_change X hhs hfs (bump_square s (by linarith : l ≤ l + u))
    rw [add_sub_cancel_left] at h1 h2
    have h4 : (s + 1)! * u ^ (s + 1) * ((1 + s * (2 * s) ^ s) * (u ^ (s - 1) * (S + R))) =
        u ^ (2 * s) * (windowConst s * (S + R)) := by
      have : u ^ (2 * s) = u ^ (s + 1) * u ^ (s - 1) := by rw [← pow_add]; congr 1; omega
      rw [this, windowConst]; ring
    rw [h4] at h1
    have h5 : rest X f (bump s l (l + u)) = rest X h (bump s l (l + u)) + pair (h - f) (bump s l (l + u)) := by
      rw [h3]; ring
    rw [h5]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    change _ + u ^ (2 * s) * R = _
    ring

end SplineRule
