module

public import TwoNormal.HalfHits
public import TwoNormal.HalfBinom
import Mathlib.Tactic

/-!
# The tail of the number of meetings

For a line to `d ≥ k` there is a closed form (`tail_closed`). For `d = k - δ` the terms, by the place
of the `l`-th meeting, are nearly those for `k + δ`, except near the right end, and there is little
(`tail_le`, `le_tail`).
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (abelWeight abel_sum)
open TameBins.FlatPiece (birthdayTail birthdayTail_eq birthdayTail_eq_zero birthdayTail_nonneg)

variable {k l j : ℕ} {d δ : ℝ}

/-- The probability that the `l`-th meeting has the height `j`. -/
def place (k : ℕ) (d : ℝ) (l j : ℕ) : ℝ :=
  k.choose j * ((j / d) ^ j * (1 - j / d) ^ (k - j)) * exactP j l

/-- The probability of at least `l` meetings. -/
def hitTail (k : ℕ) (d : ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), if (j : ℝ) ≤ d then place k d l j else 0

theorem birthdayTail_le_one (hk : 0 < k) (l : ℕ) : birthdayTail k l ≤ 1 := by
  rcases le_or_gt l k with h | h
  · rw [birthdayTail_eq hk h, div_le_one (by positivity)]
    exact_mod_cast Nat.descFactorial_le_pow k l
  · rw [birthdayTail_eq_zero hk h]; exact zero_le_one

theorem exactP_formula (hl : 1 ≤ l) (hj : 1 ≤ j) : exactP j l = birthdayTail j l * (l / j) := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  rcases lt_or_ge j l with h | h
  · rw [birthdayTail_eq_zero hj h, exactP, Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
  rw [exactP, birthdayTail_eq hj h, abelWeight]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (l : ℝ) ≠ 0 := by simpa using hj0
    simp [this]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
    rw [show l + (r + 1) = l + r + 1 by ring] at hj0 ⊢
    have e : (l : ℝ) + ((r + 1 : ℕ) : ℝ) = ((l + r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    field_simp
    ring

theorem exactP_zero (hl : 1 ≤ l) : exactP 0 l = 0 := by
  simp [exactP, Nat.descFactorial_eq_zero_iff_lt.2 hl]

theorem exactP_nonneg (hl : 1 ≤ l) (j : ℕ) : 0 ≤ exactP j l := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [exactP_zero hl]
  · rw [exactP_formula hl hj]
    exact mul_nonneg (birthdayTail_nonneg hj l) (by positivity)

theorem exactP_le (hl : 1 ≤ l) (hj : 1 ≤ j) : exactP j l ≤ l / j := by
  rw [exactP_formula hl hj]
  exact mul_le_of_le_one_left (by positivity) (birthdayTail_le_one hj l)

theorem place_nonneg (hd : 0 < d) (hl : 1 ≤ l) (hj : (j : ℝ) ≤ d) : 0 ≤ place k d l j := by
  have h : 0 ≤ 1 - (j : ℝ) / d := sub_nonneg.2 ((div_le_one hd).2 hj)
  have := exactP_nonneg hl j
  unfold place; positivity

/-- **The closed form** for `d ≥ k`. -/
theorem tail_closed (hk : 0 < k) (hl : 1 ≤ l) (hd : (k : ℝ) ≤ d) :
    hitTail k d l = birthdayTail k l * (k / d) ^ l := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : 0 < d := hk0.trans_le hd
  have h0 : hitTail k d l = ∑ j ∈ Finset.range (k + 1), place k d l j :=
    Finset.sum_congr rfl fun j hj => ite_eq_left (le_trans
      (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hd)
  rw [h0]
  rcases lt_or_ge k l with h | h
  · rw [birthdayTail_eq_zero hk h, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    simp [place, exactP, Nat.descFactorial_eq_zero_iff_lt.2 (by omega : j < l)]
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
  have e (j : ℕ) (hj : j ≤ l + N) : place (l + N) d l j = (l + N).choose j *
      ((j.descFactorial l * abelWeight l (j - l)) * (d - j) ^ (l + N - j)) / d ^ (l + N) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [place, exactP, Nat.descFactorial_eq_zero_iff_lt.2 hl]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
    rw [place, exactP, show 1 - (j : ℝ) / d = (d - j) / d by field_simp, div_pow, div_pow]
    have : d ^ (l + N) = d ^ j * d ^ (l + N - j) := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [Finset.sum_congr rfl fun j hj => e j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
    ← Finset.sum_div, birthdayTail_eq hk h, div_mul_eq_mul_div, div_pow, mul_div_assoc',
    div_div, div_eq_div_iff (by positivity) (by positivity)]
  have key : ∑ j ∈ Finset.range (l + N + 1), ((l + N).choose j : ℝ) *
      ((j.descFactorial l * abelWeight l (j - l)) * (d - j) ^ (l + N - j)) =
        (l + N).descFactorial l * d ^ N := by
    rw [show l + N + 1 = l + (N + 1) by ring, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
    · have h := abel_sum (l : ℝ) N (d - l)
      rw [add_sub_cancel] at h
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hc : ((l + N).choose (l + i) : ℝ) * (l + i).descFactorial l =
          (l + N).descFactorial l * N.choose i := by
        have h := Nat.choose_mul (n := l + N) (k := l + i) (s := l) (by omega)
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
        exact_mod_cast (by linear_combination l.factorial * h :
          (l + N).choose (l + i) * (l.factorial * (l + i).choose l) =
            l.factorial * (l + N).choose l * N.choose i)
      rw [Nat.add_sub_cancel_left, show l + N - (l + i) = N - i by omega]
      push_cast
      rw [sub_sub]
      linear_combination abelWeight l i * (d - (l + i)) ^ (N - i) * hc
    · intro j hj
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hj)]
      simp
  rw [key, pow_add]; ring

/-! ### The comparison -/

/-- The ratio of two terms. -/
theorem place_ratio (hδ : 0 < δ) (hk : δ < k) (hj : (j : ℝ) ≤ k - δ) :
    place k (k - δ) l j = place k (k + δ) l j *
      ((((k - j : ℕ) : ℝ) - δ) / ((k - j : ℕ) + δ)) ^ (k - j) / ((k - δ) / (k + δ)) ^ k := by
  have hjk : j ≤ k := by
    have : (j : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have h1 : (0 : ℝ) < k - δ := sub_pos.2 hk
  have h2 : (0 : ℝ) < k + δ := by linarith
  have h3 : (0 : ℝ) < k - j + δ := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  rw [Nat.cast_sub hjk]
  have e1 : (1 : ℝ) - j / (k - δ) = (k - j - δ) / (k - δ) := by field_simp; ring
  have e2 : (1 : ℝ) - j / (k + δ) = (k - j + δ) / (k + δ) := by field_simp; ring
  have e3 {x : ℝ} : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add]; congr 1; omega
  rw [place, place, e1, e2]
  simp only [div_pow, e3]
  field_simp

/-- The factor between the tails is `exp (bend 1 k δ)`. -/
def bend (c : ℝ) (k : ℕ) (δ : ℝ) : ℝ := 2 * δ / (1 - (δ / (c * k)) ^ 2) - 2 * δ

/-- **The upper bound for the terms.** -/
theorem place_le (hl : 1 ≤ l) (hδ : 0 < δ) (hk : δ < k) (hj : (j : ℝ) ≤ k - δ) :
    place k (k - δ) l j ≤ Real.exp (bend 1 k δ) * place k (k + δ) l j := by
  have hk0 : (0 : ℝ) < k := hδ.trans hk
  have hjk : j < k := by
    have : (j : ℝ) < k := by linarith
    exact_mod_cast this
  have h1 : 0 ≤ place k (k + δ) l j := place_nonneg (by linarith) hl (by linarith)
  have h2 := ratio_le (i := k - j) hδ.le (by rw [Nat.cast_sub hjk.le]; linarith) (by omega)
  have h3 := le_ratio (i := k) (z := δ / (1 * k)) hδ.le (by exact_mod_cast hk0) (by rw [one_mul])
    (by rw [one_mul]; exact (div_lt_one hk0).2 hk)
  rw [place_ratio hδ hk hj, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) h3)]
  calc _ ≤ place k (k + δ) l j * Real.exp (-(2 * δ)) := by gcongr
    _ = Real.exp (bend 1 k δ) * place k (k + δ) l j *
        Real.exp (-(2 * δ / (1 - (δ / (1 * k)) ^ 2))) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; unfold bend; ring
    _ ≤ _ := by gcongr

/-- **The lower bound for the terms** that are not near the end. -/
theorem le_place (hl : 1 ≤ l) (hδ : 0 < δ) (hk : δ < k) {c : ℝ} (hc : 0 < c) (hδc : δ < c * k)
    (hj : (j : ℝ) + c * k ≤ k) :
    Real.exp (-bend c k δ) * place k (k + δ) l j ≤ place k (k - δ) l j := by
  have hk0 : (0 : ℝ) < k := hδ.trans hk
  have hj' : (j : ℝ) ≤ k - δ := by linarith
  have hjk : j < k := by
    have : (j : ℝ) < k := by linarith
    exact_mod_cast this
  have h1 : 0 ≤ place k (k + δ) l j := place_nonneg (by linarith) hl (by linarith)
  have h2 := ratio_le (i := k) hδ.le hk.le (by exact_mod_cast hk0)
  have h3 := le_ratio (i := k - j) (z := δ / (c * k)) hδ.le (by omega)
    (by rw [Nat.cast_sub hjk.le]; gcongr; linarith) ((div_lt_one (by positivity)).2 hδc)
  have h4 : 0 < ((k : ℝ) - δ) / (k + δ) := div_pos (sub_pos.2 hk) (by linarith)
  rw [place_ratio hδ hk hj', le_div_iff₀ (by positivity)]
  calc _ ≤ Real.exp (-bend c k δ) * place k (k + δ) l j * Real.exp (-(2 * δ)) := by gcongr
    _ = place k (k + δ) l j * Real.exp (-(2 * δ / (1 - (δ / (c * k)) ^ 2))) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; unfold bend; ring
    _ ≤ _ := by gcongr

theorem tail_le (hl : 1 ≤ l) (hδ : 0 < δ) (hk : δ < k) :
    hitTail k (k - δ) l ≤ Real.exp (bend 1 k δ) * hitTail k (k + δ) l := by
  have hk0 : (0 : ℝ) < k := hδ.trans hk
  rw [hitTail, hitTail, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : (j : ℝ) ≤ k - δ
  · rw [ite_eq_left h, ite_eq_left (by linarith)]; exact place_le hl hδ hk h
  · rw [ite_eq_right h]
    split_ifs with h1
    · exact mul_nonneg (Real.exp_pos _).le (place_nonneg (by linarith) hl h1)
    · simp

/-! ### Near the end -/

theorem sum_inv_sqrt (m : ℕ) : ∑ i ∈ Finset.range m, 1 / √((i : ℝ) + 1) ≤ 2 * √m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h1 : 0 < √((m : ℝ) + 1) := by positivity
    have h2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) m)
    have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ m + 1 by positivity)
    have h4 : 1 / √((m : ℝ) + 1) ≤ 2 * √((m : ℝ) + 1) - 2 * √m := by
      rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (√((m : ℝ) + 1) - √m)]
    linarith

/-- A single term near the end. -/
theorem place_end (hl : 1 ≤ l) (hd : (k : ℝ) ≤ d) {i : ℕ} (hi : 2 * i ≤ k) (hk : 0 < k) :
    place k d l (k - i) ≤ (if i = 0 then 1 else √2 * (1 / √i)) * (2 * l / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : 0 < d := hk0.trans_le hd
  have hj : 1 ≤ k - i := by omega
  have hjk : (k : ℝ) ≤ 2 * ((k - i : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - i))
  have hj0 : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by linarith
  have h1 : exactP (k - i) l ≤ 2 * l / k := by
    refine (exactP_le hl hj).trans ?_
    rw [div_le_div_iff₀ hj0 hk0]
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hq : ((k - i : ℕ) : ℝ) / d ≤ 1 := (div_le_one hd0).2 (le_trans (by exact_mod_cast Nat.sub_le k i) hd)
  have hq0 : 0 ≤ ((k - i : ℕ) : ℝ) / d := by positivity
  refine mul_le_mul ?_ h1 (exactP_nonneg hl _) (by split_ifs <;> positivity)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      one_mul, ite_true]
    exact pow_le_one₀ (by simpa using hq0) (by simpa using hq)
  · rw [ite_eq_right hi0.ne', show k - (k - i) = i by omega]
    have h2 := binom_max (i := i) (j := k - i) hi0 hj hq0 hq
    rw [show i + (k - i) = k by omega] at h2
    refine h2.trans ?_
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi0
    rw [mul_one_div, ← Real.sqrt_div two_pos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hi']
    have : (i : ℝ) + ((k - i : ℕ) : ℝ) = k := by exact_mod_cast (by omega : i + (k - i) = k)
    rw [this]; nlinarith

/-- **There is little near the end.** -/
theorem end_small (hl : 1 ≤ l) (hd : (k : ℝ) ≤ d) (hk : 0 < k) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2) :
    ∑ j ∈ Finset.range (k + 1), (if (j : ℝ) + c * k ≤ k then 0 else place k d l j) ≤
      (1 + 3 * √(c * k)) * (2 * l / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : 0 < d := hk0.trans_le hd
  set m := ⌊c * k⌋₊
  have hm : (m : ℝ) ≤ c * k := Nat.floor_le (by positivity)
  have hmk : 2 * m ≤ k := by
    have : (2 * m : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  let g (i : ℕ) : ℝ := (if i = 0 then 1 else √2 * (1 / √i)) * (2 * l / k)
  have hg (i : ℕ) : 0 ≤ g i := by simp only [g]; split_ifs <;> positivity
  rw [← Finset.sum_range_reflect]
  have h1 : ∀ i ∈ Finset.range (k + 1), (if ((k + 1 - 1 - i : ℕ) : ℝ) + c * k ≤ k then 0
      else place k d l (k + 1 - 1 - i)) ≤ if i ∈ Finset.range (m + 1) then g i else 0 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Nat.add_sub_cancel, Nat.cast_sub hik]
    split_ifs with h2 h3 h3
    · exact hg i
    · exact le_rfl
    · have := Finset.mem_range.1 h3
      exact place_end hl hd (by omega) hk
    · refine absurd (Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.le_floor ?_))) h3
      linarith [not_le.1 h2]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.range_subset_range.2 (by omega)),
    ← Finset.sum_mul, Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true]
  gcongr ?_ * _
  rw [← Finset.mul_sum, add_comm]
  push_cast
  have h2 := sum_inv_sqrt m
  have h3 : √(m : ℝ) ≤ √(c * k) := Real.sqrt_le_sqrt hm
  have h4 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5 := Real.sqrt_nonneg (m : ℝ)
  have h6 : √2 * ∑ i ∈ Finset.range m, 1 / √((i : ℝ) + 1) ≤ 3 / 2 * (2 * √m) := by gcongr
  linarith

/-- **The lower bound for the tail.** -/
theorem le_tail (hl : 1 ≤ l) (hδ : 0 < δ) (hk : δ < k) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (hδc : δ < c * k) : Real.exp (-bend c k δ) *
      (hitTail k (k + δ) l - (1 + 3 * √(c * k)) * (2 * l / k)) ≤ hitTail k (k - δ) l := by
  have hk0 : (0 : ℝ) < k := hδ.trans hk
  have h := end_small (d := k + δ) hl (by linarith) (by exact_mod_cast hk0) hc hc1
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (Real.exp_pos _).le).trans ?_
  rw [hitTail, hitTail, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [ite_eq_left (by linarith : (j : ℝ) ≤ k + δ)]
  by_cases h : (j : ℝ) + c * k ≤ k
  · rw [ite_eq_left h, sub_zero, ite_eq_left (by linarith)]
    exact le_place hl hδ hk hc hδc h
  · rw [ite_eq_right h, sub_self, mul_zero]
    split_ifs with h1
    · exact place_nonneg (by linarith) hl h1
    · exact le_rfl

end TwoNormal
