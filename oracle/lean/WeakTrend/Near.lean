module

public import WeakTrend.Paths
public import WeakTrend.Fail
import Mathlib.Tactic

/-! # The cells where the path is near zero

`Near K j l`: the path goes over the cell j from a height at most K to a height at least -K. These
are the only cells where a good partition can have a cut.

* `big_le`: a cell with q or more observations is rare.
* `near_noZero`: a cell near zero among k, …, e without a zero among k, …, e+m is rare.
* `near_pairs`: the pairs of cells without a cell near zero between them. -/

open Finset Real
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n i j k e m q r K M N : ℕ} {l : List ℕ}

/-! ### Cells with many observations -/

theorem tot_mono' {φ ψ : List ℕ → ℝ} (h : ∀ l, φ l ≤ ψ l) : tot M r φ ≤ tot M r ψ :=
  tot_mono fun l _ _ => h l

/-- The first cell has q or more observations. -/
theorem first_big (N r q : ℕ) : tot (N+1) r (fun l => ind (q ≤ l.headD 0)) ≤
    1/(q.factorial:ℝ) * if q ≤ r then ((N:ℝ)+1)^(r-q)/(r-q).factorial else 0 := by
  have e : tot (N+1) r (fun l => ind (q ≤ l.headD 0)) =
      ∑ c ∈ range (r+1), 1/(c.factorial:ℝ) * (ind (q ≤ c) * ((N:ℝ)^(r-c)/(r-c).factorial)) := by
    simp only [tot, List.headD_cons]
    refine sum_congr rfl fun c _ => ?_
    rw [← tot_one]; congr 1; rw [← tot_mul]
    exact tot_congr fun _ _ _ => by rw [mul_one]
  rw [e]
  split_ifs with h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show q+s+1 = q+(s+1) by ring, sum_range_add, sum_eq_zero, zero_add]
    · rw [Nat.add_sub_cancel_left, add_comm (N:ℝ), ← binom_div, mul_sum]
      refine sum_le_sum fun c hc => ?_
      rw [ind_true (Nat.le_add_right q c), one_mul, Nat.add_sub_add_left, one_pow]
      have h1 : (q.factorial:ℝ) * c.factorial ≤ (q+c).factorial := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add q c)
      have h2 : (0:ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
      have h3 : (0:ℝ) < c.factorial := by exact_mod_cast c.factorial_pos
      rw [← mul_assoc, one_div_mul_one_div]
      gcongr
    · intro c hc
      rw [ind_false (by have := mem_range.mp hc; omega)]; ring
  · rw [mul_zero]
    refine (sum_eq_zero fun c hc => ?_).le
    rw [ind_false (by have := mem_range.mp hc; omega)]; ring

theorem headD_mem (hc : ∃ c ∈ l, q ≤ c) (hl : l.length = n) :
    1 ≤ ∑ j ∈ range n, ind (q ≤ (l.drop j).headD 0) := by
  obtain ⟨c, hc, h⟩ := hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have : ind (q ≤ (l.drop j).headD 0) = 1 := ind_true (by
    rw [List.drop_eq_getElem_cons hj, List.headD_cons]; exact h)
  rw [← this]
  exact single_le_sum (f := fun j => ind (q ≤ (l.drop j).headD 0)) (fun _ _ => ind_nonneg _)
    (mem_range.mpr (by omega))

/-- **A cell with q or more observations is rare.** -/
theorem big_le (n q : ℕ) :
    tot n n (fun l => ind (∃ c ∈ l, q ≤ c)) ≤ n/(q.factorial:ℝ) * W n := by
  have hW := W_pos n
  have key (j : ℕ) (hj : j ∈ range n) :
      tot n n (fun l => ind (q ≤ (l.drop j).headD 0)) ≤ 1/(q.factorial:ℝ) * W n := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hj)
    have h1 := tot_cut j (N+1) (j+N+1) (fun _ => 1) fun l => ind (q ≤ l.headD 0)
    simp only [one_mul] at h1
    rw [show j+N+1 = j+(N+1) by ring] at h1 ⊢
    rw [h1]
    by_cases hqn : q ≤ j+(N+1)
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hqn
      have h2 : ∑ h ∈ range (j+(N+1)+1), tot j h (fun _ => 1) *
          tot (N+1) (j+(N+1)-h) (fun l => ind (q ≤ l.headD 0)) ≤
          1/(q.factorial:ℝ) * ∑ h ∈ range (s+1), (j:ℝ)^h/h.factorial * (((N:ℝ)+1)^(s-h)/(s-h).factorial) := by
        rw [show j+(N+1)+1 = s+1+q by omega, sum_range_add, mul_sum]
        have h3 : ∑ x ∈ range q, tot j (s+1+x) (fun _ => 1) *
            tot (N+1) (j+(N+1)-(s+1+x)) (fun l => ind (q ≤ l.headD 0)) ≤ 0 := by
          refine sum_nonpos fun x hx => ?_
          have := mem_range.mp hx
          have h4 := first_big N (j+(N+1)-(s+1+x)) q
          rw [ite_eq_right (by omega), mul_zero] at h4
          exact mul_nonpos_of_nonneg_of_nonpos (tot_nonneg fun _ => zero_le_one) h4
        have h5 : ∑ x ∈ range (s+1), tot j x (fun _ => 1) *
            tot (N+1) (j+(N+1)-x) (fun l => ind (q ≤ l.headD 0)) ≤ ∑ h ∈ range (s+1),
              1/(q.factorial:ℝ) * ((j:ℝ)^h/h.factorial * (((N:ℝ)+1)^(s-h)/(s-h).factorial)) := by
          refine sum_le_sum fun x hx => ?_
          have := mem_range.mp hx
          have h4 := first_big N (j+(N+1)-x) q
          rw [ite_eq_left (by omega), show j+(N+1)-x-q = s-x by omega] at h4
          rw [tot_one]
          calc _ ≤ (j:ℝ)^x/x.factorial * (1/(q.factorial:ℝ) * (((N:ℝ)+1)^(s-x)/(s-x).factorial)) := by
                gcongr
            _ = _ := by ring
        linarith
      refine h2.trans ?_
      rw [binom_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h6 : ((j:ℝ) + (N+1)) = ((j+(N+1) : ℕ):ℝ) := by push_cast; ring
      rw [h6, W, hs]
      have h7 : (((q+s).factorial:ℕ):ℝ) ≤ ((q+s:ℕ):ℝ)^q * s.factorial := by
        have h8 := Nat.factorial_mul_descFactorial (Nat.le_add_right q s)
        rw [Nat.add_sub_cancel_left] at h8
        have h9 := Nat.descFactorial_le_pow (q+s) q
        rw [← h8, mul_comm]
        exact_mod_cast Nat.mul_le_mul_right _ h9
      have h10 : (0:ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
      have h11 : (0:ℝ) < (q+s).factorial := by exact_mod_cast (q+s).factorial_pos
      rw [div_le_div_iff₀ h10 h11, pow_add]
      calc _ ≤ ((q+s:ℕ):ℝ)^s * (((q+s:ℕ):ℝ)^q * s.factorial) := by gcongr
        _ = _ := by ring
    · refine le_trans (sum_nonpos fun h hh => ?_) (mul_nonneg (by positivity) (W_pos _).le)
      have h4 := first_big N (j+(N+1)-h) q
      rw [ite_eq_right (by omega), mul_zero] at h4
      exact mul_nonpos_of_nonneg_of_nonpos (tot_nonneg fun _ => zero_le_one) h4
  calc _ ≤ tot n n (fun l => ∑ j ∈ range n, ind (q ≤ (l.drop j).headD 0)) := by
        refine tot_mono fun l hl _ => ?_
        by_cases h : ∃ c ∈ l, q ≤ c
        · rw [ind_true h]; exact headD_mem h hl
        · rw [ind_false h]; exact sum_nonneg fun _ _ => ind_nonneg _
    _ = ∑ j ∈ range n, tot n n (fun l => ind (q ≤ (l.drop j).headD 0)) := tot_sum _ _
    _ ≤ ∑ j ∈ range n, 1/(q.factorial:ℝ) * W n := sum_le_sum key
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ### Near zero -/

/-- The height of the path after i cells. -/
def ht (i : ℕ) (l : List ℕ) : ℤ := ((l.take i).sum : ℤ) - i

/-- The path goes over the cell j from a height at most K to a height at least -K. -/
def Near (K j : ℕ) (l : List ℕ) : Prop := ht (j-1) l ≤ K ∧ -(K:ℤ) ≤ ht j l

/-- The height after i cells is at most K. -/
def Low (K i : ℕ) (l : List ℕ) : Prop := |ht i l| ≤ K

/-- i is the first number from k on with height at most K. -/
def FirstLow (K k i : ℕ) (l : List ℕ) : Prop := Low K i l ∧ ∀ i', k ≤ i' → i' < i → ¬ Low K i' l

theorem low_take (h : i ≤ j) : Low K i (l.take j) ↔ Low K i l := by
  rw [Low, Low, ht, ht, List.take_take, min_eq_left h]

theorem firstLow_take : FirstLow K k i (l.take i) ↔ FirstLow K k i l := by
  unfold FirstLow
  rw [low_take le_rfl]
  exact and_congr_right fun _ => forall_congr' fun i' => forall_congr' fun _ => forall_congr' fun h =>
    by rw [low_take h.le]

theorem ht_step (hj : 0 < j) (hl : j ≤ l.length) (hq : ∀ c ∈ l, c < q) :
    ht j l ≤ ht (j-1) l + q := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h1 : l.take (i+1) = l.take i ++ [l[i]] := by rw [List.take_append_getElem]
  have h2 := hq _ (List.getElem_mem (show i < l.length by omega))
  simp only [ht, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [h1, List.sum_append]
  push_cast; simp; omega

/-- After the first low point the path soon has a zero. -/
theorem firstLow_fail {θ : ℝ} (hi : i ≤ n) (hθ : ∀ a : ℤ, |a| ≤ K → ∀ r : ℕ, (r:ℤ) + a = (n-i:ℕ) →
      tot (n-i) r (fun l => ind (¬ ∃ j, 0 < j ∧ j ≤ m ∧ At0 a j l)) ≤ θ * tot (n-i) r fun _ => 1) :
    tot n n (fun l => ind (FirstLow K k i l) * ind (¬ ∃ j, 0 < j ∧ j ≤ m ∧ At0 0 (i+j) l)) ≤
      θ * tot n n (fun l => ind (FirstLow K k i l)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left] at hθ
  rw [tot_split i N, tot_split i N, mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hh' := mem_range.mp hh
  rw [← tot_mul]
  refine tot_mono fun l hl hs => ?_
  have e1 (l' : List ℕ) : ind (FirstLow K k i (l ++ l')) = ind (FirstLow K k i l) :=
    ind_congr (by rw [← firstLow_take, List.take_left' hl])
  simp only [e1]
  by_cases hf : FirstLow K k i l
  · rw [ind_true hf]
    simp only [one_mul]
    have h1 : |((h:ℤ) - i)| ≤ K := by
      have := hf.1
      rwa [Low, ht, List.take_of_length_le hl.le, hs] at this
    have h2 := hθ (h-i) h1 (i+N-h) (by push_cast [Nat.cast_sub (show h ≤ i+N by omega)]; ring)
    refine le_trans (le_of_eq (tot_congr fun l' _ _ => ind_congr (not_congr ?_))) h2
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
    unfold At0
    rw [List.take_append, List.take_of_length_le (show l.length ≤ i+j by omega), hl,
      Nat.add_sub_cancel_left, List.sum_append, hs]
    push_cast; constructor <;> intro h <;> omega
  · rw [ind_false hf]; simp [tot_zero]

/-- **Near zero there is a zero.** -/
theorem near_noZero {θ : ℝ} (hk : 0 < k) (he : e ≤ n)
    (hθ0 : 0 ≤ θ) (hθ : ∀ i ≤ e, ∀ a : ℤ, |a| ≤ (K+q:ℕ) → ∀ r : ℕ, (r:ℤ) + a = (n-i:ℕ) →
      tot (n-i) r (fun l => ind (¬ ∃ j, 0 < j ∧ j ≤ m ∧ At0 a j l)) ≤ θ * tot (n-i) r fun _ => 1) :
    tot n n (fun l => ind (NoZero k (e+m+1) l)) - (n/(q.factorial:ℝ) + θ) * W n ≤
      tot n n (fun l => ind (∀ j, k ≤ j → j ≤ e → ¬ Near K j l)) := by
  let B (l : List ℕ) : ℝ := ∑ i ∈ Icc k e, ind (FirstLow (K+q) k i l) *
    ind (¬ ∃ j, 0 < j ∧ j ≤ m ∧ At0 0 (i+j) l)
  have h1 : tot n n B ≤ θ * W n := by
    simp only [B]
    rw [tot_sum]
    calc _ ≤ ∑ i ∈ Icc k e, θ * tot n n (fun l => ind (FirstLow (K+q) k i l)) :=
          sum_le_sum fun i hi => by
            have := mem_Icc.mp hi
            exact firstLow_fail (by omega) (hθ i this.2)
      _ = θ * tot n n (fun l => ∑ i ∈ Icc k e, ind (FirstLow (K+q) k i l)) := by
          rw [tot_sum, mul_sum]
      _ ≤ θ * W n := by
          rw [W_eq]
          refine mul_le_mul_of_nonneg_left (tot_mono' fun l => ?_) hθ0
          by_cases h : ∃ i ∈ Icc k e, FirstLow (K+q) k i l
          · obtain ⟨i, hi, h2⟩ := h
            rw [sum_eq_single_of_mem i hi]
            · exact ind_le_one _
            · intro i' hi' hne
              refine ind_false fun h3 => ?_
              rcases lt_or_gt_of_ne hne with h4 | h4
              · exact h2.2 i' (mem_Icc.mp hi').1 h4 h3.1
              · exact h3.2 i (mem_Icc.mp hi).1 h4 h2.1
          · rw [sum_eq_zero fun i hi => ind_false fun h2 => h ⟨i, hi, h2⟩]; exact zero_le_one
  have h2 := big_le n q
  have h3 : tot n n (fun l => ind (NoZero k (e+m+1) l)) ≤
      tot n n (fun l => ind (∀ j, k ≤ j → j ≤ e → ¬ Near K j l) +
        (ind (∃ c ∈ l, q ≤ c) + B l)) := by
    refine tot_mono fun l hl _ => ?_
    have hB : 0 ≤ B l := sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
    have i1 := ind_nonneg (∀ j, k ≤ j → j ≤ e → ¬ Near K j l)
    have i2 := ind_nonneg (∃ c ∈ l, q ≤ c)
    by_cases a1 : NoZero k (e+m+1) l
    swap
    · rw [ind_false a1]; positivity
    rw [ind_true a1]
    by_cases a2 : ∀ j, k ≤ j → j ≤ e → ¬ Near K j l
    · rw [ind_true a2]; linarith
    by_cases a3 : ∃ c ∈ l, q ≤ c
    · rw [ind_true a3]; linarith
    -- the first low point
    push Not at a2 a3
    obtain ⟨j, j1, j2, j3⟩ := a2
    have hs := ht_step (l := l) (j := j) (q := q) (by omega) (by omega) a3
    have hex : ∃ i, k ≤ i ∧ Low (K+q) i l := ⟨j, j1, by
      rw [Low, abs_le]; push_cast; have := j3.1; have := j3.2; constructor <;> omega⟩
    classical
    have hf := Nat.find_spec hex
    set i := Nat.find hex
    have hij : i ≤ j := Nat.find_min' hex ⟨j1, by
      rw [Low, abs_le]; push_cast; have := j3.1; have := j3.2; constructor <;> omega⟩
    have hF : FirstLow (K+q) k i l := ⟨hf.2, fun i' h4 h5 h6 => Nat.find_min hex h5 ⟨h4, h6⟩⟩
    have hN : ¬ ∃ t, 0 < t ∧ t ≤ m ∧ At0 0 (i+t) l := by
      rintro ⟨t, t1, t2, t3⟩
      exact a1 (i+t) (by omega) (by omega) t3
    have : 1 ≤ B l := by
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => ind (FirstLow (K+q) k i l) *
        ind (¬ ∃ j, 0 < j ∧ j ≤ m ∧ At0 0 (i+j) l)) (fun _ _ =>
          mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_Icc.mpr ⟨hf.1, hij.trans j2⟩))
      rw [ind_true hF, ind_true hN, one_mul]
    linarith
  rw [tot_add, tot_add] at h3
  linarith

end OracleCount.WeakTrend
