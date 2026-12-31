module
public import SecondSample.Basic
import Mathlib.Tactic

/-! One path: a partition with about two cuts near every multiple of h. Between the two there is much noise at
most places. Runs of places without a cut become one bin. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.SecondSample
open Penalised.Local BestWidth DropCuts BestCount

variable {W : Path} {S : Set ℝ} {h w L : ℝ} {n : ℕ} {P Q : ℕ → Prop}

/-- 0 if p holds, 1 if not. -/
def off (p : Prop) : ℝ := by classical exact if p then 0 else 1

theorem off_bounds (p : Prop) : 0 ≤ off p ∧ off p ≤ 1 := by unfold off; split_ifs <;> norm_num
theorem off_true {p : Prop} (h : p) : off p = 0 := by unfold off; exact ite_eq_left h
theorem off_false {p : Prop} (h : ¬p) : off p = 1 := by unfold off; exact ite_eq_right h

/-- The bias charged to place j: the bins that could start there, each with the places it must jump over. -/
def charge (P : ℕ → Prop) (h : ℝ) (n j : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), off (¬∀ a, 1 ≤ a → a ≤ k → ¬P (j+a))*(((k+1)*h+1)^3/12)

theorem charge_ge (hh : 0 ≤ h) {j k : ℕ} (hk : k ≤ n) (hP : ∀ a, 1 ≤ a → a ≤ k → ¬P (j+a)) :
    ((k+1)*h+1)^3/12 ≤ charge P h n j := by
  have := Finset.single_le_sum (f := fun k : ℕ => off (¬∀ a, 1 ≤ a → a ≤ k → ¬P (j+a))*(((k+1)*h+1)^3/12))
    (fun i _ => mul_nonneg (off_bounds _).1 (by positivity)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine le_trans (le_of_eq ?_) this
  simp only [off_false (not_not.mpr hP),one_mul]

theorem charge_nonneg (hh : 0 ≤ h) (j : ℕ) : 0 ≤ charge P h n j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (off_bounds _).1 (by positivity)

/-- P i: there is a cut near ih. Q i: there are two with much noise between them. -/
theorem walk (hh : 1 ≤ h) (hP : ∀ i, 1 ≤ i → i ≤ n → P i → ∃ c ∈ S, i*h < c ∧ c ≤ i*h+1)
    (hQ : ∀ i, 1 ≤ i → i ≤ n → P i → Q i → ∃ s ∈ S, ∃ t ∈ S, i*h < s ∧ s < t ∧ t ≤ i*h+1 ∧ w^2 ≤ noise W (s,t)) :
    ∀ i ≤ n, i = 0 ∨ P i → ∃ x l, On S 0 x l ∧ i*h ≤ x ∧ x ≤ i*h+1 ∧ l.length ≤ 2*i ∧
      total (Penalised.Local.bias 1) l ≤ ∑ j ∈ Finset.range i, charge P h n j+i ∧
      w^2*(i-∑ j ∈ Finset.range i, (off (P (j+1))+off (Q (j+1)))) ≤ total (noise W) l := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hPi
    rcases Nat.eq_zero_or_pos i with rfl|hpos
    · exact ⟨0,[],.nil _,by simp,by simp,by simp,by simp [total],by simp [total]⟩
    have hPi : P i := hPi.resolve_left (by omega)
    set R : ℕ → Prop := fun j => j = 0 ∨ P j
    set j := Nat.findGreatest R (i-1)
    have hj : j ≤ i-1 := Nat.findGreatest_le _
    have hPj : R j := Nat.findGreatest_spec (P := R) (Nat.zero_le _) (.inl rfl)
    have hn (a : ℕ) (h1 : j < a) (h2 : a < i) : ¬P a := fun hp =>
      Nat.findGreatest_is_greatest (P := R) h1 (by omega) (.inr hp)
    obtain ⟨x,l,g1,g2,g3,g4,g5,g6⟩ := ih j (by omega) (by omega) hPj
    clear_value j
    obtain ⟨k,rfl⟩ : ∃ k, i = j+k+1 := ⟨i-1-j,by omega⟩
    have hc := charge_ge (P := P) (n := n) (h := h) (by linarith) (j := j) (k := k) (by omega) fun a h1 h2 => hn _ (by omega) (by omega)
    have e : ((j+k+1:ℕ):ℝ)*h = j*h+(k+1)*h := by push_cast; ring
    have hk0 : (0:ℝ) ≤ k*h := by positivity
    have bin (y : ℝ) (h1 : x < y) (h2 : y ≤ (j+k+1:ℕ)*h+1) : Penalised.Local.bias 1 (x,y) ≤ charge P h n j := by
      refine le_trans ?_ hc
      unfold Penalised.Local.bias
      have : (y-x)^3 ≤ ((k+1)*h+1)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      simp only [one_pow,one_mul]; linarith
    have nn (y : ℝ) (h1 : x < y) : 0 ≤ noise W (x,y) := BestCount.noise_nonneg h1.le
    have sum1 : ∑ a ∈ Finset.range j, charge P h n a+charge P h n j ≤ ∑ a ∈ Finset.range (j+k+1), charge P h n a := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun a _ _ => charge_nonneg (by linarith) a
    have sum2 : ∑ a ∈ Finset.range j, (off (P (a+1))+off (Q (a+1)))+(k+off (Q (j+k+1))) ≤
        ∑ a ∈ Finset.range (j+k+1), (off (P (a+1))+off (Q (a+1))) := by
      rw [Finset.sum_range_succ,Finset.sum_range_add]
      have : (k:ℝ) ≤ ∑ a ∈ Finset.range k, (off (P (j+a+1))+off (Q (j+a+1))) := by
        calc (k:ℝ) = ∑ a ∈ Finset.range k, (1:ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun a ha => by
            have := Finset.mem_range.mp ha
            rw [off_false (hn (j+a+1) (by omega) (by omega))]; linarith [(off_bounds (Q (j+a+1))).1]
      linarith [(off_bounds (P (j+k+1))).1]
    have xle : x ≤ (j+k+1:ℕ)*h := by rw [e]; linarith
    by_cases hq : Q (j+k+1)
    · obtain ⟨s,hs,t,ht,p1,p2,p3,p4⟩ := hQ _ hpos hi hPi hq
      refine ⟨t,l++[(x,s),(s,t)],g1.append (.cons (by linarith) hs (.single p2 ht)),by linarith,p3,?_,?_,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · have c1 := bin s (by linarith) (by linarith)
        have c2 : Penalised.Local.bias 1 (s,t) ≤ 1 := by
          unfold Penalised.Local.bias
          have : (t-s)^3 ≤ 1^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          simp only [one_pow,one_mul] at this ⊢; linarith
        rw [total_append]
        have : total (Penalised.Local.bias 1) [(x,s),(s,t)] = Penalised.Local.bias 1 (x,s)+Penalised.Local.bias 1 (s,t) := by simp [total]
        rw [this]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      · rw [total_append]
        have : total (noise W) [(x,s),(s,t)] = noise W (x,s)+noise W (s,t) := by simp [total]
        rw [this]
        rw [off_true hq] at sum2
        have := mul_le_mul_of_nonneg_left sum2 (sq_nonneg w)
        have := nn s (by linarith)
        push_cast; nlinarith
    · obtain ⟨c,hc',p1,p2⟩ := hP _ hpos hi hPi
      refine ⟨c,l++[(x,c)],g1.append (.single (by linarith) hc'),p1.le,p2,?_,?_,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · have c1 := bin c (by linarith) p2
        rw [total_append]
        have : total (Penalised.Local.bias 1) [(x,c)] = Penalised.Local.bias 1 (x,c) := by simp [total]
        rw [this]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      · rw [total_append]
        have : total (noise W) [(x,c)] = noise W (x,c) := by simp [total]
        rw [this]
        rw [off_false hq] at sum2
        have := mul_le_mul_of_nonneg_left sum2 (sq_nonneg w)
        have := nn c (by linarith)
        push_cast; nlinarith

/-- The same on the whole of [0,L]. -/
theorem walk_all (hh : 1 ≤ h) (hP : ∀ i, 1 ≤ i → i ≤ n → P i → ∃ c ∈ S, i*h < c ∧ c ≤ i*h+1)
    (hQ : ∀ i, 1 ≤ i → i ≤ n → P i → Q i → ∃ s ∈ S, ∃ t ∈ S, i*h < s ∧ s < t ∧ t ≤ i*h+1 ∧ w^2 ≤ noise W (s,t))
    (hL : L ∈ S) (h1 : n*h+1 < L) (h2 : L ≤ (n+1)*h+1) : ∃ l, On S 0 L l ∧ l.length ≤ 2*n+1 ∧
      total (Penalised.Local.bias 1) l ≤ ∑ j ∈ Finset.range (n+1), charge P h n j+n ∧
      w^2*(n-∑ j ∈ Finset.range n, (off (P (j+1))+off (Q (j+1)))) ≤ total (noise W) l := by
  classical
  set R : ℕ → Prop := fun j => j = 0 ∨ P j
  set j := Nat.findGreatest R n
  have hj : j ≤ n := Nat.findGreatest_le _
  have hPj : R j := Nat.findGreatest_spec (P := R) (Nat.zero_le _) (.inl rfl)
  have hn (a : ℕ) (h1 : j < a) (h2 : a ≤ n) : ¬P a := fun hp =>
    Nat.findGreatest_is_greatest (P := R) h1 h2 (.inr hp)
  obtain ⟨x,l,g1,g2,g3,g4,g5,g6⟩ := walk (w := w) (W := W) hh hP hQ j hj hPj
  obtain ⟨k,hk⟩ : ∃ k, n = j+k := ⟨n-j,by omega⟩
  have hk' : (n:ℝ) = j+k := by exact_mod_cast hk
  have hc := charge_ge (P := P) (n := n) (h := h) (by linarith) (j := j) (k := k) (by omega) fun a h1 h2 => hn _ (by omega) (by omega)
  have hk0 : (0:ℝ) ≤ k*h := by positivity
  have hx : x < L := by rw [hk'] at h1; linarith
  refine ⟨l++[(x,L)],g1.append (.single hx hL),?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · have c1 : Penalised.Local.bias 1 (x,L) ≤ charge P h n j := by
      refine le_trans ?_ hc
      unfold Penalised.Local.bias
      rw [hk'] at h2
      have : (L-x)^3 ≤ ((k+1)*h+1)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      simp only [one_pow,one_mul]; linarith
    have sum1 : ∑ a ∈ Finset.range j, charge P h n a+charge P h n j ≤ ∑ a ∈ Finset.range (n+1), charge P h n a := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun a _ _ => charge_nonneg (by linarith) a
    rw [total_append]
    have : total (Penalised.Local.bias 1) [(x,L)] = Penalised.Local.bias 1 (x,L) := by simp [total]
    rw [this]; linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [total_append]
    have : total (noise W) [(x,L)] = noise W (x,L) := by simp [total]
    rw [this]
    have := BestCount.noise_nonneg (W := W) hx.le
    have sum2 : ∑ a ∈ Finset.range j, (off (P (a+1))+off (Q (a+1)))+k ≤
        ∑ a ∈ Finset.range n, (off (P (a+1))+off (Q (a+1))) := by
      rw [show Finset.range n = Finset.range (j+k) by rw [hk],Finset.sum_range_add]
      have : (k:ℝ) ≤ ∑ a ∈ Finset.range k, (off (P (j+a+1))+off (Q (j+a+1))) := by
        calc (k:ℝ) = ∑ a ∈ Finset.range k, (1:ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun a ha => by
            have := Finset.mem_range.mp ha
            rw [off_false (hn (j+a+1) (by omega) (by omega))]; linarith [(off_bounds (Q (j+a+1))).1]
      linarith
    have := mul_le_mul_of_nonneg_left sum2 (sq_nonneg w)
    rw [mul_sub,hk']
    nlinarith

end OracleCount.SecondSample
