import PricedTree.Grid

/-! What the integer program of `Grid` computes, as sums over lists of masses. -/
open Finset
namespace OracleCount.PricedTree.Grid

@[simp] theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

theorem N_pos : 0 < N := by decide
theorem B_pos : 0 < B := by decide
theorem N_lt : N^3 < B := by decide +kernel

attribute [local irreducible] N B

theorem sum_three {R : Type} [CommSemiring R] (I J : Finset ℕ) (u v : ℕ → R) :
    (∑ i ∈ I, u i) * (∑ i ∈ I, u i) * ∑ i ∈ J, v i = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ J, u a * u b * v c := by
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun b _ => by rw [mul_sum]

/-- The i-th digit in base B. -/
def dig (n i : ℕ) : ℕ := n / B^i % B

theorem dig_zero (n : ℕ) : dig n 0 = n % B := by simp [dig]
theorem dig_succ (n i : ℕ) : dig n (i+1) = dig (n/B) i := by
  unfold dig; rw [pow_succ', Nat.div_div_eq_div_mul]
theorem dig_add (n k i : ℕ) : dig n (k+i) = dig (n/B^k) i := by
  unfold dig; rw [pow_add, Nat.div_div_eq_div_mul]

theorem dig_sum {D : ℕ} {M : ℕ → ℕ} (h : ∀ i, M i < B) {j : ℕ} (hj : j < D) :
    dig (∑ i ∈ range D, M i * B^i) j = M j := by
  induction j generalizing D M with
  | zero =>
    obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [dig_zero, sum_range_succ', pow_zero, mul_one,
      sum_congr rfl fun i _ => show M (i+1) * B^(i+1) = B * (M (i+1) * B^i) by ring, ← mul_sum,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0)]
  | succ j ih =>
    obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    rw [dig_succ, sum_range_succ', pow_zero, mul_one,
      sum_congr rfl fun i _ => show M (i+1) * B^(i+1) = B * (M (i+1) * B^i) by ring, ← mul_sum,
      Nat.mul_add_div B_pos, Nat.div_eq_of_lt (h 0), add_zero]
    exact ih (fun i => h (i+1)) (by omega)

/-- If n is a sum of masses w at places p, with total below B, its digits collect these masses. -/
theorem dig_collect {ι : Type} (I : Finset ι) (w p : ι → ℕ) {D : ℕ} (hp : ∀ i ∈ I, p i < D)
    (hw : ∑ i ∈ I, w i < B) (f : ℕ → ℝ) :
    ∑ j ∈ range D, (dig (∑ i ∈ I, w i * B^(p i)) j : ℝ) * f j = ∑ i ∈ I, (w i : ℝ) * f (p i) := by
  classical
  let M (j : ℕ) : ℕ := ∑ i ∈ I with p i = j, w i
  have hM (j : ℕ) : M j < B := (sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw
  have hm : ∀ i ∈ I, p i ∈ range D := fun i hi => mem_range.mpr (hp i hi)
  have e : ∑ i ∈ I, w i * B^(p i) = ∑ j ∈ range D, M j * B^j := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [e, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => ?_
  rw [dig_sum hM (mem_range.mp hj), Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- The integer g is the law with masses e(0),…,e(K-1), of sum N. -/
def Law (K g : ℕ) (e : ℕ → ℕ) : Prop := ∑ i ∈ range K, e i = N ∧ g = ∑ i ∈ range K, e i * B^i

/-- The sum of f over the threefold convolution. -/
def triple (K Q : ℕ) (e z : ℕ → ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range K, ∑ b ∈ range K, ∑ c ∈ range Q, (e a : ℝ) * e b * z c * f (a+b+c)

theorem dig_triple {K Q g q D : ℕ} {e z : ℕ → ℕ} (hg : Law K g e) (hq : Law Q q z)
    (hD : 2*K + Q ≤ D) (f : ℕ → ℝ) :
    ∑ j ∈ range D, (dig (g^2*q) j : ℝ) * f j = triple K Q e z f := by
  let I := range K ×ˢ range K ×ˢ range Q
  let w (x : ℕ × ℕ × ℕ) := e x.1 * e x.2.1 * z x.2.2
  let p (x : ℕ × ℕ × ℕ) := x.1 + x.2.1 + x.2.2
  have hw : ∑ x ∈ I, w x = N^3 := by
    simp only [I, w, sum_product]
    calc _ = (∑ i ∈ range K, e i) * (∑ i ∈ range K, e i) * ∑ i ∈ range Q, z i := by
          rw [sum_three]
      _ = N^3 := by rw [hg.1, hq.1]; ring
  have hn : g^2*q = ∑ x ∈ I, w x * B^(p x) := by
    simp only [I, w, p, sum_product]
    calc _ = (∑ i ∈ range K, e i * B^i) * (∑ i ∈ range K, e i * B^i) * ∑ i ∈ range Q, z i * B^i := by
          rw [← hg.2, ← hq.2]; ring
      _ = _ := by
          rw [sum_three]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
          rw [pow_add, pow_add]; ring
  rw [hn, dig_collect I w p (fun x hx => ?_) (hw.trans_lt N_lt)]
  · simp only [I, w, p, sum_product, triple]; push_cast; rfl
  · simp only [I, mem_product, mem_range] at hx; simp only [p]; omega

theorem dig_total {K Q g q D : ℕ} {e z : ℕ → ℕ} (hg : Law K g e) (hq : Law Q q z)
    (hD : 2*K + Q ≤ D) : ∑ j ∈ range D, dig (g^2*q) j = N^3 := by
  have h := dig_triple hg hq hD fun _ => 1
  have h2 : triple K Q e z (fun _ => 1) = (∑ i ∈ range K, (e i:ℝ)) * (∑ i ∈ range K, (e i:ℝ)) *
      ∑ i ∈ range Q, (z i:ℝ) := by
    rw [sum_three]; simp only [triple, mul_one]
  rw [h2, ← Nat.cast_sum, ← Nat.cast_sum, hg.1, hq.1] at h
  simp only [mul_one] at h
  have : ((∑ j ∈ range D, dig (g^2*q) j : ℕ):ℝ) = ((N^3:ℕ):ℝ) := by push_cast; rw [h]; ring
  exact_mod_cast this

theorem digitSum_eq (k n s : ℕ) : digitSum k n s = s + ∑ i ∈ range k, dig n i := by
  induction k generalizing n s with
  | zero => simp [digitSum]
  | succ k ih =>
    rw [digitSum, force_eq, force_eq, ih, sum_range_succ', dig_zero]
    simp only [dig_succ]; ring

theorem round_eq (r k n s p w : ℕ) : round r k n s p w =
    (N - (s + ∑ i ∈ range k, dig n i / N^2 + (∑ i ∈ range r, dig n (k+i)) / N^2)) +
      B * (p + w * ∑ i ∈ range k, dig n i / N^2 * B^i +
        (∑ i ∈ range r, dig n (k+i)) / N^2 * (w * B^k)) := by
  induction k generalizing n s p w with
  | zero => simp [round, digitSum_eq]
  | succ k ih =>
    rw [round]
    simp only [force_eq]
    rw [ih, sum_range_succ', sum_range_succ', dig_zero]
    simp only [dig_succ, show ∀ i, k+1+i = (k+i)+1 from fun i => by ring]
    congr 1
    · congr 1; ring
    · simp only [pow_succ, ← mul_assoc, ← sum_mul]; ring

/-- The masses after one step. -/
theorem step_law {K Q T C r g q : ℕ} {e z : ℕ → ℕ} (hC : 0 < C) (hK : K = C+1) (hg : Law K g e)
    (hq : Law Q q z) (hr : 2*K + Q ≤ T+1+(C-1)+r) :
    ∃ e', Law K (step q T C r g) e' ∧ ∀ f : ℕ → ℝ, Monotone f →
      (N:ℝ)^2 * ∑ i ∈ range K, (e' i:ℝ) * f i ≤ triple K Q e z fun i => f (i - T) := by
  obtain ⟨C, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hC.ne'
  subst hK
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  set n := g^2*q
  let a (i : ℕ) := dig n (T+1+i) / N^2
  let l := (∑ i ∈ range r, dig n (T+1+(C+i))) / N^2
  let S := ∑ i ∈ range C, a i + l
  have tot := dig_total hg hq hr
  rw [sum_range_add _ (T+1+C) r, sum_range_add _ (T+1) C] at tot
  have hN2 : 0 < N^2 := pow_pos N_pos 2
  have hS : S * N^2 ≤ N^3 := by
    rw [← tot]
    simp only [S, add_mul, sum_mul]
    have h1 : ∑ i ∈ range C, a i * N^2 ≤ ∑ i ∈ range C, dig n (T+1+i) :=
      sum_le_sum fun i _ => Nat.div_mul_le_self _ _
    have h2 : l * N^2 ≤ ∑ i ∈ range r, dig n (T+1+C+i) := by
      refine (Nat.div_mul_le_self _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      rw [← add_assoc (T+1) C i]
    have : ∑ i ∈ range C, dig n (T+1+i) + ∑ i ∈ range r, dig n (T+1+C+i) ≤ N^3 := by
      rw [← tot, add_assoc (∑ x ∈ range (T+1), dig n x)]; exact Nat.le_add_left _ _
    rw [tot]
    exact (add_le_add h1 h2).trans this
  have hSN : S ≤ N := by
    rw [pow_succ' N 2] at hS
    exact Nat.le_of_mul_le_mul_right hS hN2
  let e' : ℕ → ℕ := fun i => if i = 0 then N - S else if i ≤ C then a (i-1) else l
  have es (φ : ℕ → ℕ → ℕ) : ∑ i ∈ range (C+1+1), φ i (e' i) =
      φ 0 (N-S) + ∑ i ∈ range C, φ (i+1) (a i) + φ (C+1) l := by
    rw [sum_range_succ', sum_range_succ]
    have : ∑ i ∈ range C, φ (i+1) (e' (i+1)) = ∑ i ∈ range C, φ (i+1) (a i) :=
      sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        simp [e', show i+1 ≤ C by omega]
    rw [this]
    simp [e']; ring
  refine ⟨e', ⟨?_, ?_⟩, fun f hf => ?_⟩
  · rw [es fun _ x => x]; simp only [S] at *; omega
  · rw [step, Nat.add_sub_cancel, round_eq, es fun i x => x * B^i]
    simp only [← dig_add, zero_add, one_mul, pow_zero, mul_one, mul_add, mul_sum]
    simp only [S, a, l, add_assoc]
    congr 1; congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  · rw [← dig_triple hg hq hr, sum_range_add _ (T+1+C) r, sum_range_add _ (T+1) C]
    have es' : ∑ i ∈ range (C+1+1), (e' i:ℝ) * f i =
        (N-S:ℕ) * f 0 + ∑ i ∈ range C, (a i:ℝ) * f (i+1) + l * f (C+1) := by
      rw [sum_range_succ', sum_range_succ]
      have : ∑ i ∈ range C, (e' (i+1):ℝ) * f (i+1) = ∑ i ∈ range C, (a i:ℝ) * f (i+1) :=
        sum_congr rfl fun i hi => by
          have := mem_range.mp hi
          simp [e', show i+1 ≤ C by omega]
      rw [this]
      simp [e']; ring
    rw [es', Nat.cast_sub hSN]
    have f0 (i : ℕ) : 0 ≤ f i - f 0 := sub_nonneg.mpr (hf (Nat.zero_le i))
    have t : ((∑ i ∈ range (T+1), dig n i : ℕ):ℝ) + (∑ i ∈ range C, dig n (T+1+i) : ℕ) +
        (∑ i ∈ range r, dig n (T+1+C+i) : ℕ) = (N:ℝ)^3 := by exact_mod_cast tot
    push_cast at t
    have h1 : ∑ i ∈ range (T+1), (dig n i:ℝ) * f (i-T) = (∑ i ∈ range (T+1), (dig n i:ℝ)) * f 0 := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    have h2 : (N:ℝ)^2 * ∑ i ∈ range C, (a i:ℝ) * (f (i+1) - f 0) ≤
        ∑ i ∈ range C, (dig n (T+1+i):ℝ) * (f (T+1+i-T) - f 0) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [show T+1+i-T = i+1 by omega, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (f0 _)
      have := Nat.mul_div_le (dig n (T+1+i)) (N^2)
      exact_mod_cast this
    have h3 : (N:ℝ)^2 * ((l:ℝ) * (f (C+1) - f 0)) ≤
        ∑ i ∈ range r, (dig n (T+1+C+i):ℝ) * (f (T+1+C+i-T) - f 0) := by
      have : (N:ℝ)^2 * l ≤ ∑ i ∈ range r, (dig n (T+1+C+i):ℝ) := by
        have := Nat.mul_div_le (∑ i ∈ range r, dig n (T+1+(C+i))) (N^2)
        simp only [l, add_assoc] at *
        exact_mod_cast this
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right this (f0 _)).trans ?_
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hf (by omega)) _) (Nat.cast_nonneg _)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h2 h3
    rw [h1]
    have hSr : (S:ℝ) = ∑ i ∈ range C, (a i:ℝ) + l := by simp [S]
    rw [hSr]
    have t' := congrArg (· * f 0) t
    simp only [add_mul] at t'
    simp only [mul_add, mul_sub, sub_mul, add_mul] at *
    nlinarith

end OracleCount.PricedTree.Grid
