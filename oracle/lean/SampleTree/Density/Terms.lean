import SampleTree.Density.Halves

/-! # Step functions with few steps, on a lattice

The estimator chooses among finitely many step functions. Each one is a tree with a whole number z_I at each node, and the
Haar coefficient at I is a fixed unit times z_I. The sum of exp(-∑ z_I²/256) over all trees with k nodes is at most
2 · 4096^k, so no logarithm of the number of possible heights appears. -/

open MeasureTheory Set
noncomputable section
namespace SampleTree

/-- A sign and a number from 0 to Z. -/
abbrev Digit (Z : ℕ) := Bool × Fin (Z+1)
/-- Its value. -/
def Digit.z {Z : ℕ} (d : Digit Z) : ℤ := if d.1 then (d.2 : ℤ) else -(d.2 : ℤ)

lemma exists_digit {Z : ℕ} {m : ℤ} (h : |m| ≤ Z) : ∃ d : Digit Z, d.z = m := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 0 m with h0 | h0
  · exact ⟨(true, ⟨m.toNat, by omega⟩), by simp [Digit.z, h0]⟩
  · exact ⟨(false, ⟨(-m).toNat, by omega⟩), by simp [Digit.z, h0]⟩

/-- A tree of depth at most n with a digit at each node. -/
def Ter (Z : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Option (Digit Z × Ter Z n × Ter Z n)

instance terFintype (Z : ℕ) : ∀ n, Fintype (Ter Z n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => haveI := terFintype Z n; inferInstanceAs (Fintype (Option (Digit Z × Ter Z n × Ter Z n)))

/-- The step function: the top step is η z, and the unit grows by √2 from one level to the next. -/
def val {Z : ℕ} : (n : ℕ) → ℝ → Ter Z n → ℝ → ℝ
  | 0, _, _ => fun _ => 0
  | _ + 1, _, none => fun _ => 0
  | n + 1, η, some (d, a, c) => join (η * d.z) (val n (Real.sqrt 2 * η) a) (val n (Real.sqrt 2 * η) c)

/-- The number of nodes. -/
def size {Z : ℕ} : (n : ℕ) → Ter Z n → ℕ
  | 0, _ => 0
  | _ + 1, none => 0
  | n + 1, some (_, a, c) => 1 + size n a + size n c

/-- The sum of the squared digits. -/
def sqs {Z : ℕ} : (n : ℕ) → Ter Z n → ℝ
  | 0, _ => 0
  | _ + 1, none => 0
  | n + 1, some (d, a, c) => (d.z:ℝ)^2 + (sqs n a + sqs n c)

/-- The tree without nodes. -/
def nil {Z : ℕ} : (n : ℕ) → Ter Z n
  | 0 => ()
  | _ + 1 => none

variable {Z n : ℕ} {η : ℝ}

@[simp] lemma val_nil : val n η (nil (Z := Z) n) = fun _ => 0 := by cases n <;> rfl
@[simp] lemma size_nil : size n (nil (Z := Z) n) = 0 := by cases n <;> rfl

lemma bd_val (t : Ter Z n) : Bd (val n η t) := by
  induction n generalizing η with
  | zero => exact .const 0
  | succ n ih =>
    rcases t with _ | ⟨d, a, c⟩
    · exact .const 0
    · exact (ih a).join (ih c) _

lemma avg_val (t : Ter Z n) : avg (val n η t) = 0 := by
  induction n generalizing η with
  | zero => exact avg_const 0
  | succ n ih =>
    rcases t with _ | ⟨d, a, c⟩
    · exact avg_const 0
    · exact avg_join (bd_val a) (bd_val c) (ih a) (ih c)

lemma avg_val_sq (t : Ter Z n) : avg (fun x => val n η t x ^ 2) = η^2 * sqs n t := by
  induction n generalizing η with
  | zero => simp [val, sqs, avg_const]
  | succ n ih =>
    rcases t with _ | ⟨d, a, c⟩
    · simp [val, sqs, avg_const]
    · have h1 := ih (η := Real.sqrt 2 * η) a; have h2 := ih (η := Real.sqrt 2 * η) c
      have h3 := avg_join_mul (t := η * d.z) (s := η * d.z) (bd_val (η := Real.sqrt 2 * η) a) (bd_val (η := Real.sqrt 2 * η) c)
        (bd_val (η := Real.sqrt 2 * η) a) (bd_val (η := Real.sqrt 2 * η) c) (avg_val a) (avg_val c) (avg_val a) (avg_val c)
      simp only [← sq] at h3
      rw [h1, h2, mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at h3
      change avg (fun x => join (η * d.z) _ _ x ^ 2) = _
      rw [h3, sqs]; ring

lemma join_sub (t s : ℝ) (a c a' c' : ℝ → ℝ) (x : ℝ) :
    join t a c x - join s a' c' x = join (t - s) (fun x => a x - a' x) (fun x => c x - c' x) x := by
  unfold join; split_ifs <;> ring

lemma join_zero (x : ℝ) : join 0 (fun _ => 0) (fun _ => 0) x = 0 := by unfold join; split_ifs <;> simp

/-- The difference of two step functions is one, with twice as many possible digits. -/
lemma exists_diff (s t : Ter Z n) :
    ∃ r : Ter (2*Z) n, size n r ≤ size n s + size n t ∧ ∀ η x, val n η r x = val n η s x - val n η t x := by
  induction n with
  | zero => exact ⟨(), le_rfl, fun _ _ => by simp [val]⟩
  | succ n ih =>
    have bound : ∀ d : Digit Z, |d.z| ≤ Z := fun d => by
      have := d.2.2
      unfold Digit.z; rw [abs_le]; split_ifs <;> constructor <;> omega
    have key : ∀ (m : ℤ) (a c a' c' : Ter Z n), |m| ≤ 2*Z → ∃ r : Ter (2*Z) (n+1),
        size (n+1) r ≤ 1 + (size n a + size n a') + (size n c + size n c') ∧ ∀ η x, val (n+1) η r x =
          join (η * m) (fun x => val n (Real.sqrt 2 * η) a x - val n (Real.sqrt 2 * η) a' x)
            (fun x => val n (Real.sqrt 2 * η) c x - val n (Real.sqrt 2 * η) c' x) x := fun m a c a' c' hm => by
      obtain ⟨d, hd⟩ := exists_digit (Z := 2*Z) (by push_cast; exact hm)
      obtain ⟨r1, p1, p2⟩ := ih a a'
      obtain ⟨r2, q1, q2⟩ := ih c c'
      refine ⟨some (d, r1, r2), by change 1 + size n r1 + size n r2 ≤ _; omega, fun η x => ?_⟩
      change join (η * d.z) _ _ x = _
      rw [hd, funext (p2 _), funext (q2 _)]
    rcases s with _ | ⟨d, a, c⟩ <;> rcases t with _ | ⟨d', a', c'⟩
    · exact ⟨none, le_rfl, fun _ _ => by simp [val]⟩
    · obtain ⟨r, h1, h2⟩ := key (0 - d'.z) (nil n) (nil n) a' c' (by have := bound d'; rw [zero_sub, abs_neg]; omega)
      refine ⟨r, ?_, fun η x => ?_⟩
      · simp only [size_nil] at h1; change _ ≤ 0 + (1 + size n a' + size n c'); omega
      · rw [h2]; change _ = 0 - join _ _ _ x
        rw [← join_zero x, join_sub, val_nil]; push_cast; congr 1; ring
    · obtain ⟨r, h1, h2⟩ := key d.z a c (nil n) (nil n) (by have := bound d; omega)
      refine ⟨r, ?_, fun η x => ?_⟩
      · simp only [size_nil] at h1; change _ ≤ (1 + size n a + size n c) + 0; omega
      · rw [h2]; change _ = join _ _ _ x - 0
        rw [val_nil]; simp only [sub_zero]
    · obtain ⟨r, h1, h2⟩ := key (d.z - d'.z) a c a' c' ((abs_sub _ _).trans (by have := bound d; have := bound d'; omega))
      refine ⟨r, ?_, fun η x => ?_⟩
      · change _ ≤ (1 + size n a + size n c) + (1 + size n a' + size n c'); omega
      · rw [h2]; change _ = join _ _ _ x - join _ _ _ x
        rw [join_sub]; push_cast; congr 1; ring

lemma digit_sum (Z : ℕ) : ∑ d : Digit Z, Real.exp (-(d.z:ℝ)^2/256) ≤ 1024 := by
  have hρ : Real.exp (-1/256) ≤ 256/257 := by
    have h := Real.add_one_le_exp (1/256)
    rw [show (-1/256:ℝ) = -(1/256) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h
  have h1 : ∀ k : ℕ, Real.exp (-(k:ℝ)^2/256) ≤ (256/257)^k := fun k => by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hρ k)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : (k:ℝ) ≤ (k:ℝ)^2 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
    linarith
  have h2 : ∑ k : Fin (Z+1), Real.exp (-((k:ℕ):ℝ)^2/256) ≤ 257 := by
    rw [Fin.sum_univ_eq_sum_range fun k => Real.exp (-(k:ℝ)^2/256)]
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    have := (summable_geometric_of_lt_one (r := (256/257:ℝ)) (by norm_num) (by norm_num)).sum_le_tsum (Finset.range (Z+1))
      fun _ _ => by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
    norm_num at this ⊢; linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Digit.z, ite_true, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_natCast, neg_sq]
  linarith

/-- **The sum over all trees.** -/
lemma tree_sum (Z n : ℕ) : ∑ r : Ter Z n, (1/4096:ℝ)^size n r * Real.exp (-sqs n r/256) ≤ 2 := by
  induction n with
  | zero =>
    change ∑ r : Unit, _ ≤ _
    simp [size, sqs]
  | succ n ih =>
    set F : Ter Z n → ℝ := fun r => (1/4096:ℝ)^size n r * Real.exp (-sqs n r/256) with hF
    have h0 : 0 ≤ ∑ r, F r := Finset.sum_nonneg fun r _ => by positivity
    have e : ∑ r : Ter Z (n+1), (1/4096:ℝ)^size (n+1) r * Real.exp (-sqs (n+1) r/256) =
        1 + ∑ p : Digit Z × Ter Z n × Ter Z n, 1/4096 * (Real.exp (-(p.1.z:ℝ)^2/256) * (F p.2.1 * F p.2.2)) := by
      refine (Fintype.sum_option _).trans ?_
      congr 1
      · simp [size, sqs]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hF]
        rw [size, sqs, show -((p.1.z:ℝ)^2 + (sqs n p.2.1 + sqs n p.2.2))/256 = -(p.1.z:ℝ)^2/256 + (-sqs n p.2.1/256 + -sqs n p.2.2/256) by ring,
          Real.exp_add, Real.exp_add, pow_add, pow_add]
        ring
    rw [e, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    have hD := digit_sum Z
    rw [Fintype.sum_prod_type] at hD
    have h1 : (∑ x, ∑ y, Real.exp (-(Digit.z (Z := Z) (x, y):ℝ)^2/256)) * ((∑ r, F r) * ∑ r, F r) ≤ 1024 * (2 * 2) :=
      mul_le_mul hD (mul_le_mul ih ih h0 zero_le_two) (mul_nonneg h0 h0) (by norm_num)
    linarith

end SampleTree
