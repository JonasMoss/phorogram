import SampleTree.Density.Haar

/-! # Finite priors near the uniform density

As `SampleTree.Prior` for white noise, with functions in place of coefficients. The function `a i` has Haar coefficients at
most those of f, has mean 0 and takes its values in B. The function `θ i` comes from it by swaps, so it has the same
values. The number ν is n times the length of the interval that was stretched to [0,1). -/

open MeasureTheory Set
noncomputable section
namespace SampleTree

/-- Finitely many θ_i, all results of shrinking f and of swaps, with values in B, with ν ∫ θ_i² = E, and for which
exp(2cν⟨θ_i, θ_j⟩) has mean at most X over all pairs. -/
def DPrior (c ν : ℝ) (f : ℝ → ℝ) (E X : ℝ) (B : Set ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a θ : ι → ℝ → ℝ), (∀ i, Measurable (a i)) ∧ (∀ i x, a i x ∈ B) ∧
    (∀ i, avg (a i) = 0) ∧ (∀ i I, |step I (a i)| ≤ |step I f|) ∧ (∀ i, Swapped (a i) (θ i)) ∧ (∀ i, avg (θ i) = 0) ∧
    (∀ i, ν * avg (fun x => θ i x ^ 2) = E) ∧
    ∑ i, ∑ j, Real.exp (2 * c * ν * avg fun x => θ i x * θ j x) ≤ Fintype.card ι ^ 2 * X

variable {c ν : ℝ} {f : ℝ → ℝ} {E X E₁ X₁ E₂ X₂ K : ℝ} {B B₁ B₂ : Set ℝ}

lemma DPrior.mono (h : DPrior c ν f E X B) {X' : ℝ} {B' : Set ℝ} (hX : X ≤ X') (hB : B ⊆ B') : DPrior c ν f E X' B' := by
  obtain ⟨ι, i1, i2, a, θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨ι, i1, i2, a, θ, h1, fun i x => hB (h2 i x), h3, h4, h5, h6, h7, h8.trans ?_⟩
  gcongr

lemma DPrior.nonneg (h : DPrior c ν f E X B) : 0 ≤ X := by
  obtain ⟨ι, _, _, a, θ, -, -, -, -, -, -, -, h8⟩ := h
  have : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ ∑ i, ∑ j, Real.exp (2 * c * ν * avg fun x => θ i x * θ j x) := by positivity
  exact nonneg_of_mul_nonneg_right (h0.trans h8) (by positivity)

lemma step_zero (I : Node) : step I (fun _ => 0) = 0 := by
  induction I with
  | nil => simp [step, half, avg_const]
  | cons c I ih => rw [step]; cases c <;> exact ih

lemma DPrior.zero (c ν : ℝ) (f : ℝ → ℝ) (h0 : (0:ℝ) ∈ B) : DPrior c ν f 0 1 B :=
  ⟨Unit, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 0, fun _ => measurable_const, fun _ _ => h0,
    fun _ => avg_const 0, fun _ I => by simp [step_zero], fun _ => .refl, fun _ => avg_const 0, fun _ => by simp [avg_const],
    by simp [avg_const]⟩

lemma bd_of {g : ℝ → ℝ} (hg : Measurable g) (h : ∀ x, g x ∈ B) (hB : B ⊆ Icc (-K) K) : Bd g :=
  .of_le hg fun x => abs_le.2 (hB (h x))

/-- Independent choices at the top and in the two halves. -/
lemma DPrior.join {κ : Type} [Fintype κ] [Nonempty κ] {t : κ → ℝ} {T Y : ℝ} (hT : ∀ k, ν * t k ^ 2 = T)
    (hb : ∀ k, |t k| ≤ |step [] f|) (hY : ∑ k, ∑ l, Real.exp (2 * c * ν * (t k * t l)) ≤ Fintype.card κ ^ 2 * Y)
    (h₁ : DPrior c (ν/2) (half false f) E₁ X₁ B₁) (h₂ : DPrior c (ν/2) (half true f) E₂ X₂ B₂)
    (k1 : B₁ ⊆ Icc (-K) K) (k2 : B₂ ⊆ Icc (-K) K) (b0 : (0:ℝ) ∈ B) (b1 : ∀ k, ∀ y ∈ B₁, t k + y ∈ B)
    (b2 : ∀ k, ∀ y ∈ B₂, -t k + y ∈ B) : DPrior c ν f (T + (E₁ + E₂)) (Y * (X₁ * X₂)) B := by
  have hX₁ := h₁.nonneg
  obtain ⟨ι, _, _, a, θ, p1, p2, p3, p4, p5, p6, p7, p8⟩ := h₁
  obtain ⟨ι', _, _, a', η, q1, q2, q3, q4, q5, q6, q7, q8⟩ := h₂
  have ba := fun i => bd_of (p1 i) (p2 i) k1
  have ba' := fun i => bd_of (q1 i) (q2 i) k2
  have bt := fun i => (p5 i).bd (ba i)
  have bt' := fun i => (q5 i).bd (ba' i)
  have hm : ∀ p q : κ × ι × ι', ν * avg (fun x => SampleTree.join (t p.1) (θ p.2.1) (η p.2.2) x *
      SampleTree.join (t q.1) (θ q.2.1) (η q.2.2) x) = ν * (t p.1 * t q.1) +
      (ν/2 * avg (fun x => θ p.2.1 x * θ q.2.1 x) + ν/2 * avg fun x => η p.2.2 x * η q.2.2 x) := fun p q => by
    rw [avg_join_mul (bt _) (bt' _) (bt _) (bt' _) (p6 _) (q6 _) (p6 _) (q6 _)]; ring
  refine ⟨κ × ι × ι', inferInstance, inferInstance, fun p => SampleTree.join (t p.1) (a p.2.1) (a' p.2.2),
    fun p => SampleTree.join (t p.1) (θ p.2.1) (η p.2.2), fun p => join_meas (p1 _) (q1 _),
    fun p => join_mem b0 (p2 _) (q2 _) (b1 _) (b2 _), fun p => avg_join (ba _) (ba' _) (p3 _) (q3 _), fun p I => ?_,
    fun p => (p5 _).join (q5 _) _, fun p => avg_join (bt _) (bt' _) (p6 _) (q6 _), fun p => ?_, ?_⟩
  · rcases I with _ | ⟨_ | _, I⟩
    · rw [step_join_nil (ba _) (ba' _) (p3 _) (q3 _)]; exact hb _
    · rw [step_join_left (ba _)]; exact p4 _ I
    · rw [step_join_right (ba' _)]; exact q4 _ I
  · have h1 := p7 p.2.1; have h2 := q7 p.2.2
    simp only [sq] at h1 h2 ⊢
    rw [hm, h1, h2, ← sq, hT]
  have e : ∑ p : κ × ι × ι', ∑ q : κ × ι × ι', Real.exp (2 * c * ν * avg fun x =>
      SampleTree.join (t p.1) (θ p.2.1) (η p.2.2) x * SampleTree.join (t q.1) (θ q.2.1) (η q.2.2) x) =
      (∑ k, ∑ l, Real.exp (2 * c * ν * (t k * t l))) *
      ((∑ i, ∑ j, Real.exp (2 * c * (ν/2) * avg fun x => θ i x * θ j x)) *
        ∑ i, ∑ j, Real.exp (2 * c * (ν/2) * avg fun x => η i x * η j x)) := by
    have h1 : ∀ x : ℝ, 2 * c * ν * x = 2 * c * (ν * x) := fun x => by ring
    have h2 : ∀ x : ℝ, 2 * c * (ν/2) * x = 2 * c * (ν/2 * x) := fun x => by ring
    simp only [h1, h2, hm, mul_add, Real.exp_add, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  have hY₀ : 0 ≤ (Fintype.card κ : ℝ) ^ 2 * Y := le_trans (by positivity) hY
  rw [e]
  calc _ ≤ (Fintype.card κ ^ 2 * Y) * ((Fintype.card ι ^ 2 * X₁) * (Fintype.card ι' ^ 2 * X₂)) := by gcongr
    _ = _ := by simp only [Fintype.card_prod, Nat.cast_mul]; ring

/-- The general step where one half is uniform: all of θ goes to one of the two halves, each with probability 1/2. -/
lemma hide_gen {ι : Type} [Fintype ι] [Nonempty ι] {a θ : ι → ℝ → ℝ} (h1 : ∀ i, Measurable (a i)) (h2 : ∀ i x, a i x ∈ B)
    (h3 : ∀ i I, |step I (a i)| ≤ |step I f|) (ha : ∀ i, avg (a i) = 0) (hθ : ∀ i, Bd (θ i)) (h6 : ∀ i, avg (θ i) = 0)
    (h5 : ∀ i, Swapped (a i) (SampleTree.join 0 (θ i) fun _ => 0)) (h7 : ∀ i, ν/2 * avg (fun x => θ i x ^ 2) = E)
    (h8 : ∑ i, ∑ j, Real.exp (2 * c * (ν/2) * avg fun x => θ i x * θ j x) ≤ Fintype.card ι ^ 2 * X) :
    DPrior c ν f E (1/2 + X/2) B := by
  have z := Bd.const (α := ℝ) 0
  have z0 := avg_const 0
  have e1 : ∀ i j, 2 * c * ν * avg (fun x => SampleTree.join 0 (θ i) (fun _ => 0) x * SampleTree.join 0 (θ j) (fun _ => 0) x) =
      2 * c * (ν/2) * avg fun x => θ i x * θ j x := fun i j => by
    rw [avg_join_mul (hθ _) z (hθ _) z (h6 _) z0 (h6 _) z0]; simp only [mul_zero, z0]; ring
  have e2 : ∀ i j, 2 * c * ν * avg (fun x => SampleTree.join 0 (fun _ => 0) (θ i) x * SampleTree.join 0 (fun _ => 0) (θ j) x) =
      2 * c * (ν/2) * avg fun x => θ i x * θ j x := fun i j => by
    rw [avg_join_mul z (hθ _) z (hθ _) z0 (h6 _) z0 (h6 _)]; simp only [mul_zero, z0]; ring
  have e3 : ∀ i j, avg (fun x => SampleTree.join 0 (θ i) (fun _ => 0) x * SampleTree.join 0 (fun _ => 0) (θ j) x) = 0 := fun i j => by
    rw [avg_join_mul (hθ _) z z (hθ _) (h6 _) z0 z0 (h6 _)]; simp only [mul_zero, zero_mul, z0]; ring
  have e4 : ∀ i j, avg (fun x => SampleTree.join 0 (fun _ => 0) (θ i) x * SampleTree.join 0 (θ j) (fun _ => 0) x) = 0 := fun i j => by
    rw [avg_join_mul z (hθ _) (hθ _) z z0 (h6 _) (h6 _) z0]; simp only [mul_zero, zero_mul, z0]; ring
  refine ⟨Bool × ι, inferInstance, inferInstance, fun p => a p.2,
    fun p => if p.1 then SampleTree.join 0 (fun _ => 0) (θ p.2) else SampleTree.join 0 (θ p.2) fun _ => 0,
    fun p => h1 _, fun p => h2 _, fun p => ha _, fun p => h3 _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩
    · exact h5 i
    · exact (h5 i).flip
  · rintro ⟨_ | _, i⟩
    · exact avg_join (hθ i) z (h6 i) z0
    · exact avg_join z (hθ i) z0 (h6 i)
  · rintro ⟨_ | _, i⟩
    · have := avg_join_mul (t := 0) (s := 0) (hθ i) z (hθ i) z (h6 i) z0 (h6 i) z0
      simp only [← sq, zero_pow two_ne_zero, z0, zero_add, add_zero] at this
      simp only [Bool.false_eq_true, ite_false]
      rw [this, ← h7 i]; ring
    · have := avg_join_mul (t := 0) (s := 0) z (hθ i) z (hθ i) z0 (h6 i) z0 (h6 i)
      simp only [← sq, zero_pow two_ne_zero, z0, zero_add] at this
      simp only [ite_true]
      rw [this, ← h7 i]; ring
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, e1, e2, e3, e4,
      Finset.sum_add_distrib]
    simp only [mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    linarith

lemma DPrior.hide_left (h : DPrior c (ν/2) (half false f) E X B₁) (k : B₁ ⊆ Icc (-K) K) (b : B₁ ⊆ B) (b0 : (0:ℝ) ∈ B) :
    DPrior c ν f E (1/2 + X/2) B := by
  obtain ⟨ι, _, _, a, θ, p1, p2, p3, p4, p5, p6, p7, p8⟩ := h
  have z := Bd.const (α := ℝ) 0
  have z0 := avg_const 0
  have ba := fun i => bd_of (p1 i) (p2 i) k
  refine hide_gen (a := fun i => SampleTree.join 0 (a i) fun _ => 0) (fun i => join_meas (p1 i) measurable_const)
    (fun i => join_mem b0 (p2 i) (C := {0}) (fun _ => rfl) (fun y hy => by rw [zero_add]; exact b hy)
      fun y hy => by rw [hy, neg_zero, zero_add]; exact b0) (fun i I => ?_) (fun i => avg_join (ba i) z (p3 i) z0)
    (fun i => (p5 i).bd (ba i)) p6 (fun i => (p5 i).join .refl _) p7 p8
  rcases I with _ | ⟨_ | _, I⟩
  · rw [step_join_nil (ba i) z (p3 i) z0, abs_zero]; exact abs_nonneg _
  · rw [step_join_left (ba i)]; exact p4 i I
  · rw [step_join_right z, step_zero, abs_zero]; exact abs_nonneg _

lemma DPrior.hide_right (h : DPrior c (ν/2) (half true f) E X B₁) (k : B₁ ⊆ Icc (-K) K) (b : B₁ ⊆ B) (b0 : (0:ℝ) ∈ B) :
    DPrior c ν f E (1/2 + X/2) B := by
  obtain ⟨ι, _, _, a, θ, p1, p2, p3, p4, p5, p6, p7, p8⟩ := h
  have z := Bd.const (α := ℝ) 0
  have z0 := avg_const 0
  have ba := fun i => bd_of (p1 i) (p2 i) k
  refine hide_gen (a := fun i => SampleTree.join 0 (fun _ => 0) (a i)) (fun i => join_meas measurable_const (p1 i))
    (fun i => join_mem b0 (A := {0}) (fun _ => rfl) (p2 i) (fun y hy => by rw [hy, zero_add]; exact b0)
      fun y hy => by rw [neg_zero, zero_add]; exact b hy) (fun i I => ?_) (fun i => avg_join z (ba i) z0 (p3 i))
    (fun i => (p5 i).bd (ba i)) p6 (fun i => (Swapped.refl.join (p5 i) _).flip) p7 p8
  rcases I with _ | ⟨_ | _, I⟩
  · rw [step_join_nil z (ba i) z0 (p3 i), abs_zero]; exact abs_nonneg _
  · rw [step_join_left z, step_zero, abs_zero]; exact abs_nonneg _
  · rw [step_join_right (ba i)]; exact p4 i I

end SampleTree
