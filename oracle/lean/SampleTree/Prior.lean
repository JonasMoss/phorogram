import SampleTree.Words
import SampleTree.TwoCopies

/-! # Finite priors on the results of shrinking and swapping -/

noncomputable section
namespace SampleTree

/-- There are finitely many θ_i, all results of shrinking and swapping b, that live on the words with fewer than n letters,
have the same squared norm E, and for which exp(2⟨θ_i, θ_j⟩) has mean at most X over all pairs. -/
def Prior (n : ℕ) (b : Coeff) (E X : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (θ : ι → Coeff), (∀ i, Reach b (θ i)) ∧
    (∀ i, ∀ I ∉ words n, θ i I = 0) ∧ (∀ i, dot (words n) (θ i) (θ i) = E) ∧
    ∑ i, ∑ j, Real.exp (2 * dot (words n) (θ i) (θ j)) ≤ Fintype.card ι ^ 2 * X

variable {n : ℕ} {b : Coeff} {E X E₁ X₁ E₂ X₂ : ℝ}

lemma Prior.mono (h : Prior n b E X) {X' : ℝ} (hX : X ≤ X') : Prior n b E X' := by
  obtain ⟨ι, i1, i2, θ, h1, h2, h3, h4⟩ := h
  refine ⟨ι, i1, i2, θ, h1, h2, h3, le_trans h4 ?_⟩
  gcongr

lemma Prior.nonneg (h : Prior n b E X) : 0 ≤ X := by
  obtain ⟨ι, _, _, θ, h1, h2, h3, h4⟩ := h
  have : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ ∑ i, ∑ j, Real.exp (2 * dot (words n) (θ i) (θ j)) := by positivity
  exact nonneg_of_mul_nonneg_right (h0.trans h4) (by positivity)

lemma Prior.zero (n : ℕ) (b : Coeff) : Prior n b 0 1 :=
  ⟨Unit, inferInstance, inferInstance, fun _ => 0, fun _ => .zero b, by simp, by simp [dot], by simp [dot]⟩

lemma dot_node (n : ℕ) (s t : ℝ) (a c a' c' : Coeff) :
    dot (words (n+1)) (node s a c) (node t a' c') = s * t + (dot (words n) a a' + dot (words n) c c') := by
  simp [dot, sum_words, node]

lemma node_off {t : ℝ} {a c : Coeff} (ha : ∀ I ∉ words n, a I = 0) (hc : ∀ I ∉ words n, c I = 0) :
    ∀ I ∉ words (n+1), node t a c I = 0 := fun I hI => by
  rw [mem_words] at hI
  rcases I with _ | ⟨_ | _, I⟩
  · simp at hI
  · exact ha I (by rw [mem_words]; simpa using hI)
  · exact hc I (by rw [mem_words]; simpa using hI)

/-- Independent choices at the top and in the two halves. -/
lemma Prior.join {κ : Type} [Fintype κ] [Nonempty κ] {t : κ → ℝ} {T Y : ℝ} (hT : ∀ k, t k ^ 2 = T)
    (hb : ∀ k, |t k| ≤ |b []|) (hY : ∑ k, ∑ l, Real.exp (2 * (t k * t l)) ≤ Fintype.card κ ^ 2 * Y)
    (h₁ : Prior n (left b) E₁ X₁) (h₂ : Prior n (right b) E₂ X₂) :
    Prior (n+1) b (T + (E₁ + E₂)) (Y * (X₁ * X₂)) := by
  have hX₁ := h₁.nonneg
  obtain ⟨ι, _, _, θ, a1, a2, a3, a4⟩ := h₁
  obtain ⟨ι', _, _, η, b1, b2, b3, b4⟩ := h₂
  refine ⟨κ × ι × ι', inferInstance, inferInstance, fun p => node (t p.1) (θ p.2.1) (η p.2.2),
    fun p => .node (hb _) (a1 _) (b1 _), fun p => node_off (a2 _) (b2 _),
    fun p => by rw [dot_node, a3, b3, ← sq, hT], ?_⟩
  have e : ∑ p : κ × ι × ι', ∑ q : κ × ι × ι', Real.exp (2 * dot (words (n+1)) (node (t p.1) (θ p.2.1) (η p.2.2))
      (node (t q.1) (θ q.2.1) (η q.2.2))) = (∑ k, ∑ l, Real.exp (2 * (t k * t l))) *
      ((∑ i, ∑ j, Real.exp (2 * dot (words n) (θ i) (θ j))) * ∑ i, ∑ j, Real.exp (2 * dot (words n) (η i) (η j))) := by
    simp only [dot_node, mul_add, Real.exp_add, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  have hY₀ : 0 ≤ (Fintype.card κ : ℝ) ^ 2 * Y := le_trans (by positivity) hY
  rw [e]
  calc _ ≤ (Fintype.card κ ^ 2 * Y) * ((Fintype.card ι ^ 2 * X₁) * (Fintype.card ι' ^ 2 * X₂)) := by gcongr
    _ = _ := by simp only [Fintype.card_prod, Nat.cast_mul]; ring

/-- All of it goes to one of the two halves, each with probability 1/2. -/
lemma hide {ι : Type} [Fintype ι] [Nonempty ι] {θ : ι → Coeff} (h1 : ∀ i, Reach b (node 0 (θ i) 0))
    (h2 : ∀ i, ∀ I ∉ words n, θ i I = 0) (h3 : ∀ i, dot (words n) (θ i) (θ i) = E)
    (h4 : ∑ i, ∑ j, Real.exp (2 * dot (words n) (θ i) (θ j)) ≤ Fintype.card ι ^ 2 * X) :
    Prior (n+1) b E (1/2 + X/2) := by
  have z1 : ∀ a, dot (words n) a 0 = 0 := fun a => by simp [dot]
  have z2 : ∀ a, dot (words n) 0 a = 0 := fun a => by simp [dot]
  refine ⟨Bool × ι, inferInstance, inferInstance, fun p => if p.1 then node 0 0 (θ p.2) else node 0 (θ p.2) 0,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩
    · exact h1 i
    · exact (h1 i).flip
  · rintro ⟨_ | _, i⟩
    · exact node_off (h2 i) (by simp)
    · exact node_off (by simp) (h2 i)
  · rintro ⟨_ | _, i⟩ <;> simp [dot_node, h3, z1]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, dot_node, z1, z2,
      Finset.sum_add_distrib]
    simp only [mul_zero, add_zero, zero_add, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    linarith

lemma Prior.hide_left (h : Prior n (left b) E X) : Prior (n+1) b E (1/2 + X/2) := by
  obtain ⟨ι, _, _, θ, a1, a2, a3, a4⟩ := h
  exact hide (fun i => .node (by simp) (a1 i) (.zero _)) a2 a3 a4

lemma Prior.hide_right (h : Prior n (right b) E X) : Prior (n+1) b E (1/2 + X/2) := by
  obtain ⟨ι, _, _, θ, a1, a2, a3, a4⟩ := h
  exact hide (fun i => (Reach.node (by simp) (.zero _) (a1 i)).flip) a2 a3 a4

end SampleTree
