import SampleTree.Prior

/-! # Hiding the large coefficients

One induction on the depth. A coefficient with b_I² ≥ 1 is visible. Energy from visible coefficients is sent up. It is
hidden at the nodes above, at most one unit at each, where only one half has visible coefficients. What has not been
hidden yet is the surplus e. -/

noncomputable section
namespace SampleTree

/-- The square of a visible coefficient. -/
def big (x : ℝ) : ℝ := if 1 ≤ x^2 then x^2 else 0
/-- The square of an invisible coefficient. -/
def small (x : ℝ) : ℝ := if 1 ≤ x^2 then 0 else x^2
/-- The energy of the visible coefficients. -/
def energy (n : ℕ) (b : Coeff) : ℝ := ∑ I ∈ words n, big (b I)
/-- The number of visible coefficients. -/
def count (n : ℕ) (b : Coeff) : ℕ := ∑ I ∈ words n, if 1 ≤ b I ^ 2 then 1 else 0
/-- The cost of the best tree that is not empty, for the visible coefficients. -/
def grown : ℕ → Coeff → ℝ
  | 0, _ => 0
  | n + 1, b => 1 + min (energy n (left b)) (grown n (left b)) + min (energy n (right b)) (grown n (right b))

lemma big_nonneg (x : ℝ) : 0 ≤ big x := by unfold big; split_ifs <;> positivity
lemma big_le (x : ℝ) : big x ≤ x^2 := by unfold big; split_ifs; exacts [le_rfl, sq_nonneg x]
lemma big_add_small (x : ℝ) : big x + small x = x^2 := by unfold big small; split_ifs; exacts [add_zero _, zero_add _]
lemma energy_nonneg (n : ℕ) (b : Coeff) : 0 ≤ energy n b := Finset.sum_nonneg fun _ _ => big_nonneg _
lemma energy_succ (n : ℕ) (b : Coeff) : energy (n+1) b = big (b []) + (energy n (left b) + energy n (right b)) :=
  sum_words _ _
lemma count_succ (n : ℕ) (b : Coeff) :
    count (n+1) b = (if 1 ≤ b [] ^ 2 then 1 else 0) + (count n (left b) + count n (right b)) := sum_words _ _
lemma grown_nonneg (n : ℕ) (b : Coeff) : 0 ≤ grown n b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    have := le_min (energy_nonneg n (left b)) (ih (left b))
    have := le_min (energy_nonneg n (right b)) (ih (right b))
    rw [grown]; linarith
lemma energy_eq_zero {n : ℕ} {b : Coeff} (h : count n b = 0) : energy n b = 0 := by
  refine Finset.sum_eq_zero fun I hI => ?_
  have := Finset.sum_eq_zero_iff.1 h I hI
  simp only [big]; split_ifs at this ⊢; rfl

lemma split_sum {u₀ u₁ u₂ l₀ l₁ l₂ e : ℝ} (h0 : l₀ ≤ u₀) (h1 : l₁ ≤ u₁) (h2 : l₂ ≤ u₂) (hl : l₀ + l₁ + l₂ ≤ e)
    (hu : e ≤ u₀ + u₁ + u₂) :
    ∃ e₀ e₁ e₂, l₀ ≤ e₀ ∧ e₀ ≤ u₀ ∧ l₁ ≤ e₁ ∧ e₁ ≤ u₁ ∧ l₂ ≤ e₂ ∧ e₂ ≤ u₂ ∧ e₀ + e₁ + e₂ = e := by
  by_cases c0 : e ≤ u₀ + l₁ + l₂
  · exact ⟨e - l₁ - l₂, l₁, l₂, by linarith, by linarith, le_rfl, h1, le_rfl, h2, by ring⟩
  by_cases c1 : e ≤ u₀ + u₁ + l₂
  · exact ⟨u₀, e - u₀ - l₂, l₂, h0, le_rfl, by linarith, by linarith, le_rfl, h2, by ring⟩
  exact ⟨u₀, u₁, e - u₀ - u₁, h0, le_rfl, h1, le_rfl, by linarith, by linarith, by ring⟩

/-- How to divide the surplus between the top and the two halves. -/
lemma split_surplus {w W₁ W₂ G₁ G₂ e : ℝ} (hw : 0 ≤ w) (h1 : 0 ≤ W₁) (h2 : 0 ≤ W₂) (g1 : 0 ≤ G₁) (g2 : 0 ≤ G₂)
    (he : 0 ≤ e) (hW : e ≤ w + (W₁ + W₂)) :
    ∃ e₀ e₁ e₂, 0 ≤ e₀ ∧ e₀ ≤ w ∧ 0 ≤ e₁ ∧ e₁ ≤ W₁ ∧ 0 ≤ e₂ ∧ e₂ ≤ W₂ ∧ e₀ + e₁ + e₂ = e ∧
      min (w + (W₁ + W₂) - e) (1 + min W₁ G₁ + min W₂ G₂) ≤ min (W₁ - e₁) G₁ + min (W₂ - e₂) G₂ + 1 := by
  have a1 := min_le_left W₁ G₁
  have a2 := min_le_left W₂ G₂
  have b1 := le_min h1 g1
  have b2 := le_min h2 g2
  by_cases c : e ≤ w + (W₁ - min W₁ G₁) + (W₂ - min W₂ G₂)
  · obtain ⟨e₀, e₁, e₂, p0, q0, p1, q1, p2, q2, hs⟩ := split_sum hw (sub_nonneg.2 a1) (sub_nonneg.2 a2) (by simpa using he) c
    refine ⟨e₀, e₁, e₂, p0, q0, p1, by linarith, p2, by linarith, hs, (min_le_right _ _).trans ?_⟩
    have := le_min (by linarith : min W₁ G₁ ≤ W₁ - e₁) (min_le_right W₁ G₁)
    have := le_min (by linarith : min W₂ G₂ ≤ W₂ - e₂) (min_le_right W₂ G₂)
    linarith
  · obtain ⟨e₀, e₁, e₂, p0, q0, p1, q1, p2, q2, hs⟩ := split_sum (le_refl w) (sub_le_self W₁ b1) (sub_le_self W₂ b2)
      (not_le.1 c).le (by linarith)
    refine ⟨e₀, e₁, e₂, hw.trans p0, q0, (sub_nonneg.2 a1).trans p1, q1, (sub_nonneg.2 a2).trans p2, q2, hs,
      (min_le_left _ _).trans ?_⟩
    rw [min_eq_left ((by linarith : W₁ - e₁ ≤ min W₁ G₁).trans (min_le_right _ _)),
      min_eq_left ((by linarith : W₂ - e₂ ≤ min W₂ G₂).trans (min_le_right _ _))]
    linarith

lemma exp_two_fifths : Real.exp (2/5) ≤ 3/2 := by
  have h := Real.exp_bound' (x := 2/5) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- One step up where only one half has visible coefficients. -/
lemma hide_step {e e' : ℝ} {k : ℕ} (he : 0 ≤ e) (h : e' ≤ e + 1) (hk : 1 ≤ k) :
    1/2 + Real.exp (2*e'/5) * 2^k / 2 ≤ Real.exp (2*e/5) * 2^k := by
  have h1 : Real.exp (2*e'/5) ≤ Real.exp (2*e/5) * (3/2) := by
    refine (Real.exp_le_exp.2 (by linarith : 2*e'/5 ≤ 2*e/5 + 2/5)).trans ?_
    rw [Real.exp_add]; gcongr; exact exp_two_fifths
  have h2 : 1 ≤ Real.exp (2*e/5) := Real.one_le_exp (by positivity)
  have h3 : (2:ℝ) ≤ 2^k := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hk
  have h4 : 2 ≤ Real.exp (2*e/5) * 2^k := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 2^k)]

/-- A prior with surplus e that hides h, where h is as large as the tree needs. -/
def Hides (n : ℕ) (b : Coeff) : Prop := ∀ e, 0 ≤ e → e ≤ energy n b → ∃ h : ℝ,
  Prior n b ((h + e)/5) (Real.exp (2*e/5) * 2^(2 * count n b - 1)) ∧
  min (energy n b - e) (grown n b) ≤ h + (2 * count n b - 1 : ℕ)

/-- The step where only the half c has visible coefficients. -/
lemma hides_step {n : ℕ} {b c : Coeff} (hp : ∀ {E X}, Prior n c E X → Prior (n+1) b E (1/2 + X/2)) (ih : Hides n c)
    (hW : energy (n+1) b = energy n c) (hk : count (n+1) b = count n c) (h1 : 1 ≤ count n c)
    (hg : grown (n+1) b = 1 + min (energy n c) (grown n c)) : Hides (n+1) b := by
  intro e he heW
  rw [hW] at heW
  obtain ⟨h, h2, h3⟩ := ih (min (e+1) (energy n c)) (le_min (by linarith) (he.trans heW)) (min_le_right _ _)
  have hle := min_le_left (e+1) (energy n c)
  refine ⟨h + (min (e+1) (energy n c) - e), ?_, ?_⟩
  · rw [hk]; convert (hp h2).mono (hide_step he hle (by omega)) using 1; ring
  · rw [hW, hk, hg]
    rcases le_total (e+1) (energy n c) with c1 | c1
    · rw [min_eq_left c1] at h3 ⊢
      have : min (energy n c - e) (1 + min (energy n c) (grown n c)) ≤ 1 + min (energy n c - (e+1)) (grown n c) := by
        have p1 := min_le_left (energy n c - e) (1 + min (energy n c) (grown n c))
        have p2 := min_le_right (energy n c - e) (1 + min (energy n c) (grown n c))
        have p3 := min_le_right (energy n c) (grown n c)
        rcases min_choice (energy n c - (e+1)) (grown n c) with q | q <;> rw [q] <;> linarith
      linarith
    · rw [min_eq_right c1] at h3 ⊢
      rw [sub_self, min_eq_left (grown_nonneg _ _)] at h3
      linarith [min_le_left (energy n c - e) (1 + min (energy n c) (grown n c))]

theorem hides (n : ℕ) (b : Coeff) : Hides n b := by
  induction n generalizing b with
  | zero =>
    intro e he h
    have h0 : energy 0 b = 0 := by simp [energy, words]
    obtain rfl : e = 0 := le_antisymm (h0 ▸ h) he
    exact ⟨0, by simpa [count, words] using Prior.zero 0 b, by simp [h0, grown]⟩
  | succ n ih =>
    have hc := count_succ n b
    have hW := energy_succ n b
    by_cases h0 : count (n+1) b = 0
    · intro e he h
      have h1 := energy_eq_zero h0
      obtain rfl : e = 0 := le_antisymm (h1 ▸ h) he
      exact ⟨0, by simpa [h0] using Prior.zero (n+1) b, by simp [h1, grown_nonneg]⟩
    by_cases hj : 2 * count n (left b) - 1 + (2 * count n (right b) - 1) + 1 ≤ 2 * count (n+1) b - 1
    · intro e he h
      rw [hW] at h
      obtain ⟨e₀, e₁, e₂, p0, q0, p1, q1, p2, q2, hs, hm⟩ := split_surplus (big_nonneg (b [])) (energy_nonneg n (left b))
        (energy_nonneg n (right b)) (grown_nonneg n (left b)) (grown_nonneg n (right b)) he h
      obtain ⟨g₁, r1, s1⟩ := ih (left b) e₁ p1 q1
      obtain ⟨g₂, r2, s2⟩ := ih (right b) e₂ p2 q2
      have ht : Real.sqrt (e₀/5) ^ 2 = e₀/5 := Real.sq_sqrt (by positivity)
      have hP := Prior.join (b := b) (κ := Unit) (t := fun _ => Real.sqrt (e₀/5)) (Y := Real.exp (2*e₀/5)) (fun _ => ht)
        (fun _ => sq_le_sq.1 (by rw [ht]; linarith [big_le (b [])]))
        (by simp only [← sq, ht]; simp [mul_div_assoc]) r1 r2
      refine ⟨g₁ + g₂, ?_, ?_⟩
      · convert hP.mono (X' := Real.exp (2*e/5) * 2^(2 * count (n+1) b - 1)) ?_ using 1
        · rw [← hs]; ring
        · calc _ = Real.exp (2*e/5) * 2^(2 * count n (left b) - 1 + (2 * count n (right b) - 1)) := by
                rw [← hs, pow_add, show 2*(e₀+e₁+e₂)/5 = 2*e₀/5 + (2*e₁/5 + 2*e₂/5) by ring, Real.exp_add, Real.exp_add]
                ring
            _ ≤ _ := by gcongr; exacts [one_le_two, by omega]
      · rw [hW, grown]
        have : ((2 * count n (left b) - 1 : ℕ):ℝ) + (2 * count n (right b) - 1 : ℕ) + 1 ≤ (2 * count (n+1) b - 1 : ℕ) := by
          exact_mod_cast hj
        linarith
    · have hr : ¬ 1 ≤ b [] ^ 2 := fun hr => by rw [ite_eq_left hr] at hc; omega
      rw [ite_eq_right hr] at hc
      rw [big, ite_eq_right hr] at hW
      rcases Nat.eq_zero_or_pos (count n (right b)) with h2 | h2
      · have e2 := energy_eq_zero h2
        refine hides_step Prior.hide_left (ih (left b)) (by rw [hW, e2]; ring) (by omega) (by omega) ?_
        rw [grown, e2, min_eq_left (grown_nonneg _ _), add_zero]
      · have h1 : count n (left b) = 0 := by omega
        have e1 := energy_eq_zero h1
        refine hides_step Prior.hide_right (ih (right b)) (by rw [hW, e1]; ring) (by omega) (by omega) ?_
        rw [grown, e1, min_eq_left (grown_nonneg _ _), add_zero]

/-- A tree whose cost is that of the visible coefficients, plus all invisible ones. -/
lemma exists_tree (n : ℕ) (b : Coeff) : ∃ T, IsTree T ∧ T ⊆ words n ∧
    ∑ I ∈ words n, (if I ∈ T then 1 else b I ^ 2) ≤ min (energy n b) (grown n b) + ∑ I ∈ words n, small (b I) := by
  induction n generalizing b with
  | zero => exact ⟨∅, by simp [IsTree], by simp, by simp [words, energy, grown]⟩
  | succ n ih =>
    rcases le_total (energy (n+1) b) (grown (n+1) b) with h | h
    · refine ⟨∅, by simp [IsTree], by simp, ?_⟩
      rw [min_eq_left h, energy, ← Finset.sum_add_distrib]
      simp [big_add_small]
    · obtain ⟨T₁, a1, a2, a3⟩ := ih (left b)
      obtain ⟨T₂, b1, b2, b3⟩ := ih (right b)
      refine ⟨insert [] (T₁.image (false :: ·) ∪ T₂.image (true :: ·)), ?_, ?_, ?_⟩
      · intro I hI J hJ
        rcases J with _ | ⟨d, J⟩
        · simp
        obtain ⟨K, rfl⟩ := hJ
        cases d
        · simp at hI ⊢; exact a1 _ hI _ (List.prefix_append _ _)
        · simp at hI ⊢; exact b1 _ hI _ (List.prefix_append _ _)
      · rw [words]; gcongr
      · rw [min_eq_right h, sum_words, sum_words, grown]
        have : 0 ≤ small (b []) := by unfold small; split_ifs <;> positivity
        simp only [left, right] at a3 b3 ⊢
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, List.cons.injEq, reduceCtorEq, true_and,
          false_and, exists_eq_right, and_false, exists_false, or_false, false_or, ite_true, Bool.false_eq_true,
          Bool.true_eq_false]
        linarith

end SampleTree
