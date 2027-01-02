import SampleTree.Energy

/-! # The lower bound for noise of size 1 -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace SampleTree

variable {Θ : Set Coeff} {b : Coeff} {n : ℕ} {E X : ℝ} {m : Coeff → Coeff}

lemma Prior.risk_le (h : Prior n b E X) (hΘ : Closed Θ) (hb : b ∈ Θ) (hX : 0 < X) (hm : Measurable m) :
    ENNReal.ofReal (E - 2 * Real.log X) ≤ ⨆ b ∈ Θ, risk 1 m b := by
  obtain ⟨ι, _, _, θ, h1, h2, h3, h4⟩ := h
  obtain ⟨i, hi⟩ := two_copies h2 h3 hX h4 hm
  refine (hi.trans ?_).trans (le_iSup₂_of_le (θ i) ((h1 i).mem hΘ hb) le_rfl)
  refine lintegral_mono fun z => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simpa using sum_le_tsum (f := fun I => ENNReal.ofReal ((m (fun J => θ i J + z J) I - θ i I)^2)) (words n)

/-- Random signs at all places at once. -/
lemma signs (n : ℕ) (b : Coeff) :
    Prior n b ((∑ I ∈ words n, min 1 (b I ^ 2)) / 8) (Real.exp ((∑ I ∈ words n, min 1 (b I ^ 2)) / 8 / 4)) := by
  induction n generalizing b with
  | zero => simpa [words] using Prior.zero 0 b
  | succ n ih =>
    have h0 : 0 ≤ min 1 (b [] ^ 2) := le_min zero_le_one (sq_nonneg _)
    have h1 := min_le_left 1 (b [] ^ 2)
    have h2 := min_le_right 1 (b [] ^ 2)
    set T := min 1 (b [] ^ 2) / 8 with hT
    have ht : Real.sqrt T ^ 2 = T := Real.sq_sqrt (by positivity)
    have hc : Real.cosh (2 * T) ≤ Real.exp (T / 4) := by
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
      nlinarith
    have := Prior.join (b := b) (κ := Bool) (t := fun k => if k then Real.sqrt T else -Real.sqrt T) (T := T)
      (Y := Real.exp (T/4)) (by simp [ht]) (fun k => sq_le_sq.1 (by cases k <;> simp [ht] <;> linarith))
      (by
        rw [Real.cosh_eq] at hc
        simp only [Fintype.sum_bool, Fintype.card_bool, ite_true, Bool.false_eq_true, ite_false, neg_mul, mul_neg, neg_neg,
          ← sq, ht]
        push_cast; linarith) (ih (left b)) (ih (right b))
    convert this using 1
    · rw [sum_words, hT]; simp only [left, right]; ring
    · rw [sum_words, ← Real.exp_add, ← Real.exp_add, hT]; congr 1; simp only [left, right]; ring

lemma min_one_eq (x : ℝ) : min 1 (x^2) = (if 1 ≤ x^2 then 1 else 0) + small x := by
  unfold small; split_ifs with h
  · simp [h]
  · simp [(not_le.1 h).le]

/-- What a bound r on the risk says about the coefficients up to depth n. -/
lemma finite_depth {r : ℝ} (hr : 0 ≤ r)
    (H : ∀ {E X}, 0 < X → Prior n b E X → ENNReal.ofReal (E - 2 * Real.log X) ≤ ENNReal.ofReal r) :
    (∑ I ∈ words n, min 1 (b I ^ 2) ≤ 16 * r) ∧
    ∃ T, IsTree T ∧ T ⊆ words n ∧ ∑ I ∈ words n, (if I ∈ T then 1 else b I ^ 2) ≤ 261 * r := by
  have H' : ∀ {E X}, 0 < X → Prior n b E X → E - 2 * Real.log X ≤ r := fun hX hP =>
    (ENNReal.ofReal_le_ofReal_iff hr).1 (H hX hP)
  have hV := H' (Real.exp_pos _) (signs n b)
  rw [Real.log_exp] at hV
  have hV' : ∑ I ∈ words n, min 1 (b I ^ 2) ≤ 16 * r := by linarith
  refine ⟨hV', ?_⟩
  obtain ⟨T, h1, h2, h3⟩ := exists_tree n b
  refine ⟨T, h1, h2, h3.trans ?_⟩
  obtain ⟨h, a1, a2⟩ := hides n b 0 le_rfl (energy_nonneg n b)
  have a3 := H' (by positivity) a1
  rw [mul_zero, zero_div, Real.exp_zero, one_mul, Real.log_pow] at a3
  have hs : ∑ I ∈ words n, min 1 (b I ^ 2) = count n b + ∑ I ∈ words n, small (b I) := by
    rw [count]; push_cast; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun I _ => min_one_eq _
  have hk : ((2 * count n b - 1 : ℕ) : ℝ) ≤ 2 * count n b := by exact_mod_cast Nat.sub_le _ _
  have hl := Real.log_two_lt_d9
  have hl' : ((2 * count n b - 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * count n b * 0.7 :=
    mul_le_mul hk (by linarith) (Real.log_nonneg one_le_two) (by positivity)
  have h0 : 0 ≤ ∑ I ∈ words n, small (b I) := Finset.sum_nonneg fun I _ => by
    unfold small; split_ifs <;> positivity
  rw [sub_zero] at a2
  linarith

/-- The cost of a tree, split at depth n. -/
lemma treeCost_le {T : Finset Node} (hT : IsTree T) (h : T ⊆ words n) :
    treeCost 1 b ≤ ENNReal.ofReal (∑ I ∈ words n, (if I ∈ T then 1 else b I ^ 2)) +
      ∑' I : {I // I ∉ words n}, ENNReal.ofReal (b I ^ 2) := by
  refine (iInf₂_le T hT).trans (le_of_eq ?_)
  have e0 : ∀ f : Node → ℝ≥0∞, ∑' I, f I = ∑ I ∈ words n, f I + ∑' I : {I // I ∉ words n}, f I := fun f => by
    rw [← Finset.tsum_subtype' (words n) f]
    exact (Summable.tsum_add_tsum_compl (s := (words n : Set Node)) CompleteLattice.summable
      CompleteLattice.summable).symm
  rw [e0, ENNReal.ofReal_sum_of_nonneg fun I _ => by
    split_ifs <;> positivity]
  have e1 : ∑' I : {I // I ∉ words n}, (if (I : Node) ∈ T then 0 else ENNReal.ofReal (b I ^ 2)) =
      ∑' I : {I // I ∉ words n}, ENNReal.ofReal (b I ^ 2) :=
    tsum_congr fun I => ite_eq_right fun hI => I.2 (h hI)
  have e2 : ∑ I ∈ words n, ENNReal.ofReal (if I ∈ T then 1 else b I ^ 2) =
      ∑ I ∈ words n, (if I ∈ T then 0 else ENNReal.ofReal (b I ^ 2)) + T.card := by
    have : (T.card : ℝ≥0∞) = ∑ I ∈ words n, if I ∈ T then 1 else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h]; simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
  rw [e1, e2]; simp; ring

/-- **The lower bound**, for noise of size 1. -/
theorem lower_one (hΘ : Closed Θ) (hb : b ∈ Θ) (hm : Measurable m) : treeCost 1 b ≤ 261 * ⨆ b ∈ Θ, risk 1 m b := by
  by_cases hR : ⨆ b ∈ Θ, risk 1 m b = ∞
  · simp [hR]
  lift ⨆ b ∈ Θ, risk 1 m b to NNReal using hR with r hr
  have H := fun n => finite_depth (n := n) (b := b) r.2 fun {E X} hX hP => by
    have := hP.risk_le hΘ hb hX hm
    rw [← hr] at this; simpa using this
  have hs : ∑' I, ENNReal.ofReal (min 1 (b I ^ 2)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 16 * r)) ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have : s ⊆ words (s.sup List.length + 1) := fun I hI => mem_words.2 (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hI))
    refine (Finset.sum_le_sum_of_subset this).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun I _ => le_min zero_le_one (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (H _).1
  have hs' : ∑' I, ENNReal.ofReal (b I ^ 2) ≠ ∞ := by
    have hf := ENNReal.finite_const_le_of_tsum_ne_top hs one_ne_zero
    have hle : ∀ I, ENNReal.ofReal (b I ^ 2) ≤ ENNReal.ofReal (min 1 (b I ^ 2)) +
        if I ∈ hf.toFinset then ENNReal.ofReal (b I ^ 2) else 0 := fun I => by
      split_ifs with h
      · exact le_add_self
      · rw [add_zero]
        have h' : ¬ 1 ≤ b I ^ 2 := fun h' => h (hf.mem_toFinset.2 (by simp only [Set.mem_ofPred_eq, min_eq_left h', ENNReal.ofReal_one, le_refl]))
        rw [min_eq_right (not_le.1 h').le]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [tsum_add]
    refine ENNReal.add_ne_top.2 ⟨hs, ?_⟩
    rw [tsum_eq_sum (s := hf.toFinset) fun I hI => ite_eq_right hI]
    exact ENNReal.sum_ne_top.2 fun I hI => by rw [ite_eq_left hI]; exact ENNReal.ofReal_ne_top
  have ht : Tendsto words atTop atTop := tendsto_atTop_finset_of_monotone
    (fun i j h I hI => mem_words.2 ((mem_words.1 hI).trans_le h)) fun I => ⟨I.length + 1, mem_words.2 (Nat.lt_succ_self _)⟩
  have h1 := ((ENNReal.tendsto_tsum_compl_atTop_zero hs').comp ht).const_add (261 * (r : ℝ≥0∞))
  rw [add_zero] at h1
  refine ge_of_tendsto' h1 fun n => ?_
  obtain ⟨T, a1, a2, a3⟩ := (H n).2
  refine (treeCost_le a1 a2).trans (add_le_add_left ((ENNReal.ofReal_le_ofReal a3).trans_eq ?_) _)
  rw [ENNReal.ofReal_mul (by norm_num)]; simp

end SampleTree
