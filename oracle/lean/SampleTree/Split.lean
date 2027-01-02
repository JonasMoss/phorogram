import SampleTree.Words

/-! # The noise on all trees at once

The noise at the top and in the two halves is independent. So the mean of a sum over all trees can be bounded by
induction on the depth, without counting trees. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SampleTree

@[fun_prop] lemma measurable_left : Measurable left := by unfold left; fun_prop
@[fun_prop] lemma measurable_right : Measurable right := by unfold right; fun_prop

lemma measurable_node : Measurable fun p : ℝ × Coeff × Coeff => node p.1 p.2.1 p.2.2 := by
  refine Measurable.of_eval fun I => ?_
  rcases I with _ | ⟨_ | _, I⟩ <;> simp only [node] <;> fun_prop

/-- The top and the two halves of the noise are independent, and each half is again noise. -/
lemma map_node : ((gaussianReal 0 1).prod (noise.prod noise)).map (fun p => node p.1 p.2.1 p.2.2) = noise := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  let u : Node → Set ℝ := fun I => if I ∈ s then t I else Set.univ
  have hu : ∀ I, MeasurableSet (u I) := fun I => by
    simp only [u]; split_ifs with h; exacts [ht I h, .univ]
  let n := s.sup List.length
  have hs : s ⊆ words (n+1) := fun I hI => mem_words.2 (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hI))
  have e1 : Set.pi (s : Set Node) t = Set.pi (words (n+1) : Set Node) u := by
    ext z; simp only [Set.mem_pi, Finset.mem_coe, u]
    refine ⟨fun h I _ => ?_, fun h I hI => by simpa [hI] using h I (hs hI)⟩
    split_ifs with hI; exacts [h I hI, trivial]
  have e2 : ∏ I ∈ s, gaussianReal 0 1 (t I) = ∏ I ∈ words (n+1), gaussianReal 0 1 (u I) := by
    rw [← Finset.prod_subset hs fun I _ hI => by simp [u, hI]]
    exact Finset.prod_congr rfl fun I hI => by simp [u, hI]
  have e3 : (fun p : ℝ × Coeff × Coeff => node p.1 p.2.1 p.2.2) ⁻¹' Set.pi (words (n+1) : Set Node) u =
      u [] ×ˢ (Set.pi (words n : Set Node) (fun I => u (false :: I)) ×ˢ
        Set.pi (words n : Set Node) fun I => u (true :: I)) := by
    ext ⟨x, a, c⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, mem_words]
    refine ⟨fun h => ⟨h [] (by simp), fun I hI => h (false :: I) (by simpa using hI),
      fun I hI => h (true :: I) (by simpa using hI)⟩, fun ⟨h1, h2, h3⟩ I hI => ?_⟩
    rcases I with _ | ⟨_ | _, I⟩
    exacts [h1, h2 I (by simpa using hI), h3 I (by simpa using hI)]
  rw [e1, e2, Measure.map_apply measurable_node (.pi (words (n+1)).countable_toSet fun I _ => hu I), e3, prod_words,
    Measure.prod_prod, Measure.prod_prod, noise, Measure.infinitePi_pi _ fun I _ => hu _,
    Measure.infinitePi_pi _ fun I _ => hu _]

lemma lintegral_split {f : ℝ → ℝ≥0∞} {g h : Coeff → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ z, f (z []) * (g (left z) * h (right z)) ∂noise =
      (∫⁻ x, f x ∂gaussianReal 0 1) * ((∫⁻ z, g z ∂noise) * ∫⁻ z, h z ∂noise) := by
  conv_lhs => rw [← map_node]
  rw [lintegral_map (by fun_prop) measurable_node]
  simp only [show ∀ (x : ℝ) a c, left (node x a c) = a from fun _ _ _ => rfl,
    show ∀ (x : ℝ) a c, right (node x a c) = c from fun _ _ _ => rfl,
    show ∀ (x : ℝ) a c, node x a c [] = x from fun _ _ _ => rfl]
  rw [lintegral_prod_mul (f := f) (g := fun p : Coeff × Coeff => g p.1 * h p.2) (by fun_prop) (by fun_prop),
    lintegral_prod_mul (by fun_prop) (by fun_prop)]

lemma exp_square : ∫⁻ x, ENNReal.ofReal (Real.exp (x^2/4)) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (3/2) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
    (by fun_prop)]
  have e : ∀ x, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (x^2/4))) x =
      ENNReal.ofReal (Real.sqrt 2) * gaussianPDF 0 2 x := fun x => by
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 1
    have h : Real.sqrt (2 * Real.pi * (2 : NNReal)) = Real.sqrt (2 * Real.pi) * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity)]; simp
    have h2 : Real.sqrt 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt 2)⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ := by field_simp
    rw [h, NNReal.coe_one, mul_one, ← mul_assoc, h2]
    congr 2; rw [NNReal.coe_ofNat]; ring
  rw [lintegral_congr e, lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ two_ne_zero,
    mul_one]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 (by norm_num))

/-- At least the sum of 6^(-|T|) exp(∑_{I ∈ T} z_I² / 4) over all trees T of depth at most n. -/
def allTrees : ℕ → Coeff → ℝ
  | 0, _ => 1
  | n + 1, z => 1 + Real.exp (z [] ^ 2 / 4) / 6 * (allTrees n (left z) * allTrees n (right z))

lemma one_le_allTrees (n : ℕ) (z : Coeff) : 1 ≤ allTrees n z := by
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (left z); have := ih (right z)
    rw [allTrees, le_add_iff_nonneg_right]; positivity

@[fun_prop] lemma measurable_allTrees (n : ℕ) : Measurable (allTrees n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have : allTrees (n+1) = fun z => 1 + Real.exp (z [] ^ 2 / 4) / 6 * (allTrees n (left z) * allTrees n (right z)) := rfl
    rw [this]; fun_prop

lemma lintegral_allTrees (n : ℕ) : ∫⁻ z, ENNReal.ofReal (allTrees n z) ∂noise ≤ 2 := by
  induction n with
  | zero => simp [allTrees]
  | succ n ih =>
    have h0 := fun z => zero_le_one.trans (one_le_allTrees n z)
    have e : ∀ z, ENNReal.ofReal (allTrees (n+1) z) = 1 + ENNReal.ofReal (1/6) * (ENNReal.ofReal (Real.exp (z [] ^ 2 / 4)) *
        (ENNReal.ofReal (allTrees n (left z)) * ENNReal.ofReal (allTrees n (right z)))) := fun z => by
      rw [← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (h0 _) (h0 _)))), allTrees]
      congr 1; ring
    rw [lintegral_congr e, lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop),
      lintegral_split (f := fun x => ENNReal.ofReal (Real.exp (x^2/4))) (g := fun z => ENNReal.ofReal (allTrees n z))
        (h := fun z => ENNReal.ofReal (allTrees n z)) (by fun_prop) (by fun_prop) (by fun_prop)]
    calc _ ≤ 1 + ENNReal.ofReal (1/6) * (ENNReal.ofReal (3/2) * (2 * 2)) := by
          gcongr
          · simp
          · exact exp_square
      _ = ENNReal.ofReal (1 + 1/6 * (3/2 * (2 * 2))) := by
          rw [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_mul, ENNReal.ofReal_mul] <;> norm_num
      _ = 2 := by norm_num

lemma tree_le_allTrees {n : ℕ} {T : Finset Node} (hT : IsTree T) (h : T ⊆ words n) (z : Coeff) :
    Real.exp ((∑ I ∈ T, z I ^ 2) / 4) ≤ 6 ^ T.card * allTrees n z := by
  induction n generalizing T z with
  | zero => obtain rfl : T = ∅ := Finset.subset_empty.1 h; simp [allTrees]
  | succ n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨I, hI⟩
    · simpa using one_le_allTrees (n+1) z
    have h0 : [] ∈ T := hT I hI [] List.nil_prefix
    have sub : ∀ c : Bool, IsTree (T.preimage (c :: ·) (by simp)) ∧ T.preimage (c :: ·) (by simp) ⊆ words n := fun c => by
      refine ⟨fun I hI J hJ => ?_, fun I hI => ?_⟩
      · rw [Finset.mem_preimage] at hI ⊢
        exact hT _ hI _ (by simpa using hJ)
      · rw [Finset.mem_preimage] at hI
        simpa [mem_words] using h hI
    have hsum : ∀ {α : Type} [AddCommMonoid α] (f : Node → α), ∑ I ∈ T, f I = f [] +
        (∑ I ∈ T.preimage (false :: ·) (by simp), f (false :: I) + ∑ I ∈ T.preimage (true :: ·) (by simp), f (true :: I)) := by
      intro α _ f
      have a := sum_words n fun I => if I ∈ T then f I else 0
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h, ite_eq_left h0] at a
      rw [a, ← Finset.sum_filter, ← Finset.sum_filter]
      congr 2 <;> refine Finset.sum_congr ?_ fun _ _ => rfl
      · ext J; simp only [Finset.mem_filter, Finset.mem_preimage]
        exact ⟨fun h => h.2, fun hJ => ⟨(sub false).2 (Finset.mem_preimage.2 hJ), hJ⟩⟩
      · ext J; simp only [Finset.mem_filter, Finset.mem_preimage]
        exact ⟨fun h => h.2, fun hJ => ⟨(sub true).2 (Finset.mem_preimage.2 hJ), hJ⟩⟩
    have hc := hsum fun _ => 1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc
    have h1 := ih (sub false).1 (sub false).2 (left z)
    have h2 := ih (sub true).1 (sub true).2 (right z)
    rw [hsum fun I => z I ^ 2, hc, add_div, add_div, Real.exp_add, Real.exp_add, pow_add, pow_add, allTrees]
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h1)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (z [] ^ 2 / 4)).le
    refine h4.trans ?_
    have : (0:ℝ) ≤ 6 ^ 1 * (6 ^ (T.preimage (false :: ·) (by simp)).card * 6 ^ (T.preimage (true :: ·) (by simp)).card) := by
      positivity
    linarith

/-- The noise on a tree with at most k nodes. -/
lemma noise_le {n k : ℕ} {T : Finset Node} (hT : IsTree T) (h : T ⊆ words n) (hk : T.card ≤ k) (z : Coeff) :
    ∑ I ∈ T, z I ^ 2 ≤ 8.4 * k + 4 * allTrees n z := by
  have h1 := Real.log_le_log (Real.exp_pos _) (tree_le_allTrees hT h z)
  have h0 := zero_lt_one.trans_le (one_le_allTrees n z)
  rw [Real.log_exp, Real.log_mul (by positivity) h0.ne', Real.log_pow] at h1
  have h2 := Real.log_le_sub_one_of_pos h0
  have h3 : Real.log 6 ≤ 2.1 := by
    have : Real.log 6 ≤ Real.log (2^3) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; norm_num at this; linarith [Real.log_two_lt_d9]
  have h4 : (T.card : ℝ) * Real.log 6 ≤ k * 2.1 := by
    have : (T.card : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_le_mul this h3 (Real.log_nonneg (by norm_num)) (by positivity)
  linarith

end SampleTree
