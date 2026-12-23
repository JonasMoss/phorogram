module

public import PriceLimit.Walk
import Mathlib.Tactic

/-! # Deviations for one list of blocks, and the number of lists

`one_list` (B1): a functional X of the increments in a block and of the height at its start is
between 0 and B. The sum of X - μ over a fixed set of blocks is small, relative to the sum of the
conditional means μ. The proof takes the blocks one after the other. `lists_le` (B2) counts the
lists. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

theorem shft_measurable (n : ℕ) : Measurable (shft n) := by unfold shft; fun_prop

theorem shft_law (n : ℕ) : MeasurePreserving (shft n) gaussLaw gaussLaw :=
  ⟨shft_measurable n, gaussLaw_shift n⟩

theorem glue_lintegral (n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂gaussLaw = ∫⁻ g, ∫⁻ g', F (glue n (g, g')) ∂gaussLaw ∂gaussLaw := by
  rw [← (glue_law n).lintegral_comp hF]
  exact lintegral_prod _ (hF.comp (glue_measurable n)).aemeasurable

/-- Two sequences with the same first n b terms have the same blocks before n. -/
theorem shft_congr {b k n : ℕ} (h : k < n) {g g' : ℕ → ℝ} (hg : ∀ l < n*b, g l = g' l) :
    ∀ l ∈ Iio b, shft (k*b) g l = shft (k*b) g' l := fun l hl => by
  refine hg _ ?_
  have h1 : (k+1)*b ≤ n*b := Nat.mul_le_mul_right b h
  have h2 : l < b := hl
  rw [add_mul, one_mul] at h1
  omega

section
variable {b : ℕ} {B θ H : ℝ} {X : (ℕ → ℝ) → ℝ → ℝ} {z : ℕ → (ℕ → ℝ) → ℝ}

theorem mean_measurable (hX : Measurable (Function.uncurry X)) :
    Measurable fun y => ∫ g', X g' y ∂gaussLaw :=
  (hX.stronglyMeasurable.integral_prod_left' (μ := gaussLaw)).measurable

theorem term_measurable (hX : Measurable (Function.uncurry X)) (hz : ∀ k, Measurable (z k))
    (k : ℕ) : Measurable fun g => X (shft (k*b) g) (z k g) :=
  hX.comp ((shft_measurable _).prodMk (hz k))

/-- One block: the exponential moment. -/
theorem block_exp (hX : Measurable (Function.uncurry X))
    (h0 : ∀ g y, 0 ≤ X g y) (hB : ∀ g y, X g y ≤ B) (hθB : |θ| * B ≤ 1) (y : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (θ*(X g y - ∫ g', X g' y ∂gaussLaw) -
      θ^2*B*∫ g', X g' y ∂gaussLaw)) ∂gaussLaw ≤ 1 := by
  set μ := ∫ g', X g' y ∂gaussLaw
  have hXm : Measurable fun g => X g y := hX.comp (measurable_id.prodMk measurable_const)
  have hXi : Integrable (fun g => X g y) gaussLaw :=
    (integrable_const B).mono' hXm.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 g y)]; exact hB g y)
  -- the pointwise bound
  have h1 (g : ℕ → ℝ) : Real.exp (θ*(X g y - μ) - θ^2*B*μ) ≤
      Real.exp (-(θ*μ + θ^2*B*μ)) * (1 + (θ + θ^2*B)*X g y) := by
    rw [show θ*(X g y - μ) - θ^2*B*μ = -(θ*μ + θ^2*B*μ) + θ*X g y by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h2 : |θ*X g y| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (h0 g y)]
      exact (mul_le_mul_of_nonneg_left (hB g y) (abs_nonneg _)).trans hθB
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h2)).2
    have h4 : (θ*X g y)^2 ≤ θ^2*B*X g y := by
      have := mul_le_mul_of_nonneg_right (hB g y) (h0 g y)
      nlinarith [sq_nonneg θ, mul_le_mul_of_nonneg_left this (sq_nonneg θ)]
    linarith
  have hi : Integrable (fun g => Real.exp (-(θ*μ + θ^2*B*μ)) * (1 + (θ + θ^2*B)*X g y))
      gaussLaw := ((integrable_const _).add (hXi.const_mul _)).const_mul _
  refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (h1 g)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g =>
    (Real.exp_pos _).le.trans (h1 g)), integral_const_mul,
    integral_add (integrable_const _) (hXi.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  refine ENNReal.ofReal_le_one.2 ?_
  have h5 := Real.add_one_le_exp (θ*μ + θ^2*B*μ)
  calc _ ≤ Real.exp (-(θ*μ + θ^2*B*μ)) * Real.exp (θ*μ + θ^2*B*μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        change 1 + (θ + θ^2*B)*μ ≤ _
        linarith
    _ = 1 := by rw [← Real.exp_add]; simp

/-- All blocks: the exponential moment. -/
theorem list_exp (hX : Measurable (Function.uncurry X))
    (hdep : ∀ y, DependsOn (fun g => X g y) (Iio b))
    (h0 : ∀ g y, 0 ≤ X g y) (hB : ∀ g y, X g y ≤ B) (hz : ∀ k, Measurable (z k))
    (hzd : ∀ k, DependsOn (z k) (Iio (k*b))) (hθB : |θ| * B ≤ 1) (S : Finset ℕ) (n : ℕ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (∑ k ∈ S.filter (· < n),
      (θ*(X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw) -
        θ^2*B*∫ g', X g' (z k g) ∂gaussLaw))) ∂gaussLaw ≤ 1 := by
  have hμ := mean_measurable (X := X) hX
  set T : ℕ → (ℕ → ℝ) → ℝ := fun k g =>
    θ*(X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw) -
      θ^2*B*∫ g', X g' (z k g) ∂gaussLaw with hT
  have hTm (k : ℕ) : Measurable (T k) := by
    have h1 := term_measurable (b := b) hX hz k
    have h2 := hμ.comp (hz k)
    exact ((h1.sub h2).const_mul θ).sub (h2.const_mul _)
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n ∈ S
    · have hS : S.filter (· < n+1) = insert n (S.filter (· < n)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact .inr ⟨h1, h⟩
          · exact .inl h
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hn, Nat.lt_succ_self _⟩
          · exact ⟨h1, h2.trans (Nat.lt_succ_self _)⟩
      have hF : Measurable fun g => ENNReal.ofReal (Real.exp (∑ k ∈ S.filter (· < n+1), T k g)) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (Finset.measurable_fun_sum _ fun k _ => hTm k))
      rw [glue_lintegral (n*b) hF]
      refine le_trans (lintegral_mono fun g => ?_) ih
      -- the earlier blocks do not see g'
      have h1 (g' : ℕ → ℝ) : ∑ k ∈ S.filter (· < n+1), T k (glue (n*b) (g, g')) =
          (θ*(X g' (z n g) - ∫ g', X g' (z n g) ∂gaussLaw) -
            θ^2*B*∫ g', X g' (z n g) ∂gaussLaw) + ∑ k ∈ S.filter (· < n), T k g := by
        have e : ∀ l < n*b, glue (n*b) (g, g') l = g l := fun l hl => glue_left hl g g'
        rw [hS, Finset.sum_insert (by simp)]
        congr 1
        · simp only [hT]
          rw [shft_glue, hzd n fun l hl => e l hl]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := (Finset.mem_filter.1 hk).2
          simp only [hT]
          rw [hzd k fun l (hl : l < k*b) =>
            e l (hl.trans_le (Nat.mul_le_mul_right b hk'.le))]
          have := hdep (z k g) (shft_congr hk' e)
          simp only at this
          rw [this]
      simp only [h1, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_of_le_one_left zero_le (block_exp hX h0 hB hθB (z n g))
    · have hS : S.filter (· < n+1) = S.filter (· < n) := by
        ext k; simp only [Finset.mem_filter, and_congr_right_iff]
        intro hk
        have : k ≠ n := fun h => hn (h ▸ hk)
        omega
      rw [hS]; exact ih

/-- **B1: one list.** -/
theorem one_list (hX : Measurable (Function.uncurry X))
    (hdep : ∀ y, DependsOn (fun g => X g y) (Iio b))
    (h0 : ∀ g y, 0 ≤ X g y) (hB : ∀ g y, X g y ≤ B) (hz : ∀ k, Measurable (z k))
    (hzd : ∀ k, DependsOn (z k) (Iio (k*b))) (hθ : 0 < θ) (hθB : θ*B ≤ 1) (_hH : 0 < H)
    (S : Finset ℕ) :
    gaussLaw.real {g | θ*B*(∑ k ∈ S, ∫ g', X g' (z k g) ∂gaussLaw) + H/θ <
      |∑ k ∈ S, (X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw)|} ≤
        2*Real.exp (-H) := by
  have hμ := mean_measurable (X := X) hX
  obtain ⟨n, hn⟩ : ∃ n, S.filter (· < n) = S := by
    refine ⟨S.sup id + 1, Finset.filter_true_of_mem fun k hk => ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  -- one sign
  have side (t : ℝ) (ht : |t| = θ) : gaussLaw.real {g | H ≤ ∑ k ∈ S,
      (t*(X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw) -
        t^2*B*∫ g', X g' (z k g) ∂gaussLaw)} ≤ Real.exp (-H) := by
    have h1 := list_exp hX hdep h0 hB hz hzd (θ := t) (by rwa [ht]) S n
    rw [hn] at h1
    set F : (ℕ → ℝ) → ℝ := fun g => ∑ k ∈ S,
      (t*(X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw) -
        t^2*B*∫ g', X g' (z k g) ∂gaussLaw)
    have hF : Measurable F := Finset.measurable_fun_sum _ fun k _ => by
      have h1 := term_measurable (b := b) hX hz k
      have h2 := hμ.comp (hz k)
      exact ((h1.sub h2).const_mul t).sub (h2.const_mul _)
    have h2 := mul_meas_ge_le_lintegral (μ := gaussLaw)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hF)) (ENNReal.ofReal (Real.exp H))
    have h3 : gaussLaw {g | H ≤ F g} ≤ ENNReal.ofReal (Real.exp (-H)) := by
      have h4 : {g | H ≤ F g} ⊆ {g | ENNReal.ofReal (Real.exp H) ≤
          (ENNReal.ofReal ∘ Real.exp ∘ F) g} := fun g hg =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hg)
      have h5 := (mul_le_mul_right (measure_mono (μ := gaussLaw) h4)
        (ENNReal.ofReal (Real.exp H))).trans (h2.trans h1)
      rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      rwa [← one_div, ENNReal.le_div_iff_mul_le (.inl (by simp [Real.exp_pos]))
        (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h3
  refine (measureReal_mono fun g hg => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (side θ (abs_of_pos hθ)) (side (-θ) (by rw [abs_neg, abs_of_pos hθ]))).trans
      (two_mul _).ge))
  have hg' : θ*B*(∑ k ∈ S, ∫ g', X g' (z k g) ∂gaussLaw) + H/θ <
    |∑ k ∈ S, (X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw)| := hg
  have e (t : ℝ) : ∑ k ∈ S, (t*(X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw) -
      t^2*B*∫ g', X g' (z k g) ∂gaussLaw) =
      t*(∑ k ∈ S, (X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw)) -
        t^2*B*∑ k ∈ S, ∫ g', X g' (z k g) ∂gaussLaw := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  simp only [mem_union, mem_ofPred_eq, e]
  set D := ∑ k ∈ S, (X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw)
  set U := ∑ k ∈ S, ∫ g', X g' (z k g) ∂gaussLaw
  have h2 := mul_lt_mul_of_pos_left hg' hθ
  rw [mul_add, mul_div_cancel₀ _ hθ.ne'] at h2
  rcases abs_cases D with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h2
  · left; nlinarith
  · right; nlinarith

end

/-- **B2: the number of lists** with at most n of M intervals and K levels. -/
theorem lists_le (M n : ℕ) {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑ i ∈ Finset.range (n+1), (M.choose i : ℝ)*K^i ≤ (K/t)^n*Real.exp (M*t) := by
  have h1 : ∑ i ∈ Finset.range (n+1), (M.choose i : ℝ)*K^i ≤
      (K/t)^n * ∑ i ∈ Finset.range (n+1), (M.choose i : ℝ)*t^i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h2 : K^i ≤ K^n := pow_le_pow_right₀ hK hi'
    have h3 : t^n ≤ t^i := pow_le_pow_of_le_one ht.le ht1 hi'
    have h4 : K^i ≤ (K/t)^n*t^i := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hK0 : 0 ≤ K := by linarith
      gcongr
    calc _ ≤ (M.choose i : ℝ)*((K/t)^n*t^i) := by gcongr
      _ = _ := by ring
  have h2 : ∑ i ∈ Finset.range (n+1), (M.choose i : ℝ)*t^i ≤ (1+t)^M := by
    have h3 : (1+t)^M = ∑ i ∈ Finset.range (M+1), (M.choose i : ℝ)*t^i := by
      rw [add_comm, add_pow]
      exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
    rw [h3]
    rcases le_total n M with h | h
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) fun i _ _ => by positivity
    · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).ge
      rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp
  have h3 : (1+t)^M ≤ Real.exp (M*t) := by
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.add_one_le_exp t]
  have hK0 : 0 < K := by linarith
  exact h1.trans (by gcongr; exact h2.trans h3)

end OracleCount.PriceLimit
