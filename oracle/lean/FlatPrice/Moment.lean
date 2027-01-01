import PrunedTree.Tail

/-! # The joint exponential moment of the counts of disjoint sets

`multi`: for disjoint sets A_q and |u_q| ≤ 1 the mean of exp Σ u_q (N_q - m_q) is at most exp Σ u_q² m_q, where N_q is the
number of observations in A_q and m_q its mean. The sets need not cover the line.

`joint_square`: let σ_q ≥ 1 and m_q ≤ σ_q². On an event where |N_q - m_q| ≤ 2 σ_q² for all q, the mean of
exp Σ ((N_q - m_q)/σ_q)²/16 is at most 2 to the number of sets. Each square is written as a mixture of exponentials
(`mixture`), and the mixture is cut off at |a| ≤ σ_q before the mean is taken. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace OracleCount.PrunedTree.Flat
variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {ι : Type*} {s : Finset ι} {A : ι → Set ℝ}

/-- At most one of the disjoint sets contains x. -/
theorem exp_indicators (hd : (s : Set ι).PairwiseDisjoint A) (u : ι → ℝ) (x : ℝ) :
    Real.exp (∑ q ∈ s, u q * (A q).indicator (fun _ => (1:ℝ)) x) =
      1 + ∑ q ∈ s, (Real.exp (u q) - 1) * (A q).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : ∃ q ∈ s, x ∈ A q
  · obtain ⟨q, hq, hx⟩ := h
    have h0 : ∀ r ∈ s, r ≠ q → x ∉ A r := fun r hr hne hxr => disjoint_left.mp (hd hr hq hne) hxr hx
    rw [Finset.sum_eq_single_of_mem q hq fun r hr hne => by rw [indicator_of_notMem (h0 r hr hne), mul_zero],
      Finset.sum_eq_single_of_mem q hq fun r hr hne => by rw [indicator_of_notMem (h0 r hr hne), mul_zero],
      indicator_of_mem hx]
    simp
  · push Not at h
    rw [Finset.sum_eq_zero fun r hr => by rw [indicator_of_notMem (h r hr), mul_zero],
      Finset.sum_eq_zero fun r hr => by rw [indicator_of_notMem (h r hr), mul_zero]]
    simp

/-- **The joint exponential moment of counts.** -/
theorem multi (hA : ∀ q ∈ s, MeasurableSet (A q)) (hd : (s : Set ι).PairwiseDisjoint A) {u : ι → ℝ}
    (hu : ∀ q ∈ s, |u q| ≤ 1) :
    Integrable (fun X : Fin n → ℝ => Real.exp (∑ q ∈ s, u q * (TailCounts.hits X (A q) - n * ν.real (A q)))) (sampleLaw n ν) ∧
    ∫ X : Fin n → ℝ, Real.exp (∑ q ∈ s, u q * (TailCounts.hits X (A q) - n * ν.real (A q))) ∂sampleLaw n ν ≤
      Real.exp (∑ q ∈ s, u q ^ 2 * (n * ν.real (A q))) := by
  let g : ℝ → ℝ := fun x => 1 + ∑ q ∈ s, (Real.exp (u q) - 1) * (A q).indicator (fun _ => (1:ℝ)) x
  set c := ∑ q ∈ s, u q * (n * ν.real (A q)) with hc
  have e : (fun X : Fin n → ℝ => Real.exp (∑ q ∈ s, u q * (TailCounts.hits X (A q) - n * ν.real (A q)))) =
      fun X => Real.exp (-c) * ∏ k, g (X k) := by
    funext X
    have h1 : ∑ q ∈ s, u q * (TailCounts.hits X (A q) - n * ν.real (A q)) =
        -c + ∑ k, ∑ q ∈ s, u q * (A q).indicator (fun _ => (1:ℝ)) (X k) := by
      rw [Finset.sum_comm, hc, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [TailCounts.hits, mul_sub, Finset.mul_sum]
    rw [h1, Real.exp_add, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun k _ => exp_indicators hd u _
  have iI (q) (hq : q ∈ s) : Integrable ((A q).indicator fun _ => (1:ℝ)) ν := (integrable_const 1).indicator (hA q hq)
  have i2 : Integrable (fun x => ∑ q ∈ s, (Real.exp (u q) - 1) * (A q).indicator (fun _ => (1:ℝ)) x) ν :=
    integrable_finsetSum _ fun q hq => (iI q hq).const_mul _
  have gi : Integrable g ν := (integrable_const 1).add i2
  have gm : ∫ x, g x ∂ν = 1 + ∑ q ∈ s, (Real.exp (u q) - 1) * ν.real (A q) := by
    rw [integral_add (integrable_const 1) i2, integral_finsetSum _ fun q hq => (iI q hq).const_mul _]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [integral_const_mul, integral_indicator (hA q hq)]; simp
  rw [e]
  refine ⟨(Integrable.fintype_prod fun _ => gi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_fintype_prod_eq_pow g, gm, Fintype.card_fin]
  have h0 : 0 ≤ 1 + ∑ q ∈ s, (Real.exp (u q) - 1) * ν.real (A q) := by
    rw [← gm]; exact integral_nonneg fun x => by simp only [g]; rw [← exp_indicators hd]; exact (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (∑ q ∈ s, (Real.exp (u q) - 1) * ν.real (A q))
  rw [add_comm] at h1
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp, hc, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hu q hq))
  have h3 : 0 ≤ n * ν.real (A q) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  linarith

/-- A square as a mixture of exponentials, cut off at |a| ≤ σ. -/
theorem mixture {x σ : ℝ} (hσ : 1 ≤ σ) (hx : |x| ≤ 2 * σ) :
    Real.exp (x^2/16) ≤ 3/2 * ∫ a in Icc (-σ) σ, Real.exp (a * x - 4 * a^2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hc : Continuous fun a : ℝ => Real.exp (a * x - 4 * a^2) := by fun_prop
  have h3 : ∫ a in Icc (x/8 - 1/2) (x/8 + 1/2), Real.exp (a * x - 4 * a^2) ≤
      ∫ a in Icc (-σ) σ, Real.exp (a * x - 4 * a^2) :=
    setIntegral_mono_set hc.continuousOn.integrableOn_Icc (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (ae_of_all _ fun _ h => Icc_subset_Icc (by linarith) (by linarith) h)
  have h4 : ∫ a in (x/8 - 1/2)..(x/8 + 1/2), Real.exp (x^2/16) * (1 - 4 * (a - x/8)^2) ≤
      ∫ a in (x/8 - 1/2)..(x/8 + 1/2), Real.exp (a * x - 4 * a^2) := by
    refine intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hc.intervalIntegrable _ _) fun a _ => ?_
    have e : a * x - 4 * a^2 = x^2/16 + -(4 * (a - x/8)^2) := by ring
    rw [e, Real.exp_add]
    have := Real.add_one_le_exp (-(4 * (a - x/8)^2))
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h5 : ∫ a in (x/8 - 1/2)..(x/8 + 1/2), Real.exp (x^2/16) * (1 - 4 * (a - x/8)^2) = 2/3 * Real.exp (x^2/16) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun a => 1 - 4 * a^2) (x/8)]
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)] at h4
  rw [intervalIntegral.integral_of_le (by linarith)] at h5
  rw [h5, ← integral_Icc_eq_integral_Ioc] at h4
  linarith

theorem gauss_le : 3/2 * ∫ a : ℝ, Real.exp (-3 * a^2) ≤ 2 := by
  rw [integral_gaussian]
  have : √(Real.pi/3) ≤ 4/3 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
  linarith

theorem gauss_part (σ : ℝ) : ENNReal.ofReal (3/2) * ∫⁻ a in Icc (-σ) σ, ENNReal.ofReal (Real.exp (-3 * a^2)) ≤ 2 := by
  have hi : Integrable fun a : ℝ => Real.exp (-3 * a^2) := integrable_exp_neg_mul_sq (by norm_num)
  calc _ ≤ ENNReal.ofReal (3/2) * ∫⁻ a, ENNReal.ofReal (Real.exp (-3 * a^2)) := by
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = ENNReal.ofReal (3/2 * ∫ a : ℝ, Real.exp (-3 * a^2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
          ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal gauss_le
    _ = 2 := by simp

/-- The deviation of a count, in units of σ. -/
def dev (ν : Measure ℝ) (A : ι → Set ℝ) (σ : ι → ℝ) (X : Fin n → ℝ) (q : ι) : ℝ :=
  (TailCounts.hits X (A q) - n * ν.real (A q)) / σ q

open Classical in
/-- The sets of t have their squares, the sets with b ≠ 0 are done. -/
theorem joint_step (hA : ∀ q, MeasurableSet (A q)) (hd : (s : Set ι).PairwiseDisjoint A) {σ : ι → ℝ}
    (hσ : ∀ q ∈ s, 1 ≤ σ q) (hm : ∀ q ∈ s, n * ν.real (A q) ≤ σ q ^ 2) {G : Set (Fin n → ℝ)} (hG : MeasurableSet G)
    (hX : ∀ X ∈ G, ∀ q ∈ s, |dev ν A σ X q| ≤ 2 * σ q) (t : Finset ι) (ht : t ⊆ s) :
    ∀ b : ι → ℝ, (∀ q ∈ s, |b q| ≤ σ q) → (∀ q ∈ t, b q = 0) →
    ∫⁻ X in G, ENNReal.ofReal (Real.exp (∑ q ∈ s, b q * dev ν A σ X q + ∑ q ∈ t, dev ν A σ X q^2/16)) ∂sampleLaw n ν ≤
      2^t.card * ENNReal.ofReal (Real.exp (∑ q ∈ s, b q^2)) := by
  have hmd (q) : Measurable fun X : Fin n → ℝ => dev ν A σ X q :=
    ((measurable_hits (hA q)).sub_const _).div_const _
  induction t using Finset.induction_on with
  | empty =>
    intro b hb _
    have hp (q) (hq : q ∈ s) : 0 < σ q := zero_lt_one.trans_le (hσ q hq)
    obtain ⟨h1, h2⟩ := multi (n := n) (ν := ν) (fun q _ => hA q) hd (u := fun q => b q / σ q) fun q hq => by
      rw [abs_div, abs_of_pos (hp q hq)]; exact (div_le_one (hp q hq)).mpr (hb q hq)
    have e : (fun X : Fin n → ℝ => Real.exp (∑ q ∈ s, b q * dev ν A σ X q)) =
        fun X => Real.exp (∑ q ∈ s, b q / σ q * (TailCounts.hits X (A q) - n * ν.real (A q))) := by
      funext X; congr 1; exact Finset.sum_congr rfl fun q _ => by rw [dev]; ring
    simp only [Finset.sum_empty, add_zero, Finset.card_empty, pow_zero, one_mul]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← e] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [e]
    refine h2.trans (Real.exp_le_exp.mpr (Finset.sum_le_sum fun q hq => ?_))
    have := hp q hq
    calc (b q / σ q)^2 * (n * ν.real (A q)) ≤ (b q / σ q)^2 * σ q^2 := by gcongr; exact hm q hq
      _ = _ := by field_simp
  | insert r t hr ih =>
    intro b hb h0
    have hrs : r ∈ s := ht (Finset.mem_insert_self r t)
    have b0 : b r = 0 := h0 r (Finset.mem_insert_self r t)
    set c : ℝ → ι → ℝ := fun a => Function.update b r a with hcd
    have hsum (g : ι → ℝ → ℝ) (hg : g r 0 = 0) (a : ℝ) : ∑ q ∈ s, g q (c a q) = ∑ q ∈ s, g q (b q) + g r a := by
      rw [← Finset.add_sum_erase s _ hrs, ← Finset.add_sum_erase s (fun q => g q (b q)) hrs, b0, hg, zero_add,
        add_comm]
      simp only [hcd, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    have pw : ∀ X ∈ G, ENNReal.ofReal (Real.exp (∑ q ∈ s, b q * dev ν A σ X q + ∑ q ∈ insert r t, dev ν A σ X q^2/16)) ≤
        ENNReal.ofReal (3/2) * ∫⁻ a in Icc (-σ r) (σ r), ENNReal.ofReal (Real.exp (-4 * a^2)) *
          ENNReal.ofReal (Real.exp (∑ q ∈ s, c a q * dev ν A σ X q + ∑ q ∈ t, dev ν A σ X q^2/16)) := by
      intro X hXG
      have hc : Continuous fun a : ℝ => Real.exp (a * dev ν A σ X r - 4 * a^2) := by fun_prop
      have h1 := mixture (hσ r hrs) (hX X hXG r hrs)
      set w := ∑ q ∈ s, b q * dev ν A σ X q + ∑ q ∈ t, dev ν A σ X q^2/16 with hw
      have e1 : ∑ q ∈ s, b q * dev ν A σ X q + ∑ q ∈ insert r t, dev ν A σ X q^2/16 = dev ν A σ X r^2/16 + w := by
        rw [Finset.sum_insert hr, hw]; ring
      have e2 (a : ℝ) : ENNReal.ofReal (Real.exp (-4 * a^2)) *
          ENNReal.ofReal (Real.exp (∑ q ∈ s, c a q * dev ν A σ X q + ∑ q ∈ t, dev ν A σ X q^2/16)) =
          ENNReal.ofReal (Real.exp (a * dev ν A σ X r - 4 * a^2)) * ENNReal.ofReal (Real.exp w) := by
        rw [hsum (fun q z => z * dev ν A σ X q) (zero_mul _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, hw]
        congr 2; ring
      simp only [e2]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, e1, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _), ← ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc
          (ae_of_all _ fun _ => (Real.exp_pos _).le), ← ENNReal.ofReal_mul (p := 3/2) (by norm_num)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _
    have hmeas : Measurable (Function.uncurry fun (X : Fin n → ℝ) (a : ℝ) => ENNReal.ofReal (Real.exp (-4 * a^2)) *
          ENNReal.ofReal (Real.exp (∑ q ∈ s, c a q * dev ν A σ X q + ∑ q ∈ t, dev ν A σ X q^2/16))) := by
      have hc (q) : Measurable fun a => c a q := by
        by_cases h : q = r
        · subst h; simpa [hcd] using measurable_id'
        · simp [hcd, Function.update_of_ne h]
      refine ((Real.measurable_exp.comp ((measurable_snd.pow_const 2).const_mul _)).ennreal_ofReal).mul
        (Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun q _ => ?_).add
          (Finset.measurable_fun_sum _ fun q _ => ?_))).ennreal_ofReal
      · exact ((hc q).comp measurable_snd).mul ((hmd q).comp measurable_fst)
      · exact (((hmd q).comp measurable_fst).pow_const 2).div_const _
    refine (setLIntegral_mono' hG pw).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas.aemeasurable]
    have h3 : ∀ a ∈ Icc (-σ r) (σ r), ∫⁻ X in G, ENNReal.ofReal (Real.exp (-4 * a^2)) *
          ENNReal.ofReal (Real.exp (∑ q ∈ s, c a q * dev ν A σ X q + ∑ q ∈ t, dev ν A σ X q^2/16)) ∂sampleLaw n ν ≤
        ENNReal.ofReal (Real.exp (-3 * a^2)) * (2^t.card * ENNReal.ofReal (Real.exp (∑ q ∈ s, b q^2))) := by
      intro a ha
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h4 := ih ((Finset.subset_insert r t).trans ht) (c a) (fun q hq => ?_) fun q hq => ?_
      · refine (mul_le_mul_right h4 _).trans_eq ?_
        rw [hsum (fun _ z => z^2) (by norm_num), add_comm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          mul_left_comm (2^t.card), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3; ring
      · by_cases h : q = r
        · subst h; simpa [hcd] using abs_le.mpr ha
        · simpa [hcd, Function.update_of_ne h] using hb q hq
      · rw [hcd]; simp only
        rw [Function.update_of_ne (by rintro rfl; exact hr hq)]; exact h0 q (Finset.mem_insert_of_mem hq)
    refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Icc h3) _).trans ?_
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), ← mul_assoc,
      Finset.card_insert_of_notMem hr, pow_succ', mul_assoc 2]
    exact mul_le_mul_left (gauss_part _) _

/-- **The joint moment of the squares.** -/
theorem joint_square (hA : ∀ q, MeasurableSet (A q)) (hd : (s : Set ι).PairwiseDisjoint A) {σ : ι → ℝ}
    (hσ : ∀ q ∈ s, 1 ≤ σ q) (hm : ∀ q ∈ s, n * ν.real (A q) ≤ σ q ^ 2) {G : Set (Fin n → ℝ)} (hG : MeasurableSet G)
    (hX : ∀ X ∈ G, ∀ q ∈ s, |dev ν A σ X q| ≤ 2 * σ q) :
    ∫⁻ X in G, ENNReal.ofReal (Real.exp (∑ q ∈ s, dev ν A σ X q^2/16)) ∂sampleLaw n ν ≤ 2^s.card := by
  have h := joint_step hA hd hσ hm hG hX s subset_rfl (fun _ => 0) (fun q hq => by
    rw [abs_zero]; exact zero_le_one.trans (hσ q hq)) fun _ _ => rfl
  simpa using h

end OracleCount.PrunedTree.Flat
