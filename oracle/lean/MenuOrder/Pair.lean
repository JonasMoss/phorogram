import MenuOrder.Tame

/-! # Two points in two small sets, and many points in a third one

For independent points: the probability that one point lies in E₁, another one in E₂, and at least t
points lie in D. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder

variable {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ] {n : ℕ}

theorem exp_ind_le {D : Set Θ} (hD : MeasurableSet D) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∫ y, Real.exp (s * D.indicator (fun _ => (1:ℝ)) y) ∂ρ ≤ Real.exp (ρ.real D * (s + s^2)) := by
  have e2 : ∀ y, Real.exp (s * D.indicator (fun _ => (1:ℝ)) y) =
      1 + D.indicator (fun _ => Real.exp s - 1) y := fun y => by
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy, indicator_of_mem hy]; ring_nf
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
  simp only [e2]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hD),
    integral_indicator_const _ hD]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := s) (by rwa [abs_of_nonneg h0]))).2
  have h3 := mul_le_mul_of_nonneg_left (show Real.exp s - 1 ≤ s + s^2 by linarith)
    (measureReal_nonneg (μ := ρ) (s := D))
  have := Real.add_one_le_exp (ρ.real D * (s + s^2))
  linarith

theorem pair_prob (I₁ I₂ J : Finset (Fin n)) {E₁ E₂ D : Set Θ} (h₁ : MeasurableSet E₁)
    (h₂ : MeasurableSet E₂) (hD : MeasurableSet D) (hne : ∀ i ∈ I₁, i ∈ I₂ → Disjoint E₁ E₂)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (t : ℝ) :
    (Measure.pi fun _ : Fin n => ρ).real {Y | (∃ i ∈ I₁, Y i ∈ E₁) ∧ (∃ i ∈ I₂, Y i ∈ E₂) ∧
      t ≤ ∑ i ∈ J, D.indicator (fun _ => (1:ℝ)) (Y i)} ≤
    (I₁.card * ρ.real E₁) * (I₂.card * ρ.real E₂) *
      Real.exp (J.card * ρ.real D * (s + s^2) - s*(t-2)) := by
  let φ (a b c : Fin n) (y : Θ) : ℝ := if c = a then E₁.indicator (fun _ => (1:ℝ)) y else
    if c = b then E₂.indicator (fun _ => (1:ℝ)) y else
      if c ∈ J then Real.exp (s * D.indicator (fun _ => (1:ℝ)) y) else 1
  set P := Measure.pi fun _ : Fin n => ρ
  have m1 (E : Set Θ) (hE : MeasurableSet E) : Measurable (E.indicator fun _ => (1:ℝ)) :=
    measurable_const.indicator hE
  have ind0 (E : Set Θ) (y : Θ) : 0 ≤ E.indicator (fun _ => (1:ℝ)) y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have ind1 (E : Set Θ) (y : Θ) : E.indicator (fun _ => (1:ℝ)) y ≤ 1 :=
    indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) y
  have φ0 (a b c y) : 0 ≤ φ a b c y := by
    simp only [φ]; split_ifs
    exacts [ind0 _ _, ind0 _ _, (Real.exp_pos _).le, zero_le_one]
  have φm (a b c) : Measurable (φ a b c) := by
    simp only [φ]; split_ifs
    exacts [m1 _ h₁, m1 _ h₂, ((m1 _ hD).const_mul s).exp, measurable_const]
  have φ1 (a b c y) : φ a b c y ≤ Real.exp s := by
    have h3 := Real.one_le_exp h0
    simp only [φ]; split_ifs
    exacts [(ind1 _ _).trans h3, (ind1 _ _).trans h3,
      Real.exp_le_exp.2 (mul_le_of_le_one_right h0 (ind1 _ _)), h3]
  have pm (a b) : Measurable fun Y : Fin n → Θ => ∏ c, φ a b c (Y c) :=
    Finset.measurable_prod _ fun c _ => (φm a b c).comp (measurable_pi_apply c)
  have pi (a b) : Integrable (fun Y : Fin n → Θ => ∏ c, φ a b c (Y c)) P :=
    Integrable.of_bound (pm a b).aestronglyMeasurable (∏ _c : Fin n, Real.exp s) (ae_of_all _ fun Y => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun c _ => φ0 _ _ _ _)]
      exact Finset.prod_le_prod₀ (fun c _ => φ0 _ _ _ _) fun c _ => φ1 _ _ _ _)
  set e := Real.exp (ρ.real D * (s + s^2)) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by have := measureReal_nonneg (μ := ρ) (s := D); positivity)
  -- the mean of one product
  have key (a b : Fin n) (hab : a ≠ b) : ∫ Y, ∏ c, φ a b c (Y c) ∂P ≤ ρ.real E₁ * ρ.real E₂ * e^J.card := by
    rw [integral_fintype_prod_eq_prod]
    calc ∏ c, ∫ y, φ a b c y ∂ρ ≤ ∏ c, ((if c = a then ρ.real E₁ else 1) *
          (if c = b then ρ.real E₂ else 1) * (if c ∈ J then e else 1)) := by
          refine Finset.prod_le_prod₀ (fun c _ => integral_nonneg fun y => φ0 _ _ _ _) fun c _ => ?_
          have q1 := measureReal_nonneg (μ := ρ) (s := E₁)
          have q2 := measureReal_nonneg (μ := ρ) (s := E₂)
          have q3 : (1:ℝ) ≤ if c ∈ J then e else 1 := by split_ifs; exacts [he1, le_rfl]
          by_cases ha : c = a
          · have : ∫ y, φ a b c y ∂ρ = ρ.real E₁ := by
              simp only [φ, ite_eq_left ha]
              rw [integral_indicator_const _ h₁, smul_eq_mul, mul_one]
            rw [this, ite_eq_left ha]
            rw [ite_eq_right (fun h => hab (ha.symm.trans h)), mul_one]
            exact le_mul_of_one_le_right q1 q3
          by_cases hb : c = b
          · have : ∫ y, φ a b c y ∂ρ = ρ.real E₂ := by
              simp only [φ, ite_eq_right ha, ite_eq_left hb]
              rw [integral_indicator_const _ h₂, smul_eq_mul, mul_one]
            rw [this, ite_eq_right ha, ite_eq_left hb, one_mul]
            exact le_mul_of_one_le_right q2 q3
          · rw [ite_eq_right ha, ite_eq_right hb, one_mul, one_mul]
            simp only [φ, ite_eq_right ha, ite_eq_right hb]
            split_ifs
            · exact exp_ind_le hD h0 h1
            · simp
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ a,
            Finset.prod_ite_eq' Finset.univ b, Finset.prod_ite_mem, Finset.univ_inter,
            Finset.prod_const]
          simp
  -- one sample in the event
  have low {Y : Fin n → Θ} {a b : Fin n} (hab : a ≠ b) (ha : Y a ∈ E₁) (hb : Y b ∈ E₂)
      (ht : t ≤ ∑ i ∈ J, D.indicator (fun _ => (1:ℝ)) (Y i)) :
      Real.exp (s*(t-2)) ≤ ∏ c, φ a b c (Y c) := by
    have h3 := Real.one_le_exp h0
    have h4 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 (c : Fin n) : (if c ∈ J then Real.exp (s * D.indicator (fun _ => (1:ℝ)) (Y c)) else 1) ≤
        Real.exp s := by
      split_ifs
      exacts [Real.exp_le_exp.2 (mul_le_of_le_one_right h0 (ind1 _ _)), h3]
    have h6 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (s*(t-2)) ≤ Real.exp (-s) * Real.exp (-s) *
          Real.exp (s * ∑ i ∈ J, D.indicator (fun _ => (1:ℝ)) (Y i)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left ht h0
          linarith
      _ = ∏ c, ((if c = a then Real.exp (-s) else 1) * (if c = b then Real.exp (-s) else 1) *
          (if c ∈ J then Real.exp (s * D.indicator (fun _ => (1:ℝ)) (Y c)) else 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ a,
            Finset.prod_ite_eq' Finset.univ b, Finset.prod_ite_mem, Finset.univ_inter,
            Finset.mul_sum, Real.exp_sum]
          simp
      _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun c _ => ?_) fun c _ => ?_
          · split_ifs <;> positivity
          · have h7 := mul_le_mul_of_nonneg_left (h5 c) (Real.exp_pos (-s)).le
            rw [h6] at h7
            by_cases ha' : c = a
            · rw [ite_eq_left ha', ite_eq_right (fun h => hab (ha'.symm.trans h)), mul_one]
              simp only [φ, ite_eq_left ha']
              rw [ha', indicator_of_mem ha, ← ha']; exact h7
            by_cases hb' : c = b
            · rw [ite_eq_right ha', ite_eq_left hb', one_mul]
              simp only [φ, ite_eq_right ha', ite_eq_left hb']
              rw [hb', indicator_of_mem hb, ← hb']; exact h7
            · simp only [φ, ite_eq_right ha', ite_eq_right hb', one_mul, le_refl]
  set S := (I₁ ×ˢ I₂).filter fun p => p.1 ≠ p.2 with hS
  set 𝒜 := {Y : Fin n → Θ | (∃ i ∈ I₁, Y i ∈ E₁) ∧ (∃ i ∈ I₂, Y i ∈ E₂) ∧
      t ≤ ∑ i ∈ J, D.indicator (fun _ => (1:ℝ)) (Y i)} with h𝒜
  have hm : MeasurableSet 𝒜 := by
    have a1 (I : Finset (Fin n)) {E : Set Θ} (hE : MeasurableSet E) :
        MeasurableSet {Y : Fin n → Θ | ∃ i ∈ I, Y i ∈ E} := by
      have : {Y : Fin n → Θ | ∃ i ∈ I, Y i ∈ E} = ⋃ i ∈ I, (fun Y => Y i) ⁻¹' E := by ext Y; simp
      rw [this]; exact Finset.measurableSet_biUnion _ fun i _ => measurable_pi_apply i hE
    exact (a1 I₁ h₁).inter ((a1 I₂ h₂).inter (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => (m1 _ hD).comp (measurable_pi_apply i))))
  let Φ (p : Fin n × Fin n) (Y : Fin n → Θ) : ℝ := ∏ c, φ p.1 p.2 c (Y c)
  have iΦ (p : Fin n × Fin n) : Integrable (Φ p) P := pi p.1 p.2
  have iS : Integrable (fun Y => ∑ p ∈ S, Φ p Y) P := integrable_finsetSum S fun p _ => iΦ p
  have h3 : ∫ Y, 𝒜.indicator (fun _ => (1:ℝ)) Y ∂P ≤
      ∫ Y, Real.exp (-(s*(t-2))) * ∑ p ∈ S, Φ p Y ∂P := by
    refine integral_mono ((integrable_const _).indicator hm) (iS.const_mul _) fun Y => ?_
    have h4 : 0 ≤ ∑ p ∈ S, Φ p Y :=
      Finset.sum_nonneg fun p _ => Finset.prod_nonneg fun c _ => φ0 _ _ _ _
    by_cases hY : Y ∈ 𝒜
    · obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ht⟩ := hY
      have hab : a ≠ b := by
        rintro rfl
        exact disjoint_left.1 (hne a ha hb) ha' hb'
      rw [indicator_of_mem (show Y ∈ 𝒜 from ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ht⟩)]
      have h5 := Finset.single_le_sum (f := fun p : Fin n × Fin n => Φ p Y)
        (fun p _ => Finset.prod_nonneg fun c _ => φ0 _ _ _ _)
        (show (a, b) ∈ S from Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩)
      have h6 := mul_le_mul_of_nonneg_left ((low hab ha' hb' ht).trans h5) (Real.exp_pos (-(s*(t-2)))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h6
      exact h6
    · rw [indicator_of_notMem hY]; positivity
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, integral_const_mul,
    integral_finsetSum S fun p _ => iΦ p] at h3
  refine h3.trans ?_
  have q1 := measureReal_nonneg (μ := ρ) (s := E₁)
  have q2 := measureReal_nonneg (μ := ρ) (s := E₂)
  have h4 : ∑ p ∈ S, ∫ Y, Φ p Y ∂P ≤
      (I₁.card * I₂.card : ℝ) * (ρ.real E₁ * ρ.real E₂ * e^J.card) := by
    refine (Finset.sum_le_sum fun p hp => key p.1 p.2 (Finset.mem_filter.1 hp).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_filter_le (I₁ ×ˢ I₂) fun p => p.1 ≠ p.2
    rw [Finset.card_product] at this
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [he, ← Real.exp_natCast_mul, show J.card * ρ.real D * (s + s^2) - s*(t-2) =
    -(s*(t-2)) + J.card * (ρ.real D * (s + s^2)) by ring, Real.exp_add]
  ring

end OracleCount.MenuOrder
