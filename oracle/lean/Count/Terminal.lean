module

public import Count.FixedSample
public import Count.Moments

/-! At the last level the expected number of observations is at most two.
Its fourth moment therefore admits a uniform bound. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

theorem fixed_sample_terminal :
    ∃ M : ℝ, ∀ n : ℕ, 0 < n → ∀ a b : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      (n:ℝ)*b ≤ 2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧
      Integrable (fun x => K x ^ 4) (iidLaw linearLaw n) ∧
      (∫ x, K x ^ 4 ∂iidLaw linearLaw n) ≤ M ∧
      ∀ x, (countIn (Ioc a (a+b)) (sampleTimes n x):ℝ) ≤ K x := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨C * 94, ?_⟩
  intro n hn a b ha hb hab hhalf hnb
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  let P := poissonSample uniformTime (n:ℝ≥0)
  let r := (n:ℝ≥0) * (uniformTime A).toNNReal
  have hr : (r:ℝ) ≤ 2 := by
    unfold r A
    rw [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal,
      uniformTime, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hab), Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hb.le]
    exact hnb
  let K := fun w => (countIn A w:ℝ)
  have hk : Measurable (countIn A) := measurable_countIn hA
  have hK : Measurable K := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hk
  have hlaw : P.map (countIn A) = poissonMeasure r := countIn_law uniformTime n hA
  have hm : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)^4) (P.map (countIn A)) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hi : Integrable (fun w => K w ^ 4) P := by
    apply (integrable_map_measure hm hk.aemeasurable).mp
    rw [hlaw]
    exact (poisson_four r).1
  have h4 : (∫ w, K w ^ 4 ∂P) ≤ 94 := by
    unfold K
    rw [← integral_map hk.aemeasurable hm, hlaw, (poisson_four r).2]
    calc
      _ ≤ (2:ℝ)^4 + 6*2^3 + 7*2^2 + 2 := by gcongr
      _ = 94 := by norm_num
  have hind : IndepFun (fun w => (K w ^ 4, countIn A w)) (countIn Aᶜ) P := by
    exact (windowRecord_indep n a hb).comp
      (φ := fun z => ((z none:ℝ)^4, z none)) (ψ := id)
      ((measurable_of_countable (fun k : ℕ => ((k:ℝ)^4, k))).comp
        (measurable_pi_apply none)) measurable_id
  obtain ⟨hi',h4'⟩ := (h n hn).2 (fun w => K w ^ 4) (countIn A) (countIn Aᶜ) _
    (hK.pow_const 4) hi (by intro w; positivity) hk
    (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hind
  refine ⟨fun x => K (sampleTimes n x), hK.comp (measurable_sampleTimes _),
    fun _ => Nat.cast_nonneg _, ?_, ?_, fun _ => le_rfl⟩
  · have hi'' : Integrable (fun w => K w ^ 4) ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure (hK.pow_const 4).aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (measurable_sampleTimes n).aemeasurable (hK.pow_const 4).aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable (hK.pow_const 4).aestronglyMeasurable]
    exact h4'.trans (mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hC))

/-- One local bound valid at any depth, with additional control of the
entire cell count at the last depth. The fourth moment is uniform. -/
theorem fixed_sample_potential :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      Integrable (fun x => K x ^ 4) (iidLaw linearLaw n) ∧
      (∫ x, K x ^ 4 ∂iidLaw linearLaw n) ≤ M ∧
      ((n:ℝ)*b ≤ 2 → ∀ x, (countIn (Ioc a (a+b)) (sampleTimes n x):ℝ) ≤ K x) ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc ε 1,
        tubeMass ε (windowJumps a b (sampleTimes n x)) u d + 2*d ≤ K x * d := by
  obtain ⟨M,hM⟩ := fixed_sample_envelope
  obtain ⟨N,hN⟩ := fixed_sample_terminal
  refine ⟨3^4 * |M| + |N|, by positivity, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  let P := iidLaw linearLaw n
  obtain ⟨Q,hQ,hQ1,hi,h4,hall⟩ := hM n hn a b ε ha hb hab hhalf he he' hr
  have hL : ∃ L : (Fin n → ℝ) → ℝ, Measurable L ∧ (∀ x, 0 ≤ L x) ∧
      Integrable (fun x => L x ^ 4) P ∧ (∫ x, L x ^ 4 ∂P) ≤ |N| ∧
      ((n:ℝ)*b ≤ 2 → ∀ x, (countIn (Ioc a (a+b)) (sampleTimes n x):ℝ) ≤ L x) := by
    by_cases hnb : (n:ℝ)*b ≤ 2
    · obtain ⟨L,hl,h0,hi',h4',hc⟩ := hN n hn a b ha hb hab hhalf hnb
      exact ⟨L,hl,h0,hi',h4'.trans (le_abs_self _),fun _ => hc⟩
    · exact ⟨fun _ => 0, measurable_const, fun _ => le_rfl, integrable_const _,
        by simp, fun h => (hnb h).elim⟩
  obtain ⟨L,hl,_,hi',h4',hc⟩ := hL
  let K := fun x => max (3 * Q x) (L x)
  have hk : Measurable K := (measurable_const.mul hQ).max hl
  have hkq (x) : 3 * Q x ≤ K x := le_max_left _ _
  have hk1 (x) : 1 ≤ K x := by linarith [hQ1 x, hkq x]
  have hiB : Integrable (fun x => 3^4 * Q x ^ 4 + L x ^ 4) P := (hi.const_mul _).add hi'
  have hbnd (x) : K x ^ 4 ≤ 3^4 * Q x ^ 4 + L x ^ 4 := by
    unfold K
    rcases le_total (3 * Q x) (L x) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h, mul_pow]
      exact le_add_of_nonneg_right (by positivity)
  have hiK : Integrable (fun x => K x ^ 4) P := hiB.mono' (hk.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hbnd x)
  refine ⟨K,hk,hk1,hiK,?_,fun h x => (hc h x).trans (le_max_right _ _),?_⟩
  · refine (integral_mono hiK hiB hbnd).trans ?_
    rw [integral_add (hi.const_mul _) hi', integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h4.trans (le_abs_self _)) (by positivity)) h4'
  · filter_upwards [hall] with x hx
    intro u hu d hd
    have h : Q x + 2 ≤ K x := by linarith [hQ1 x, hkq x]
    linarith [hx u hu d hd, mul_le_mul_of_nonneg_right h (he.le.trans hd.1)]

end OracleCount
