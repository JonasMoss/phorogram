module
public import RegularSecond.AIC.LogCosts
public import Count.UniformTime

/-! # Existence of the likelihood winners, the negative share, and an example
See oracle/notes/regular-ranking.md section 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise OracleCount.RegularSecond.Upper
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c C F A : ℝ} {X : Fin n → ℝ}

/-- Classical AIC, or perfect correction with matching flag b. -/
def score (f : ℝ → ℝ) (r : Option Bool) : Contrast := fun {n} m X => @observed n f r 0 m X

theorem singles (hX : Function.Injective X) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℤ, count (1/m) 0 X j ≤ 1 := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin n, i ≠ j →
      bin (1/(m:ℝ)) 0 (X i) ≠ bin (1/(m:ℝ)) 0 (X j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ij : i = j
    · exact .of_forall fun _ h => (h ij).elim
    have d : 0 < |X i - X j| := abs_pos.mpr (sub_ne_zero.mpr (hX.ne ij))
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const d,
      eventually_gt_atTop 0] with m hm hm0 _ e
    have H : 0 < (1:ℝ)/m := by positivity
    have a := (bin_eq_iff H).mp e
    have b := (bin_eq_iff H).mp (rfl : bin (1/(m:ℝ)) 0 (X j) = _)
    have := a.1; have := a.2; have := b.1; have := b.2
    have : |X i - X j| < 1/m := by rw [abs_lt]; constructor <;> linarith
    linarith
  filter_upwards [h] with m h j
  refine card_le_one.mpr fun a ha b hb => ?_
  by_contra ne
  exact h a b ne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem train_single (hm : 0 < m) (hn : 0 < n) (hx : Inside X)
    (h : ∀ j : ℤ, count (1/m) 0 X j ≤ 1) : train false m X = log n - log m := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have one := normalized hm hn hx
  simp only [train,Bool.false_eq_true,ite_false,empirical]
  have e (j) (hj : j ∈ range m) : masses (data m X) j * log (m*masses (data m X) j) =
      masses (data m X) j * (log m - log n) := by
    simp only [masses,data,dite_eq_left (mem_range.mp hj)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h j) with z|z
    · rw [z]; simp
    · rw [z,Nat.cast_one,mul_one_div,log_div mp.ne' np.ne']
  rw [sum_congr rfl e,← sum_mul,one]; ring

theorem first_zero (hn : 0 < n) (hx : Inside X) :
    train false 1 X = 0 ∧ test f 1 X = 0 := by
  have one := normalized (m := 1) one_pos hn hx
  rw [sum_range_one] at one
  constructor
  · simp [train,empirical,one]
  · simp [test,empirical,evaluated,one]

theorem diffuse (hf : UnitH1 f f') (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, Function.Injective X := by
  have : IsProbabilityMeasure (dlaw f) := hf.isProbability
  have : NullSingletonClass (dlaw f) := by unfold dlaw; infer_instance
  exact pi_ae_injective (μ := dlaw f) n

/-- For large samples each of the three scores almost surely has a minimizing count. -/
theorem score_winners (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool) :
    ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∃ m, Wins (score f r) X m := by
  obtain ⟨F,hF,hB⟩ := hf.bounded
  filter_upwards [log_ge (5*F+5),eventually_ge_atTop 2] with n hl hn
  have := hf.isProbability_sample n
  have n0 : 0 < n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast n0
  have n1 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have far : ∀ᵐ X ∂sampleLaw f n, ∀ᶠ m : ℕ in atTop, score f r 1 X ≤ score f r m X := by
    filter_upwards [hf.ae_mem n,diffuse hf n,ideal_difference hf (by omega : 1 < n)] with X hx hi mix
    rcases r with _|b
    · have t : Tendsto (fun m : ℕ => (m:ℝ)/(2*n)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
      filter_upwards [t.eventually_ge_atTop (classical 1 X + log (2*n) + 1/n),
        eventually_gt_atTop 0] with m hm m0
      have mp : (0:ℝ) < m := by exact_mod_cast m0
      have a := (train_bounds m0 n0 (mass_facts hf hc hb m0 n0 hx)).1
      have l := log_le_sub_one_of_pos (show 0 < (m:ℝ)/(2*n) by positivity)
      rw [log_div mp.ne' (by positivity)] at l
      have e : (m:ℝ)/n = 2*(m/(2*n)) := by field_simp
      simp only [score,observed,zero_mul,sub_zero]
      change _ ≤ train false m X + (m-1:ℝ)/n
      rw [sub_div,e]
      linarith
    · filter_upwards [singles hi,eventually_gt_atTop (n^2)] with m hm big
      have m0 : 0 < m := by omega
      have base1 : ideal f false 1 X = 0 := by
        have z : (∫ Y, test f 1 Y ∂sampleLaw f n) = 0 := by
          rw [integral_congr_ae (g := fun _ => (0:ℝ)) ((hf.ae_mem n).mono fun Y hY =>
            (first_zero (f := f) n0 hY).2)]
          simp
        have w : (∫ Y, train false 1 Y ∂sampleLaw f n) = 0 := by
          rw [integral_congr_ae (g := fun _ => (0:ℝ)) ((hf.ae_mem n).mono fun Y hY =>
            (first_zero (f := f) n0 hY).1)]
          simp
        unfold ideal
        rw [centered (integrable_train hf false 1 n) (integrable_test hf 1 n),z,w,
          (first_zero (f := f) n0 hx).1]
        simp
      have t1 : (∫ Y, train false m Y ∂sampleLaw f n) ≤ log n - log m := by
        have := integral_mono_ae (integrable_train hf false m n)
          (integrable_const (log (n:ℝ) - log m)) ((hf.ae_mem n).mono fun Y hY =>
            (train_bounds m0 n0 (mass_facts hf hc hb m0 n0 hY)).2)
        simpa using this
      have t2 : log n - 5*F/√n ≤ ∫ Y, test f m Y ∂sampleLaw f n := by
        have := integral_mono_ae (integrable_const (log (n:ℝ) - 5*F/√n))
          (integrable_test hf m n) ((hf.ae_mem n).mono fun Y hY => by
            have := kl_fine hf hc hb hF hB hn big hY
            unfold kl at this
            simp only
            linarith)
        simpa using this
      have t3 : 5*F/√(n:ℝ) ≤ 5*F :=
        div_le_self (by linarith) (one_le_sqrt.mpr (by linarith))
      have low : 5 ≤ ideal f false m X := by
        unfold ideal
        rw [centered (integrable_train hf false m n) (integrable_test hf m n),
          train_single m0 n0 hx hm]
        linarith
      have d : 2/(n-1:ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have u := abs_le.mp (mix 1 one_pos)
      have v := abs_le.mp (mix m m0)
      cases b <;> simp only [score,observed,zero_mul,sub_zero] <;> linarith
  filter_upwards [far] with X hX
  obtain ⟨N,hN⟩ := eventually_atTop.mp hX
  let I := Icc 1 (max 1 N)
  have h1 : 1 ∈ I := mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩
  obtain ⟨m,hm,w⟩ := exists_min_image I (fun j => score f r j X) ⟨1,h1⟩
  refine ⟨m,(mem_Icc.mp hm).1,fun k hk => ?_⟩
  by_cases a : k ∈ I
  · exact w k a
  · exact (w 1 h1).trans (hN k (by
      by_contra! z
      exact a (mem_Icc.mpr ⟨hk,z.le.trans (le_max_right _ _)⟩)))

/-- A measurable rule picks the least minimizing count, for each of the three scores. -/
theorem likelihood_winner (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool) :
    ∃ p : ∀ n, (Fin n → ℝ) → ℕ, (∀ n, Measurable (p n)) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
        Wins (score f r) X (p n X) ∧ ∀ k, Wins (score f r) X k → p n X ≤ k := by
  classical
  let P := fun {n : ℕ} (X : Fin n → ℝ) (m : ℕ) =>
    Wins (score f r) X m ∨ (m = 1 ∧ ¬ ∃ k, Wins (score f r) X k)
  have ex {n : ℕ} (X : Fin n → ℝ) : ∃ m, P X m := by
    by_cases a : ∃ k, Wins (score f r) X k
    · obtain ⟨k,hk⟩ := a
      exact ⟨k,.inl hk⟩
    · exact ⟨1,.inr ⟨rfl,a⟩⟩
  have meas (n m : ℕ) : MeasurableSet {X : Fin n → ℝ | Wins (score f r) X m} := by
    by_cases h : 0 < m
    · simp only [Wins,h,true_and,Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_observed r) (measurable_observed r)
    · simp [Wins,h]
  refine ⟨fun _ X => Nat.find (ex X),fun n => measurable_find ex ?_,?_⟩
  · intro m
    have a : MeasurableSet {X : Fin n → ℝ | ∃ k, Wins (score f r) X k} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion (meas n)
    exact (meas n m).union ((show MeasurableSet {X : Fin n → ℝ | m=1} by simp).inter a.compl)
  · filter_upwards [score_winners hf hc hb r] with n h
    filter_upwards [h] with X hx
    exact ⟨(Nat.find_spec (ex X)).resolve_right (fun q => q.2 hx),
      fun k hk => Nat.find_min' (ex X) (Or.inl hk)⟩

theorem selected_kl (f : ℝ → ℝ) {p : (Fin n → ℝ) → ℕ} (hp : Measurable p) :
    Measurable (fun X => kl f (p X) X) := by
  intro s hs
  have e : (fun X : Fin n → ℝ => kl f (p X) X) ⁻¹' s =
      ⋃ k : ℕ, p ⁻¹' {k} ∩ (@kl n f k) ⁻¹' s := by
    ext X
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨p X,rfl,h⟩
    · rintro ⟨k,rfl,h⟩
      exact h
  rw [e]
  exact MeasurableSet.iUnion fun k =>
    (hp (measurableSet_singleton k)).inter (measurable_kl f k n hs)

/-- The expected share of the hindsight gain is -1/2 for a measurable unrestricted winner
of classical AIC or of either perfect likelihood correction. -/
theorem likelihood_share (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    (p : ∀ n, (Fin n → ℝ) → ℕ) (hp : ∀ n, Measurable (p n))
    (hw : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, Wins (score f r) X (p n X)) :
    Tendsto (fun n => (logRisk f n - ∫ X, kl f (p n X) X ∂sampleLaw f n) / logGain f n) atTop
      (𝓝 (-1/2)) := by
  have m (n : ℕ) := selected_kl f (hp n)
  have law : logCost f (score f r) := cost_of hf hc hb r
  have t := (law p hw (.of_forall fun n => (m n).aestronglyMeasurable)).2.1.neg
  rw [show (-1/2:ℝ) = -(1/2) by norm_num]
  refine t.congr fun n => ?_
  unfold meanLoss
  ring

/-- The linear density 1/2+x on the unit interval. -/
def ramp (x : ℝ) := (Set.Icc (0:ℝ) 1).indicator (fun x => 1/2+x) x

theorem ramp_density : UnitDensity ramp (fun _ => 1) := by
  have e {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : ramp x = 1/2+x := Set.indicator_of_mem h _
  refine ⟨⟨fun x h => Set.indicator_of_notMem h _,fun x => ?_,?_,memLp_const _,fun x h => ?_,?_⟩,
    ⟨0,fun t _ => ?_⟩⟩
  · exact Set.indicator_nonneg (fun x h => by have := h.1; linarith) x
  · rw [intervalIntegral.integral_congr (g := fun x => 1/2+x) fun x h => e (by
      rwa [Set.uIcc_of_le zero_le_one] at h),
      intervalIntegral.integral_add (by simp) (by simp),integral_id]
    norm_num
  · rw [e h,e ⟨le_rfl,zero_le_one⟩]; simp
  · simp
  · simp

theorem ramp_low : ∀ x ∈ Set.Ioc (0:ℝ) 1, (1/2:ℝ) ≤ ramp x := by
  intro x h
  rw [ramp,Set.indicator_of_mem (Set.Ioc_subset_Icc_self h)]
  linarith [h.1]

/-- All hypotheses hold for the linear density, so its likelihood cost is one half. -/
theorem ramp_cost : logCost ramp (@classical) ∧ ∀ b, logCost ramp (fun {n} => @ideal n ramp b) :=
  ⟨classical_cost ramp_density one_half_pos ramp_low,
    perfect_cost ramp_density one_half_pos ramp_low⟩

end OracleCount.RegularSecond.AIC.LogScore
