module
public import RegularSecond.AIC.Squared

/-! # Measurable unrestricted selection and the negative hindsight share
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {S : Contrast} {n : ℕ}

theorem score_measurable (hs : EitherScore f S) (n m : ℕ) :
    Measurable (@S n m) := by
  have e : Measurable (@energy n m) := by
    unfold energy
    refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _
    exact (((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (measurable_count (1/m) 0 n (j:ℤ))).pow_const 2)
  rcases hs with h|h
  · have eq : @S n m = @lscv n m := funext (h m)
    rw [eq]
    unfold lscv penalty
    fun_prop
  · have eq : @S n m = @exactScore n f m := funext (h m)
    rw [eq]
    exact e.neg.add_const _

theorem first_winner (hf : UnitH1 f f') (hs : EitherScore f S) :
    ∃ p : ∀ n, (Fin n → ℝ) → ℕ, (∀ n, Measurable (p n)) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
        Wins S X (p n X) ∧ ∀ k, Wins S X k → p n X ≤ k := by
  classical
  let P := fun {n : ℕ} (X : Fin n → ℝ) (m : ℕ) =>
    Wins S X m ∨ (m = 1 ∧ ¬ ∃ k, Wins S X k)
  have ex {n : ℕ} (X : Fin n → ℝ) : ∃ m, P X m := by
    by_cases a : ∃ k, Wins S X k
    · obtain ⟨k,hk⟩ := a
      exact ⟨k,.inl hk⟩
    · exact ⟨1,.inr ⟨rfl,a⟩⟩
  have meas (n m : ℕ) : MeasurableSet {X : Fin n → ℝ | Wins S X m} := by
    by_cases h : 0 < m
    · simp only [Wins,h,true_and,Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (score_measurable hs n m) (score_measurable hs n k)
    · simp [Wins,h]
  refine ⟨fun _ X => Nat.find (ex X),fun n => measurable_find ex ?_,?_⟩
  · intro m
    have a : MeasurableSet {X : Fin n → ℝ | ∃ k, Wins S X k} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion (meas n)
    exact (meas n m).union ((show MeasurableSet {X : Fin n → ℝ | m=1} by simp).inter a.compl)
  · filter_upwards [winners hf hs] with n h
    filter_upwards [h.1] with X hx
    exact ⟨(Nat.find_spec (ex X)).resolve_right (fun q => q.2 hx),
      fun k hk => Nat.find_min' (ex X) (Or.inl hk)⟩

theorem selected_measurable (hf : UnitH1 f f') {p : (Fin n → ℝ) → ℕ}
    (hp : Measurable p) (hw : ∀ᵐ X ∂sampleLaw f n, Wins S X (p X)) :
    AEStronglyMeasurable (fun X => lossAt f (p X) X) (sampleLaw f n) := by
  have a : Measurable (fun z : (Fin n → ℝ) × ℕ => lossAt f (max 1 z.2) z.1) :=
    measurable_from_prod_countable_left fun m =>
      measurable_loss (by positivity : (0:ℝ) < 1 / (max 1 m : ℕ)) hf.memLp n
  refine (a.comp (measurable_id.prodMk hp)).aestronglyMeasurable.congr ?_
  filter_upwards [hw] with X h
  change lossAt f (max 1 (p X)) X = _
  rw [max_eq_right h.1]

theorem negative_share (hf : UnitDensity f f') (hs : EitherScore f S)
    (p : ∀ n, (Fin n → ℝ) → ℕ) (hp : ∀ n, Measurable (p n))
    (hw : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, Wins S X (p n X)) :
    Tendsto (fun n => (unitRisk f n -
      ∫ X, lossAt f (p n X) X ∂sampleLaw f n) / unitGain f n) atTop
      (𝓝 (-1 / √(1 + 3*slopeRatio f f'))) := by
  have h : 1 ≤ deviation f f' := one_le_sqrt.mpr
    (by linarith [slopeRatio_nonneg hf.toUnitH1])
  have law := cost_law hf.toUnitH1 h (squared_separated hf) (squared_tilt hf hs)
  have t := (law p hw (hw.mono fun n w => selected_measurable hf.toUnitH1 (hp n) w)).2.1
  simpa only [meanLoss,deviation,← neg_div,neg_sub] using t.neg

end OracleCount.RegularSecond.AIC
