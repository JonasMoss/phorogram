module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section


/-! A finite-mesh exponential inequality for predictable Poisson sums.
The coefficients may use the entire strictly earlier count history. -/

@[expose] public section
namespace OracleCount

def poissonTilt (r : ℝ≥0) (a : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (a * k - r * (exp a - 1)))

theorem lintegral_poissonTilt (r : ℝ≥0) (a : ℝ) :
    ∫⁻ k, poissonTilt r a k ∂poissonMeasure r = 1 := by
  let b : ℝ≥0 := ⟨(r : ℝ) * exp a, by positivity⟩
  have key (k : ℕ) : poissonTilt r a k * poissonMeasure r {k} = poissonMeasure b {k} := by
    rw [poissonMeasure_singleton, poissonMeasure_singleton, poissonTilt,
      ← ENNReal.ofReal_mul (exp_pos _).le]
    congr 1
    change _ = exp (-((r : ℝ) * exp a)) * ((r : ℝ) * exp a) ^ k / _
    rw [mul_pow, ← exp_natCast_mul, mul_div_assoc', ← mul_assoc, ← exp_add]
    rw [show a * (k : ℝ) - ↑r * (exp a - 1) + -↑r =
      -((r : ℝ) * exp a) + ↑k * a by ring, exp_add]
    ring
  rw [lintegral_countable']
  simp_rw [key]
  simpa using (lintegral_countable' (μ := poissonMeasure b) (fun _ => (1 : ℝ≥0∞))).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem poissonTilt_step {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Y : Ω → α} {X : Ω → ℕ} {r : ℝ≥0}
    (hY : Measurable Y) (hX : Measurable X) (hlaw : P.map X = poissonMeasure r)
    (hi : IndepFun Y X P) (U : α → ℝ≥0∞) (a : α → ℝ) :
    ∫⁻ w, U (Y w) * poissonTilt r (a (Y w)) (X w) ∂P = ∫⁻ w, U (Y w) ∂P := by
  let F : α × ℕ → ℝ≥0∞ := fun p => U p.1 * poissonTilt r (a p.1) p.2
  have hF := measurable_of_countable F
  change ∫⁻ w, F (Y w, X w) ∂P = _
  rw [← lintegral_map hF (hY.prodMk hX),
      hi.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable,
      hlaw, lintegral_prod _ hF.aemeasurable, ← lintegral_map (measurable_of_countable U) hY]
  refine lintegral_congr fun y => ?_
  change ∫⁻ k, U y * poissonTilt r (a y) k ∂poissonMeasure r = _
  rw [lintegral_const_mul _ (measurable_of_countable _), lintegral_poissonTilt, mul_one]

abbrev Policy := (i : ℕ) → (Fin i → ℕ) → ℝ

def past (X : ℕ → Ω → ℕ) (i : ℕ) (w : Ω) : Fin i → ℕ := fun j => X j w

omit [IsProbabilityMeasure P] in
theorem past_indep {X : ℕ → Ω → ℕ} {n i : ℕ}
    (hi : i < n) (hx : ∀ j < n, Measurable (X j))
    (h : iIndepFun (fun j : Fin n => X j.val) P) :
    IndepFun (past X i) (X i) P := by
  let s := Finset.univ.filter (fun j : Fin n => j.val < i)
  let t : Finset (Fin n) := {⟨i, hi⟩}
  have hd : Disjoint s t := by simp [s, t]
  let f (v : ↥s → ℕ) (j : Fin i) := v ⟨⟨j, lt_trans j.isLt hi⟩, by simp [s, j.isLt]⟩
  let g (v : ↥t → ℕ) := v ⟨⟨i, hi⟩, by simp [t]⟩
  exact (h.indepFun_finset s t hd (fun j => hx _ j.isLt)).comp
    (measurable_of_countable f) (measurable_of_countable g)

def logWeight (r : ℕ → ℝ≥0) (a : Policy) (X : ℕ → Ω → ℕ) (n : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (a i (past X i w) * X i w -
    r i * (exp (a i (past X i w)) - 1))

private def weightOn (r : ℕ → ℝ≥0) (a : Policy) (i : ℕ) (v : Fin i → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (logWeight r a
    (fun k (_ : Unit) => if h : k < i then v ⟨k,h⟩ else 0) i ()))

omit [MeasurableSpace Ω] in
private lemma weightOn_past (r : ℕ → ℝ≥0) (a : Policy) (X : ℕ → Ω → ℕ) (i : ℕ) (w : Ω) :
    weightOn r a i (past X i w) = ENNReal.ofReal (exp (logWeight r a X i w)) := by
  unfold weightOn logWeight
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he : past (fun k (_ : Unit) => if h : k < i then past X i w ⟨k,h⟩ else 0) j () =
      past X j w := by
    funext k
    simp [past, lt_trans k.isLt hj']
  rw [he]
  simp [hj', past]

variable {r : ℕ → ℝ≥0} {X : ℕ → Ω → ℕ} {n : ℕ}

omit [IsProbabilityMeasure P] in
lemma measurable_past (hx : ∀ j < n, Measurable (X j)) :
    Measurable (past X n) := by
  apply Measurable.of_eval
  intro i
  exact hx i i.isLt

omit [IsProbabilityMeasure P] in
theorem measurable_weight (r : ℕ → ℝ≥0) (a : Policy) (hx : ∀ j < n, Measurable (X j)) :
    Measurable (fun w => ENNReal.ofReal (exp (logWeight r a X n w))) := by
  simp_rw [← weightOn_past]
  exact (measurable_of_countable (weightOn r a n)).comp (measurable_past hx)

/-- Exact normalization with arbitrary predictable tilts, including zero intensity. -/
theorem poisson_exp_identity (a : Policy) (hx : ∀ i < n, Measurable (X i))
    (hlaw : ∀ i < n, P.map (X i) = poissonMeasure (r i))
    (hi : iIndepFun (fun j : Fin n => X j.val) P) :
    ∫⁻ w, ENNReal.ofReal (exp (logWeight r a X n w)) ∂P = 1 := by
  suffices h : ∀ k ≤ n, ∫⁻ w, ENNReal.ofReal (exp (logWeight r a X k w)) ∂P = 1 from h n le_rfl
  intro k hk
  induction k with
  | zero => simp [logWeight]
  | succ k ih =>
    have hY := measurable_past (X := X) (n := k) (fun j hj => hx j (by omega))
    have step := poissonTilt_step hY (hx k hk) (hlaw k hk)
      (past_indep hk hx hi) (weightOn r a k) (a k)
    simp_rw [weightOn_past] at step
    rw [← ih (by omega), ← step]
    refine lintegral_congr fun w => ?_
    rw [logWeight, Finset.sum_range_succ, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    rfl

theorem poisson_log_tail (a : Policy) (hx : ∀ i < n, Measurable (X i))
    (hlaw : ∀ i < n, P.map (X i) = poissonMeasure (r i))
    (hi : iIndepFun (fun j : Fin n => X j.val) P) (x : ℝ) :
    P.real {w | x ≤ logWeight r a X n w} ≤ exp (-x) := by
  have h := mul_meas_ge_le_lintegral (μ := P) (measurable_weight r a hx)
    (ENNReal.ofReal (exp x))
  rw [poisson_exp_identity a hx hlaw hi] at h
  have bound := ENNReal.toReal_mono ENNReal.one_ne_top h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_one,
    ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, exp_le_exp] at bound
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact bound

/-- Optional stopping here needs only a new predictable policy. After the first
crossing its coefficients vanish, so the log weight stays at the crossing value. -/
theorem poisson_log_max (a : Policy) (hx : ∀ i < n, Measurable (X i))
    (hlaw : ∀ i < n, P.map (X i) = poissonMeasure (r i))
    (hi : iIndepFun (fun j : Fin n => X j.val) P) (x : ℝ) :
    P.real {w | ∃ k ≤ n, x ≤ logWeight r a X k w} ≤ exp (-x) := by
  classical
  let hit (i : ℕ) (v : Fin i → ℕ) := ∃ j : ℕ, ∃ h : j ≤ i,
    ENNReal.ofReal (exp x) ≤ weightOn r a j (fun t => v (Fin.castLE h t))
  let stop : Policy := fun i v => if hit i v then 0 else a i v
  refine le_trans (measureReal_mono ?_) (poisson_log_tail stop hx hlaw hi x)
  intro w hw
  change ∃ k ≤ n, x ≤ logWeight r a X k w at hw
  change x ≤ logWeight r stop X n w
  have hhit (i : ℕ) : hit i (past X i w) ↔ ∃ j ≤ i, x ≤ logWeight r a X j w := by
    unfold hit
    have e (j : ℕ) (h : j ≤ i) : (fun t => past X i w (Fin.castLE h t)) = past X j w := rfl
    simp_rw [e, weightOn_past, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, exp_le_exp]
    simp
  let k := Nat.find hw
  have hk : k ≤ n ∧ x ≤ logWeight r a X k w := Nat.find_spec hw
  have key (i : ℕ) : stop i (past X i w) = if i < k then a i (past X i w) else 0 := by
    have eq : hit i (past X i w) ↔ k ≤ i := by
      rw [hhit]
      constructor
      · rintro ⟨j, hj, hj'⟩
        by_cases hik : i < k
        · have hjk := hj.trans_lt hik
          exact ((Nat.find_min hw hjk) ⟨hjk.le.trans hk.1, hj'⟩).elim
        · exact le_of_not_gt hik
      · exact fun h => ⟨k, h, hk.2⟩
    simp only [stop, eq, ← not_lt, ite_not]
  apply hk.2.trans_eq
  unfold logWeight
  rw [← Finset.sum_subset (s₁ := Finset.range k) (s₂ := Finset.range n)
    (Finset.range_mono hk.1) (f := fun i => stop i (past X i w) * X i w -
      r i * (exp (stop i (past X i w)) - 1)) (by
        intro i _ hi'
        simp [key, show ¬ i < k from fun h => hi' (Finset.mem_range.mpr h)])]
  refine Finset.sum_congr rfl fun i hi' => ?_
  simp [key, Finset.mem_range.mp hi']

end OracleCount
