module

public import SharpRisk.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-! # The Gaussian grid model

* `gaussLaw_sum`: a sum of s independent standard normal variables is N(0, s).
* `gaussLaw_fin`: the law of the first m variables is the product law on `Fin m → ℝ`.
* `gaussLaw_shift`, `gaussLaw_group`: shifted and normalized group sums have the same law.
* `modelRisk_continuous`: the risk is continuous in slope and density, hence measurable.
* `modelRisk_add`, `modelRisk_refine`, `modelRisk_le`: Lemma 2 of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-! ### The optimum as a function of a parameter -/

theorem opt_continuous {E : Type*} [TopologicalSpace E] {c : E → ℕ → ℕ → ℝ}
    (h : ∀ i j, Continuous fun x => c x i j) (m : ℕ) : Continuous fun x => opt (c x) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simpa only [opt_zero] using continuous_const
    · simp only [opt]
      exact Continuous.finset_inf'_apply _ fun i _ => (ih i i.isLt).add (h _ _)

theorem opt_measurable {E : Type*} [MeasurableSpace E] {c : E → ℕ → ℕ → ℝ}
    (h : ∀ i j, Measurable fun x => c x i j) (m : ℕ) : Measurable fun x => opt (c x) m := by
  have hm : Measurable c := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j
  exact (opt_continuous (c := fun c : ℕ → ℕ → ℝ => c) (fun i j => by fun_prop) m).measurable.comp hm

/-- One step is a chain. -/
theorem opt_le_one (c : ℕ → ℕ → ℝ) {m : ℕ} (hm : 0 < m) : opt c m ≤ c 0 m := by
  simpa [opt_zero] using opt_le c hm

/-! ### Laws of sums -/

instance : IsProbabilityMeasure gaussLaw := by unfold gaussLaw; infer_instance

theorem gauss_sum {ι : Type*} (s : Finset ι) :
    HasLaw (fun g : ι → ℝ => ∑ l ∈ s, g l) (gaussianReal 0 s.card)
      (Measure.infinitePi fun _ => gaussianReal 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by fun_prop, ?_⟩
    simp [Measure.map_const]
  | insert i s hi ih =>
    refine ⟨by fun_prop, ?_⟩
    have hI : iIndepFun (fun (l : ι) (g : ι → ℝ) => g l)
        (Measure.infinitePi fun _ : ι => gaussianReal 0 1) :=
      iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
    have h := hI.indepFun_finsetSum_of_notMem (fun l => measurable_pi_apply l) hi
    have h1 : HasLaw (fun g : ι → ℝ => g i) (gaussianReal 0 1)
        (Measure.infinitePi fun _ : ι => gaussianReal 0 1) :=
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    have h2 : (∑ l ∈ s, fun g : ι → ℝ => g l) = fun g => ∑ l ∈ s, g l := by ext; simp
    rw [h2] at h
    have := gaussianReal_add_gaussianReal_of_indepFun h ih h1
    rw [Finset.card_insert_of_notMem hi]
    convert this using 2
    · ext g; simp [Finset.sum_insert hi, add_comm]
    · simp
    · simp

/-- A sum over s of the variables has law N(0, |s|). -/
theorem gaussLaw_sum (s : Finset ℕ) :
    HasLaw (fun g : ℕ → ℝ => ∑ l ∈ s, g l) (gaussianReal 0 s.card) gaussLaw := gauss_sum s

theorem gaussLaw_sum_sq_integrable (s : Finset ℕ) :
    Integrable (fun g : ℕ → ℝ => (∑ l ∈ s, g l)^2) gaussLaw := by
  have h : Integrable (fun x : ℝ => x^2) (gaussianReal 0 s.card) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← (gaussLaw_sum s).map_eq] at h
  exact h.comp_aemeasurable (gaussLaw_sum s).aemeasurable

theorem gaussLaw_sum_sq (s : Finset ℕ) :
    ∫ g, (∑ l ∈ s, g l)^2 ∂gaussLaw = s.card := by
  have h : ∫ x, x^2 ∂gaussianReal 0 s.card = s.card := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := (s.card : ℝ≥0))
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  rw [← (gaussLaw_sum s).map_eq, integral_map (gaussLaw_sum s).aemeasurable (by fun_prop)] at h
  exact h

/-- The first m variables under `gaussLaw`. -/
theorem gaussLaw_fin (m : ℕ) :
    gaussLaw.map (fun g (i : Fin m) => g i) = Measure.pi fun _ : Fin m => gaussianReal 0 1 := by
  rw [gaussLaw, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1)
    Fin.val_injective, Measure.infinitePi_eq_pi]

theorem gaussLaw_shift (m : ℕ) : gaussLaw.map (fun g l => g (m+l)) = gaussLaw :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1)
    (add_right_injective m)

/-- Normalized sums over consecutive groups of q variables. -/
def groupSum (q : ℕ) (g : ℕ → ℝ) (p : ℕ) : ℝ := (√q)⁻¹ * ∑ r : Fin q, g (q*p+r)

theorem groupSum_measurable (q : ℕ) : Measurable (groupSum q) := by
  unfold groupSum; fun_prop

theorem gaussLaw_group {q : ℕ} (hq : 0 < q) : gaussLaw.map (groupSum q) = gaussLaw := by
  have hinj : Function.Injective fun p : ℕ × Fin q => q * p.1 + p.2 := by
    rintro ⟨a, r⟩ ⟨b, s⟩ h
    have h1 := congrArg (· / q) h
    have h2 := congrArg (· % q) h
    simp only [Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, Nat.div_eq_of_lt s.isLt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt, add_zero] at h1 h2
    exact Prod.ext h1 (Fin.ext h2)
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1) hinj
  have h2 := Measure.infinitePi_map_curry (X := ℝ)
    fun (_ : ℕ) (_ : Fin q) => gaussianReal 0 1
  have h3 := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : Fin q => gaussianReal 0 1)
    (f := fun _ y => (√q)⁻¹ * ∑ r : Fin q, y r) (fun _ => by fun_prop)
  have h4 : (Measure.infinitePi fun _ : Fin q => gaussianReal 0 1).map
      (fun y => (√q)⁻¹ * ∑ r : Fin q, y r) = gaussianReal 0 1 := by
    have h := gauss_sum (Finset.univ : Finset (Fin q))
    rw [show (fun y : Fin q → ℝ => (√q)⁻¹ * ∑ r : Fin q, y r) =
      (fun x => (√q)⁻¹ * x) ∘ fun y => ∑ r : Fin q, y r from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), h.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      have : (q:ℝ) ≠ 0 := by positivity
      simp [this]
  simp only [h4] at h3
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h3
  exact h3

/-! ### Costs of the model -/

theorem modelCost_nonneg {a b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (g : ℕ → ℝ) {i j : ℕ}
    (h : i < j) : 0 ≤ modelCost a b δ g i j := by
  have : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 h.le)
  unfold modelCost; positivity

theorem modelCost_integrable (a b δ : ℝ) (i j : ℕ) :
    Integrable (fun g => modelCost a b δ g i j) gaussLaw := by
  unfold modelCost
  exact (integrable_const _).add (((gaussLaw_sum_sq_integrable _).const_mul b).div_const _)

theorem modelCost_measurable (a b δ : ℝ) (i j : ℕ) :
    Measurable fun g => modelCost a b δ g i j := by
  unfold modelCost; fun_prop

theorem modelOpt_continuous (a b δ : ℝ) (m : ℕ) :
    Continuous fun g => opt (modelCost a b δ g) m :=
  opt_continuous (fun i j => by unfold modelCost; fun_prop) m

theorem modelOpt_measurable (a b δ : ℝ) (m : ℕ) :
    Measurable fun g => opt (modelCost a b δ g) m :=
  opt_measurable (modelCost_measurable a b δ) m

theorem modelOpt_nonneg {a b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (g : ℕ → ℝ) (m : ℕ) :
    0 ≤ opt (modelCost a b δ g) m := opt_nonneg (fun _ _ h => modelCost_nonneg hb hδ g h) m

theorem opt_zero_cost (m : ℕ) : opt (fun _ _ => 0) m = 0 := by
  simpa using opt_smul (fun _ _ => 0) le_rfl m

/-- Integrable for all parameters, since the optimum is Lipschitz in the costs. -/
theorem modelOpt_integrable (a b δ : ℝ) (m : ℕ) :
    Integrable (fun g => opt (modelCost a b δ g) m) gaussLaw := by
  refine (integrable_finsetSum (Finset.range (m+1) ×ˢ Finset.range (m+1)) fun p _ =>
    (modelCost_integrable a b δ p.1 p.2).abs).mono'
    (modelOpt_measurable a b δ m).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  simpa [opt_zero_cost] using opt_lip (modelCost a b δ g) (fun _ _ => 0) m

theorem modelRisk_nonneg (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (m : ℕ) :
    0 ≤ modelRisk a b δ m := integral_nonneg fun g => modelOpt_nonneg hb hδ g m

theorem modelRisk_zero (a b δ : ℝ) : modelRisk a b δ 0 = 0 := by simp [modelRisk, opt_zero]

/-- The cost of a single step, (2.3) in the note. -/
theorem modelRisk_one_step (a b δ : ℝ) {m : ℕ} (hm : 0 < m) :
    modelRisk a b δ m ≤ a^2 * (m*δ)^3 / 12 + b := by
  have h : ∫ g, modelCost a b δ g 0 m ∂gaussLaw = a^2 * (m*δ)^3 / 12 + b := by
    unfold modelCost
    rw [integral_add (integrable_const _)
      (((gaussLaw_sum_sq_integrable _).const_mul b).div_const _),
      integral_div _ fun g : ℕ → ℝ => b * (∑ l ∈ Finset.Ico 0 m, g l)^2,
      integral_const_mul b, gaussLaw_sum_sq]
    have : (m:ℝ) ≠ 0 := by positivity
    simp [this]
  rw [← h]
  exact integral_mono (modelOpt_integrable a b δ m) (modelCost_integrable a b δ 0 m)
    fun g => opt_le_one _ hm

/-! ### Continuity in slope and density -/

theorem modelRisk_sub_le (a b a' b' δ : ℝ) (m : ℕ) :
    |modelRisk a b δ m - modelRisk a' b' δ m| ≤
      ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
        (|a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
          |b - b'| * ∫ g, |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)| ∂gaussLaw) := by
  have hI (p : ℕ × ℕ) : Integrable
      (fun g : ℕ → ℝ => |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)|) gaussLaw :=
    ((gaussLaw_sum_sq_integrable _).div_const _).abs
  have hJ (p : ℕ × ℕ) : Integrable (fun g : ℕ → ℝ =>
      |a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
        |b - b'| * |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)|) gaussLaw :=
    (integrable_const _).add ((hI p).const_mul _)
  have h1 : ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
        (|a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
          |b - b'| * ∫ g, |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)| ∂gaussLaw) =
      ∫ g, ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
        (|a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
          |b - b'| * |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)|) ∂gaussLaw := by
    rw [integral_finsetSum _ fun p _ => hJ p]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_add (integrable_const _) ((hI p).const_mul _), integral_const_mul |b - b'|]
    simp
  rw [h1, modelRisk, modelRisk,
    ← integral_sub (modelOpt_integrable a b δ m) (modelOpt_integrable a' b' δ m)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((modelOpt_integrable a b δ m).sub (modelOpt_integrable a' b' δ m)).abs
    (integrable_finsetSum _ fun p _ => hJ p) fun g => ?_)
  refine (opt_lip _ _ m).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← abs_mul, ← abs_mul]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  unfold modelCost
  congr 1; ring

/-- The risk is continuous in (a, b), without sign conditions. -/
theorem modelRisk_continuous (δ : ℝ) (m : ℕ) :
    Continuous fun p : ℝ × ℝ => modelRisk p.1 p.2 δ m := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => modelRisk_sub_le p.1 p.2 p₀.1 p₀.2 δ m) ?_
  refine Continuous.tendsto' (by fun_prop) p₀ _ ?_
  simp

theorem modelRisk_measurable {E : Type*} [MeasurableSpace E] {u v : E → ℝ} (hu : Measurable u)
    (hv : Measurable v) (δ : ℝ) (m : ℕ) : Measurable fun x => modelRisk (u x) (v x) δ m :=
  (modelRisk_continuous δ m).measurable.comp (hu.prodMk hv)

/-! ### Subadditivity and refinement -/

theorem modelCost_shift (a b δ : ℝ) (g : ℕ → ℝ) (m i j : ℕ) :
    modelCost a b δ g (m+i) (m+j) = modelCost a b δ (fun l => g (m+l)) i j := by
  unfold modelCost
  rw [Finset.sum_Ico_add, add_comm i m, add_comm j m]
  push_cast
  simp only [add_sub_add_left_eq_sub]

theorem modelRisk_add (a b : ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) (_hb : 0 ≤ b) (m m' : ℕ) :
    modelRisk a b δ (m+m') ≤ modelRisk a b δ m + modelRisk a b δ m' := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (m+l) := by fun_prop
  have hi := modelOpt_integrable a b δ m'
  rw [← gaussLaw_shift m] at hi
  have hs : modelRisk a b δ m' = ∫ g, opt (modelCost a b δ fun l => g (m+l)) m' ∂gaussLaw := by
    conv_lhs => rw [modelRisk, ← gaussLaw_shift m]
    exact integral_map hm.aemeasurable (modelOpt_measurable a b δ m').aestronglyMeasurable
  have hi' : Integrable (fun g => opt (modelCost a b δ fun l => g (m+l)) m') gaussLaw :=
    hi.comp_measurable hm
  rw [hs, modelRisk, modelRisk, ← integral_add (modelOpt_integrable a b δ m) hi']
  refine integral_mono (modelOpt_integrable a b δ _)
    ((modelOpt_integrable a b δ m).add hi') fun g => ?_
  have h := opt_add (modelCost a b δ g) m m'
  simpa only [modelCost_shift] using h

theorem modelRisk_mul (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (u m : ℕ) :
    modelRisk a b δ (u*m) ≤ u * modelRisk a b δ m := by
  induction u with
  | zero => simp [modelRisk_zero]
  | succ u ih =>
    rw [Nat.succ_mul]
    push_cast
    linarith [modelRisk_add a b hδ hb (u*m) m]

theorem sum_groupSum (q : ℕ) (g : ℕ → ℝ) (i j : ℕ) (h : i ≤ j) :
    ∑ p ∈ Finset.Ico i j, groupSum q g p = (√q)⁻¹ * ∑ l ∈ Finset.Ico (q*i) (q*j), g l := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [Finset.sum_Ico_succ_top h, ih, groupSum, ← mul_add, mul_add_one,
      ← Finset.sum_Ico_consecutive g (Nat.mul_le_mul_left q h) (Nat.le_add_right _ q),
      Finset.sum_Ico_eq_sum_range g (q*j), Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range fun r => g (q*j+r)]

theorem modelCost_group (a b δ : ℝ) {q : ℕ} (hq : 0 < q) (g : ℕ → ℝ) (i j : ℕ) (h : i < j) :
    modelCost a b δ g (q*i) (q*j) = modelCost a b (q*δ) (groupSum q g) i j := by
  have h0 : (0:ℝ) < q := by positivity
  have h1 : (j:ℝ) - i ≠ 0 := (sub_pos.2 (Nat.cast_lt.2 h)).ne'
  unfold modelCost
  rw [sum_groupSum q g i j h.le, mul_pow (√q)⁻¹, inv_pow, Real.sq_sqrt h0.le]
  push_cast
  rw [← mul_sub]
  field_simp

/-- Grouping q cells, for all slopes and densities. -/
theorem modelRisk_refine' (a b δ : ℝ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    modelRisk a b δ (q*m) ≤ modelRisk a b (q*δ) m := by
  have hm := groupSum_measurable q
  have hi := modelOpt_integrable a b (q*δ) m
  rw [← gaussLaw_group hq] at hi
  have hs : modelRisk a b (q*δ) m =
      ∫ g, opt (modelCost a b (q*δ) (groupSum q g)) m ∂gaussLaw := by
    conv_lhs => rw [modelRisk, ← gaussLaw_group hq]
    exact integral_map hm.aemeasurable (modelOpt_measurable a b (q*δ) m).aestronglyMeasurable
  rw [hs, modelRisk]
  refine integral_mono (modelOpt_integrable a b δ _) (hi.comp_measurable hm) fun g => ?_
  exact (opt_refine (modelCost a b δ g) hq m).trans
    (opt_mono fun i j h _ => (modelCost_group a b δ hq g i j h).le)

theorem modelRisk_refine {δ : ℝ} (_hδ : 0 ≤ δ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    modelRisk 1 1 δ (q*m) ≤ modelRisk 1 1 (q*δ) m := modelRisk_refine' 1 1 δ hq m

/-- One bin per unit of length. -/
theorem modelRisk_le {a b : ℝ} (hb : 0 ≤ b) {T k : ℕ} (_hT : 0 < T) (hk : 0 < k) :
    modelRisk a b (1/k) (T*k) ≤ T * (a^2/12 + b) := by
  refine (modelRisk_mul a b (by positivity) hb T k).trans
    (mul_le_mul_of_nonneg_left ?_ T.cast_nonneg)
  have h := modelRisk_one_step a b (1/k) hk
  have h0 : (k:ℝ) ≠ 0 := by positivity
  rwa [mul_one_div_cancel h0, one_pow, mul_one] at h

end OracleCount.SharpRisk
