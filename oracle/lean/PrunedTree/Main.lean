import PrunedTree.Rule
import PrunedTree.Tail

/-! # The inequality for the pruned tree with the older price

`pruned_bound`: the mean loss of the pruned tree is at most 100 lam times the cost of any tree, and a remainder of order
n^(-4). On the event `Good` the counts of all intervals that are used are near their means, and no observation is at 1.
Then the trees are compared as in the proof of Theorem 9 of `oracle/entries/roughness.md`, with (5) there. -/

open Set MeasureTheory Filter
noncomputable section
namespace OracleCount.PrunedTree
open GeneralPilot hiding bias
variable {n : ℕ} {lam : ℝ} {f : ℝ → ℝ} {T : Finset (ℕ × ℕ)} {X : Fin n → ℝ}

/-- The intervals whose counts are used: those that may be cut, and their halves. -/
def used (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (Nat.log 2 (n^2) + 2)).biUnion fun j => (Finset.range (2^j)).image (Prod.mk j)

theorem mem_used {i : ℕ × ℕ} : i ∈ used n ↔ i.1 < Nat.log 2 (n^2) + 2 ∧ Inside i := by
  simp only [used, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Inside]
  constructor
  · rintro ⟨j, hj, k, hk, rfl⟩; exact ⟨hj, hk⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h1, _, h2, rfl⟩

theorem used_card (hn : 0 < n) : (used n).card ≤ 4 * n^2 := by
  have h1 : (used n).card ≤ ∑ j ∈ Finset.range (Nat.log 2 (n^2) + 2), 2^j :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Finset.card_image_le.trans_eq (Finset.card_range _))
  have h2 := Nat.geomSum_lt (m := 2) (n := Nat.log 2 (n^2) + 2) (s := Finset.range (Nat.log 2 (n^2) + 2)) le_rfl
    fun k hk => Finset.mem_range.mp hk
  have h3 := Nat.pow_log_le_self 2 (show n^2 ≠ 0 by positivity)
  rw [pow_add] at h2
  omega

theorem Allowed.used {i : ℕ × ℕ} (h : Allowed n i) :
    i ∈ used n ∧ low i ∈ PrunedTree.used n ∧ high i ∈ PrunedTree.used n := by
  have h1 : i.1 ≤ Nat.log 2 (n^2) := Nat.le_log_of_pow_le one_lt_two h.2
  have h2 : Inside i := h.1
  refine ⟨mem_used.mpr ⟨by omega, h2⟩, mem_used.mpr ⟨?_, h2.low⟩, mem_used.mpr ⟨?_, h2.high⟩⟩
  · change i.1 + 1 < _; omega
  · change i.1 + 1 < _; omega

/-- All counts that are used are near their means, and all observations lie in [0,1). -/
def Good (f : ℝ → ℝ) (X : Fin n → ℝ) : Prop :=
  (∀ k, X k ∈ Ico (0:ℝ) 1) ∧ ∀ i ∈ used n, Close n (share X i) (mass f i)

theorem measurableSet_good (f : ℝ → ℝ) : MeasurableSet {X : Fin n → ℝ | Good f X} := by
  have e : {X : Fin n → ℝ | Good f X} = (⋂ k, {X | X k ∈ Ico (0:ℝ) 1}) ∩
      ⋂ i ∈ used n, {X | Close n (share X i) (mass f i)} := by ext X; simp [Good]
  rw [e]
  refine (MeasurableSet.iInter fun k => measurable_pi_apply k measurableSet_Ico).inter
    (Finset.measurableSet_biInter _ fun i _ => ?_)
  have := measurable_share (n := n) i
  exact measurableSet_le (by fun_prop) measurable_const

theorem law_prob (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : Integrable f unitVol) :
    IsProbabilityMeasure (densLaw f) := by
  have e : ∫ x, f x ∂unitVol = 1 := by rw [← h1, intervalIntegral.integral_of_le zero_le_one]; rfl
  constructor
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← unitVol, ← ofReal_integral_eq_lintegral_ofReal hf
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => h0 x ⟨hx.1.le, hx.2⟩)), e, ENNReal.ofReal_one]

theorem law_bin (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hf : Integrable f unitVol) {i : ℕ × ℕ} (hi : Inside i) :
    (densLaw f).real (Ico (bin i).1 (bin i).2) = mass f i := by
  have hc : Integrable f (volume.restrict (cell i)) := by rw [← unit_bin hi]; exact hf.restrict
  have hp : 0 ≤ᵐ[volume.restrict (cell i)] f := (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => h0 x
    ⟨hi.bin.1.trans (show (bin i).1 < x from hx.1).le, (show x ≤ (bin i).2 from hx.2).trans hi.bin.2⟩)
  rw [measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico, ← unitVol, unit_bin hi,
    ← ofReal_integral_eq_lintegral_ofReal hc hp, ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]
  rfl

theorem hits_share (hn : 0 < n) (X : Fin n → ℝ) (i : ℕ × ℕ) :
    TailCounts.hits X (Ico (bin i).1 (bin i).2) = n * share X i := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [share_eq, mul_div_cancel₀ _ this]; rfl

/-- The bad event has probability at most 8 n^(-6). -/
theorem bad_prob (hn : 0 < n) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hf : Integrable f unitVol) : (GeneralPilot.sampleLaw f n).real {X | ¬ Good f X} ≤ 8 / n^6 := by
  have hP := law_prob h0 h1 hf
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  let E (i : ℕ × ℕ) : Set (Fin n → ℝ) := {X | ¬ Close n (share X i) (mass f i)}
  have hE : ∀ i ∈ used n, (GeneralPilot.sampleLaw f n).real (E i) ≤ 2 / n^8 := by
    intro i hi
    have h := count_tail (n := n) (ν := densLaw f) (I := Ico (bin i).1 (bin i).2) measurableSet_Ico hl
    rw [law_bin h0 hf (mem_used.mp hi).2] at h
    simp only [hits_share hn] at h
    have e : (2:ℝ) / n^8 = 2 * Real.exp (-(8 * Real.log n)) := by
      rw [Real.exp_neg, show 8 * Real.log n = ((8:ℕ):ℝ) * Real.log n by norm_num, Real.exp_natCast_mul,
        Real.exp_log hn0]; rfl
    rw [e]
    refine le_trans (le_of_eq ?_) h
    congr 1; ext X; simp [E, Close]
  have hX : ∀ᵐ X ∂GeneralPilot.sampleLaw f n, ∀ k, X k ∈ Ico (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have h2 : ∀ᵐ x ∂densLaw f, x ∈ Ico (0:ℝ) 1 := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      rw [← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0:ℝ)) (b := 1))]
      exact ae_restrict_mem measurableSet_Ico
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => densLaw f) (i := k)).eventually h2
  have hsub : ({X | ¬ Good f X} : Set (Fin n → ℝ)) ≤ᵐ[GeneralPilot.sampleLaw f n] ⋃ i ∈ used n, E i := by
    filter_upwards [hX] with X hX h
    by_contra hc
    refine h ⟨hX, fun i hi => ?_⟩
    by_contra h3
    exact hc (mem_iUnion₂.mpr ⟨i, hi, h3⟩)
  have h2 : (GeneralPilot.sampleLaw f n).real {X | ¬ Good f X} ≤ (GeneralPilot.sampleLaw f n).real (⋃ i ∈ used n, E i) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine h2.trans ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hE).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((used n).card : ℝ) ≤ 4 * n^2 := by exact_mod_cast used_card hn
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  field_simp; norm_num

/-- The union of two trees is a tree. -/
theorem IsTree.union {S : Finset (ℕ × ℕ)} (hS : IsTree n S) (hT : IsTree n T) : IsTree n (S ∪ T) := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact ⟨(hS i h).1, fun h0 => Finset.mem_union_left _ ((hS i h).2 h0)⟩
  · exact ⟨(hT i h).1, fun h0 => Finset.mem_union_right _ ((hT i h).2 h0)⟩

/-- **On the good event** every best tree loses at most 100 lam times the cost of any tree. -/
theorem good_loss (hn : 0 < n) (hlam : 60000 ≤ lam) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : MemLp f 2 unitVol) (hX : Good f X) {S : Finset (ℕ × ℕ)} (hS : IsTree n S)
    (hT : IsTree n T) (best : score lam (share X) n T ≤ score lam (share X) n S) :
    histLoss f X (leafBins S) ≤ 100 * lam * cost f n T := by
  have hU := hS.union hT
  rw [hS.loss_eq hn hf h1 hX.1]
  refine compare hlam (q := mass f) (fun i hi => ?_) (fun i hi => ?_) best ?_
  · obtain ⟨u0, u1, u2⟩ := (hU i hi).1.used
    have hi' : Inside i := (hU i hi).1.1
    exact good_cell hn (share_nonneg X i) (mass_adds (hf.integrable one_le_two) i hi') (mass_nonneg h0 hi'.low)
      (mass_nonneg h0 hi'.high) (hX.2 i u0) (hX.2 _ u1) (hX.2 _ u2)
  · exact pay_nonneg (mass_nonneg h0 (hU i hi).1.1)
  · have h := hU.bias_nonneg hf h1
    rw [bias, ← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint] at h
    change ∑ i ∈ S \ T, coef f i^2 ≤ _ - ∑ i ∈ T, coef f i^2
    linarith

theorem cost_nonneg (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : MemLp f 2 unitVol)
    (hT : IsTree n T) : 0 ≤ cost f n T :=
  add_nonneg (hT.bias_nonneg hf h1) (Finset.sum_nonneg fun i hi => pay_nonneg (mass_nonneg h0 (hT i hi).1.1))

/-- **The inequality.** The mean loss of the pruned tree, against any tree T. -/
theorem pruned_bound (hn : 0 < n) (hlam : 60000 ≤ lam) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : MemLp f 2 unitVol) :
    Integrable (fun X => histLoss f X (pruned lam X)) (GeneralPilot.sampleLaw f n) ∧
    ∀ T, IsTree n T → ∫ X, histLoss f X (pruned lam X) ∂GeneralPilot.sampleLaw f n ≤
      100 * lam * cost f n T + 32 / n^4 * (1 + ∫ x in (0:ℝ)..1, f x^2) := by
  have hi := hf.integrable one_le_two
  have hP := law_prob h0 h1 hi
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set F := ∫ x in (0:ℝ)..1, f x^2
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have crude (X : Fin n → ℝ) : histLoss f X (pruned lam X) ≤ 2 * n^2 + F :=
    (chosen_tree lam X).loss_crude hn hf h0 X
  have hm : Measurable fun X : Fin n → ℝ => histLoss f X (pruned lam X) :=
    (pruned_rule n lam).measurable_comp (JumpRisk.measurable_histLoss_memLp hf)
  have hint : Integrable (fun X => histLoss f X (pruned lam X)) (GeneralPilot.sampleLaw f n) :=
    Integrable.of_bound hm.aestronglyMeasurable (2 * n^2 + F) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]; exact crude X)
  refine ⟨hint, fun T hT => ?_⟩
  have hc := cost_nonneg h0 h1 hf hT
  have hb : MeasurableSet {X : Fin n → ℝ | ¬ Good f X} := (measurableSet_good f).compl
  have hA : 0 ≤ 100 * lam * cost f n T := mul_nonneg (by linarith) hc
  have pw (X : Fin n → ℝ) : histLoss f X (pruned lam X) ≤
      100 * lam * cost f n T + {X : Fin n → ℝ | ¬ Good f X}.indicator (fun _ => 2 * (n:ℝ)^2 + F) X := by
    by_cases hX : Good f X
    · rw [indicator_of_notMem (by simpa using hX), add_zero]
      exact good_loss hn hlam h0 h1 hf hX (chosen_tree lam X) hT (chosen_best lam X hT)
    · rw [indicator_of_mem (by exact hX)]; linarith [crude X]
  have hI : Integrable ({X : Fin n → ℝ | ¬ Good f X}.indicator fun _ => 2 * (n:ℝ)^2 + F) (GeneralPilot.sampleLaw f n) :=
    (integrable_const _).indicator hb
  refine (integral_mono hint ((integrable_const _).add hI) pw).trans ?_
  have h2 := mul_le_mul_of_nonneg_right (bad_prob hn h0 h1 hi) (show 0 ≤ 2 * (n:ℝ)^2 + F by positivity)
  have e : ∫ X, (100 * lam * cost f n T + {X : Fin n → ℝ | ¬ Good f X}.indicator (fun _ => 2 * (n:ℝ)^2 + F) X)
      ∂GeneralPilot.sampleLaw f n = 100 * lam * cost f n T +
        (GeneralPilot.sampleLaw f n).real {X | ¬ Good f X} * (2 * (n:ℝ)^2 + F) := by
    rw [integral_add (integrable_const _) hI, integral_indicator hb, setIntegral_const]; simp
  refine e.trans_le (add_le_add le_rfl (h2.trans ?_))
  have h3 : 8 / (n:ℝ)^6 * (2 * n^2 + F) = 16 / n^4 + 8 / n^4 * (F / n^2) := by field_simp; ring
  have h4 : F / (n:ℝ)^2 ≤ F := div_le_self hF (by nlinarith)
  have h5 : 0 ≤ 8 / (n:ℝ)^4 := by positivity
  have h6 : 16 / (n:ℝ)^4 = 2 * (8 / n^4) := by ring
  have h7 : 32 / (n:ℝ)^4 = 4 * (8 / n^4) := by ring
  rw [h3, h6, h7]
  nlinarith [mul_le_mul_of_nonneg_left h4 h5, mul_nonneg h5 hF]

end OracleCount.PrunedTree
