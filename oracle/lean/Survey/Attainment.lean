import Survey.Basic
import ClassRule.Basic
import Budget.LimitMeas
import SplineSure.Close
import LinearTime.Theorem

/-! # Matching the oracle from the sample

The main statements of oracle/entries/attainment.md. The rule uses the sample twice. It first estimates
the density. This estimate is called the pilot. Then it takes the histogram that is closest to the pilot.

* `use_twice`: at every sample the loss is close to that of the oracle.
* `attain`: so the rule has the risk of the oracle, for every class of partitions.
* `spline_pilot`: one cross-validated spline is a good pilot for all densities in H¹[0,1].
* `every_class`: a rule from the sample alone, for all densities and for any class.
* `linear_time`: a rule with at most 161 n steps.

`Survey/OneRule.lean` has one rule with these properties at once, its number of bins, and uniformity. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot
variable {n : ℕ} {f g : ℝ → ℝ} {τ : ℝ} {P : Set Bins} {B : Bins}

/-- `B` belongs to the class `P`, and the squared distance from its histogram to `g` is within `τ` of the
least one in the class. -/
def Closest (P : Set Bins) (g : ℝ → ℝ) (X : Sample n) (B : Bins) (τ : ℝ) : Prop :=
  B ∈ P ∧ ∀ D ∈ P, loss g (hist X B) ≤ loss g (hist X D) + τ

/-- An estimate of the density: a function of the sample that is measurable and square integrable. -/
structure IsPilot (q : ∀ n, Sample n → ℝ → ℝ) : Prop where
  measurable : ∀ n, Measurable (Function.uncurry (q n))
  square : ∀ n X, MemLp (q n X) 2 (volume.restrict (Icc 0 1))

theorem isPilot_iff {q : ∀ n, Sample n → ℝ → ℝ} : IsPilot q ↔ ∀ n, L2Pilot (q n) := by
  refine ⟨fun h n => ⟨h.measurable n, fun X => ?_⟩, fun h => ⟨fun n => (h n).meas, fun n X => ?_⟩⟩
  · rw [← unit_eq]; exact h.square n X
  · rw [unit_eq]; exact (h n).memLp X

theorem loss_nonneg (f h : ℝ → ℝ) : 0 ≤ loss f h := sqDist_nonneg h f

theorem best_le (f : ℝ → ℝ) (X : Sample n) (hB : B ∈ P) : best P f X ≤ loss f (hist X B) :=
  ciInf_le (f := fun D : P => loss f (hist X D)) ⟨0, forall_mem_range.mpr fun _ => loss_nonneg _ _⟩
    ⟨B, hB⟩

theorem best_nonneg (P : Set Bins) (f : ℝ → ℝ) (X : Sample n) : 0 ≤ best P f X :=
  Real.iInf_nonneg fun _ => loss_nonneg _ _

/-! ## The comparison -/

/-- **Use the sample twice.** Take the histogram of a class that is closest to `g`, up to `τ`. Then its
distance to `f` is at most that of the oracle of the class, plus twice the distance from `g` to `f`, plus
√τ. This holds at every sample and for every class. Nothing is random here. -/
theorem use_twice (hf : Density f) (hg : MemLp g 2 (volume.restrict (Icc 0 1))) (hτ : 0 ≤ τ)
    {X : Sample n} (h : Closest P g X B τ) :
    √(loss f (hist X B)) ≤ √(best P f X) + 2 * √(loss f g) + √τ := by
  have : Nonempty P := ⟨B, h.1⟩
  rw [unit_eq] at hg
  suffices h2 : √(loss f (hist X B)) - (2 * √(loss f g) + √τ) ≤ √(best P f X) by linarith
  rcases le_or_gt (√(loss f (hist X B)) - (2 * √(loss f g) + √τ)) 0 with h0 | h0
  · exact h0.trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le (le_ciInf fun D => ?_)
  rw [← Real.sq_sqrt (loss_nonneg f (hist X D))]
  refine pow_le_pow_left₀ h0.le ?_ 2
  have h3 : √(loss g (hist X B)) ≤ √(loss g (hist X D)) + √τ := by
    refine (Real.sqrt_le_sqrt (h.2 D D.2)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt (loss_nonneg g (hist X D)), Real.sq_sqrt hτ,
      mul_nonneg (Real.sqrt_nonneg (loss g (hist X D))) (Real.sqrt_nonneg τ)]
  have hm (B : Bins) : MemLp (hist X B) 2 unitVol := by rw [hist_eq]; exact histogram_memLp X B
  have h4 := sqrt_sqDist_tri (hm B) hg (h1_memLp hf.h1)
  have h5 := sqrt_sqDist_tri (hm D) (h1_memLp hf.h1) hg
  rw [sqDist_comm f g] at h5
  change √(sqDist _ _) ≤ √(sqDist _ _) + _ at h3
  change √(sqDist _ _) - (2 * √(sqDist _ _) + _) ≤ √(sqDist _ _)
  linarith

/-- The same for the squares. -/
theorem use_twice_sq (hf : Density f) (hg : MemLp g 2 (volume.restrict (Icc 0 1))) (hτ : 0 ≤ τ)
    {X : Sample n} (h : Closest P g X B τ) {δ : ℝ} (hδ : 0 < δ) :
    loss f (hist X B) ≤ (1 + δ) * best P f X + (1 + 1/δ) * (8 * loss f g + 2 * τ) := by
  have h1 := use_twice hf hg hτ h
  have h2 := Real.sq_sqrt (loss_nonneg f (hist X B))
  have h3 := Real.sq_sqrt (best_nonneg P f X)
  have h4 := Real.sq_sqrt (loss_nonneg f g)
  have h5 := Real.sq_sqrt hτ
  set b := √(best P f X)
  set d := √(loss f g)
  set t := √τ
  have h6 : (b + (2*d + t))^2 ≤ (1 + δ) * b^2 + (1 + 1/δ) * (2*d + t)^2 := by
    have h7 : (1 + δ) * b^2 + (1 + 1/δ) * (2*d + t)^2 - (b + (2*d + t))^2 =
        (δ*b - (2*d + t))^2 / δ := by field_simp; ring
    linarith [div_nonneg (sq_nonneg (δ*b - (2*d + t))) hδ.le]
  have h7 : (2*d + t)^2 ≤ 8 * loss f g + 2 * τ := by nlinarith [sq_nonneg (2*d - t)]
  have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 1 + 1/δ by positivity)
  have h9 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [h2, add_assoc] at h9
  rw [h3] at h6
  linarith

theorem squeeze_excess {m L d t : ℕ → ℝ} {a : ℝ} (hL : ∀ᶠ n in atTop, m n ≤ L n)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, L n ≤ (1 + δ) * m n + (1 + 1/δ) * (8 * d n + 2 * t n))
    (hm : Tendsto m atTop (𝓝 a)) (hd : Tendsto d atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto L atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hL, hm.eventually_const_lt hb] with n h1 h2 using h2.trans_le h1
  · obtain ⟨δ, h1, hδ⟩ : ∃ δ : ℝ, (1 + δ) * a < b ∧ 0 < δ := by
      have h2 : Tendsto (fun δ : ℝ => (1 + δ) * a) (𝓝[>] 0) (𝓝 a) := by
        have : Tendsto (fun δ : ℝ => (1 + δ) * a) (𝓝 0) (𝓝 ((1 + 0) * a)) :=
          (tendsto_const_nhds.add tendsto_id).mul_const a
        rw [add_zero, one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact ((h2.eventually_lt_const hb).and self_mem_nhdsWithin).exists
    have h3 := (hm.const_mul (1 + δ)).add
      (((hd.const_mul 8).add (ht.const_mul 2)).const_mul (1 + 1/δ))
    simp only [mul_zero, add_zero] at h3
    filter_upwards [h δ hδ, h3.eventually_lt_const h1] with n h4 h5 using h4.trans_lt h5

/-- A loss `L` that is at least `m`, and at most `m` up to small terms, has the risk of `m`. -/
theorem risk_squeeze (hf : Density f) {L m d : ∀ n, Sample n → ℝ} {t : ℕ → ℝ} {a : ℝ}
    (h0 : ∀ n X, 0 ≤ L n X) (hlow : ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, m n X ≤ L n X)
    (hup : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n,
      L n X ≤ (1 + δ) * m n X + (1 + 1/δ) * (8 * d n X + 2 * t n))
    (hL : ∀ᶠ n in atTop, AEStronglyMeasurable (L n) (samples f n)) (h : HasRisk f m a) (hr : HasRisk f d 0)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * t n) atTop (𝓝 0)) : HasRisk f L a := by
  have hp (n : ℕ) : IsProbabilityMeasure (samples f n) := by
    rw [samples_eq]; exact sampleLaw_prob hf.h1 n
  have hint (δ : ℝ) : ∀ᶠ n in atTop, Integrable (fun X => (1 + δ) * m n X +
      (1 + 1/δ) * (8 * d n X + 2 * t n)) (samples f n) := by
    filter_upwards [h.1, hr.1] with n h1 h2
    exact (h1.const_mul _).add (((h2.const_mul 8).add (integrable_const _)).const_mul _)
  have hi : ∀ᶠ n in atTop, Integrable (L n) (samples f n) := by
    filter_upwards [hup 1 one_pos, hint 1, hL] with n h1 h2 h3
    exact h2.mono' h3 (h1.mono fun X hX => by rwa [Real.norm_of_nonneg (h0 _ _)])
  refine ⟨hi, squeeze_excess ?_ (fun δ hδ => ?_) h.2 hr.2 ht⟩
  · filter_upwards [hi, h.1, hlow] with n h1 h2 h3
    exact mul_le_mul_of_nonneg_left (integral_mono_ae h2 h1 h3) (by positivity)
  · filter_upwards [hi, h.1, hr.1, hup δ hδ, hint δ] with n h1 h2 h3 h4 h5
    refine (mul_le_mul_of_nonneg_left (integral_mono_ae h1 h5 h4) (by positivity)).trans_eq ?_
    have e1 : ∫ X, (8 * d n X + 2 * t n) ∂samples f n = 8 * ∫ X, d n X ∂samples f n + 2 * t n := by
      rw [integral_add (h3.const_mul 8) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    have e2 : Integrable (fun X => (1 + 1/δ) * (8 * d n X + 2 * t n)) (samples f n) :=
      ((h3.const_mul 8).add (integrable_const _)).const_mul _
    rw [integral_add (h2.const_mul _) e2, integral_const_mul, integral_const_mul, e1]
    ring

/-- **A good pilot gives the risk of the oracle, for every class.** Let the mean squared error of the
pilot be o(n^(-2/3)). Take a class `P n` of partitions for each n, and a rule that picks the histogram of
the class that is closest to the pilot, up to o(n^(-2/3)). If the oracle of the class has the risk
a n^(-2/3), then the rule has it too. For the class of all partitions a = C J(f), by `oracle_loss`. For
l n^(1/3) bins a is given by `bins_limit`, for a menu by `menu_limit`. -/
theorem attain (hf : Density f) {q : ∀ n, Sample n → ℝ → ℝ} (hq : IsPilot q)
    (hr : HasRisk f (fun n X => loss f (q n X)) 0) {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * t n) atTop (𝓝 0)) {P : ℕ → Set Bins}
    {B : ∀ n, Sample n → Bins}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, Closest (P n) (q n X) X (B n X) (t n))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => loss f (hist X (B n X))) (samples f n))
    {a : ℝ} (h : HasRisk f (fun n => best (P n) f) a) :
    HasRisk f (fun n X => loss f (hist X (B n X))) a := by
  exact risk_squeeze hf (fun _ _ => loss_nonneg _ _) (hB.mono fun n hn => hn.mono fun X hX => best_le f X hX.1)
    (fun δ hδ => hB.mono fun n hn => hn.mono fun X hX => use_twice_sq hf (hq.square n X) (ht0 n) hX hδ) hm h hr ht

/-- The same along almost every sequence of observations. -/
theorem attain_ae (hf : Density f) {q : ∀ n, Sample n → ℝ → ℝ} (hq : IsPilot q)
    (hr : HasLoss f (fun n X => loss f (q n X)) 0) {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * t n) atTop (𝓝 0)) {P : ℕ → Set Bins}
    {B : ∀ n, Sample n → Bins}
    (hB : ∀ᵐ ω ∂sequences f, ∀ᶠ n in atTop,
      Closest (P n) (q n (first n ω)) (first n ω) (B n (first n ω)) (t n))
    {a : ℝ} (h : HasLoss f (fun n => best (P n) f) a) :
    HasLoss f (fun n X => loss f (hist X (B n X))) a := by
  filter_upwards [hr, hB, h] with ω h1 h2 h3
  refine squeeze_excess (h2.mono fun n hn => ?_) (fun δ hδ => h2.mono fun n hn => ?_) h3 h1 ht
  · exact mul_le_mul_of_nonneg_left (best_le f _ hn.1) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (use_twice_sq hf (hq.square n _) (ht0 n) hn hδ)
      (by positivity)).trans_eq ?_
    ring

/-! ## The pilot -/

/-- The cross-validated spline. The candidates are the projections of the sample onto the continuous
functions that are linear on each of 1, 2, 4, …, 2^k equal cells, with 2^k ≤ n^(1/3). The one with the
least score ∫ g² - 2/(n(n-1)) ∑_{i≠j} K(X_i, X_j) is chosen, where K is the kernel of the projection. -/
def spline : ∀ n, Sample n → ℝ → ℝ := LinearTime.pilot

theorem spline_isPilot : IsPilot spline :=
  isPilot_iff.mpr (LinearTime.risk line_density.h1).l2

/-- **One pilot for all densities.** The cross-validated spline depends on the sample alone. Its squared
error is o(n^(-2/3)) for every density in H¹[0,1], in mean and along almost every sequence. -/
theorem spline_pilot (hf : Density f) : HasRisk f (fun n X => loss f (spline n X)) 0 ∧
    HasLoss f (fun n X => loss f (spline n X)) 0 := by
  have h := LinearTime.risk hf.h1
  refine ⟨hasRisk_iff.mpr ⟨h.int, h.lim⟩, ?_⟩
  rw [HasLoss, sequences_eq]
  exact SplineSure.cvSpline_close_ae hf.h1 LinearTime.select_meas LinearTime.select_min

/-! ## Rules -/

/-- The tolerance n^(-3) of the rules below. -/
theorem tolerance : (∀ n : ℕ, (0:ℝ) ≤ (n:ℝ)^(-3:ℝ)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(-3:ℝ)) atTop (𝓝 0) := by
  refine ⟨fun n => by positivity, ?_⟩
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 7/3 by norm_num)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, ← Real.rpow_add hn']
  norm_num

theorem IsRule.measurable (hf : Density f) {B : ∀ n, Sample n → Bins} (hB : IsRule B) (n : ℕ) :
    Measurable fun X => loss f (hist X (B n X)) := by
  simp only [loss_hist]
  exact ((isRule_iff.mp hB).2 n).measurable_comp
    (measurable_histLoss_fixed (ClassRule.h1_cont hf.h1))

/-- A class of partitions that a computed rule can search: some countable part of it comes as close to
every continuous function as the whole class. -/
def Searchable (P : Set Bins) : Prop := P ⊆ partitions ∧ ∃ Q ⊆ P, Q.Countable ∧ Q.Nonempty ∧
  ∀ g : ℝ → ℝ, Continuous g → ∀ n : ℕ, 0 < n → ∀ (X : Sample n), ∀ D ∈ P, ∀ e : ℝ, 0 < e →
    ∃ D' ∈ Q, loss g (hist X D') ≤ loss g (hist X D) + e

/-- Every countable class can be searched. -/
theorem searchable_countable (h : P ⊆ partitions) (h1 : P.Countable) (h2 : P.Nonempty) :
    Searchable P :=
  ⟨h, P, subset_rfl, h1, h2, fun _ _ _ _ _ D hD _ he => ⟨D, hD, by linarith⟩⟩

/-- The partitions with at most K ≥ 1 bins can be searched. -/
theorem searchable_atMost {K : ℕ} (hK : 0 < K) : Searchable (atMost K) := by
  refine ⟨fun B hB => hB.1, atMost K ∩ Threshold.pinRatBins 0 1, inter_subset_left,
    (Threshold.pinRatBins_countable 0 1).mono inter_subset_right, ?_, fun g hg n hn X D hD e he => ?_⟩
  · obtain ⟨Q, h1, ⟨h2, h3⟩, -⟩ := (Budget.budget_lt continuous_const one_pos hK (fun _ => 0)
      (f := fun _ => 0)).mp (lt_add_one _)
    exact ⟨Q, ⟨isPartition_iff.mpr h2, h3⟩, h1⟩
  · obtain ⟨Q, h1, ⟨h2, h3⟩, h4⟩ := (Budget.budget_lt hg hn hK X).mp
      ((Budget.budgetLoss_le g X (isPartition_iff.mp hD.1) hD.2).trans_lt (lt_add_of_pos_right _ he))
    refine ⟨Q, ⟨⟨isPartition_iff.mpr h2, h3⟩, h1⟩, ?_⟩
    rw [loss_hist, loss_hist]
    exact h4.le

/-- The class of all partitions can be searched. -/
theorem searchable_all : Searchable partitions := by
  have h (K : ℕ) := (searchable_atMost K.succ_pos).2
  choose Q h1 h2 h3 h4 using h
  refine ⟨subset_rfl, ⋃ K, Q K, iUnion_subset fun K B hB => (h1 K hB).1, countable_iUnion h2,
    (h3 0).mono (subset_iUnion Q 0), fun g hg n hn X D hD e he => ?_⟩
  obtain ⟨D', h5, h6⟩ := h4 D.card g hg n hn X D ⟨hD, Nat.le_succ _⟩ e he
  exact ⟨D', mem_iUnion.mpr ⟨_, h5⟩, h6⟩

/-- For each n and each such class there is a closest histogram that is a measurable function of the
sample. -/
theorem exists_closest {P : Set Bins} (hP : Searchable P) (n : ℕ) :
    ∃ B : Sample n → Bins, (∀ X, IsPartition (B X)) ∧ (range B).Countable ∧
      (∀ b, MeasurableSet {X | B X = b}) ∧
      (0 < n → ∀ X, Closest P (spline n X) X (B X) ((n:ℝ)^(-3:ℝ))) := by
  have hq := isPilot_iff.mp spline_isPilot n
  obtain ⟨h1, Q, hQ, h3, h2, h4⟩ := hP
  have ht (hn : 0 < n) : (0:ℝ) < (n:ℝ)^(-3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have := h3.to_subtype
  have := h2.to_subtype
  let t : ℝ := if n = 0 then 1 else (n:ℝ)^(-3:ℝ)
  have ht0 : 0 < t := by
    by_cases hn : n = 0
    · simp [t, hn]
    · simpa [t, hn] using ht (Nat.pos_of_ne_zero hn)
  obtain ⟨R, hR, hN⟩ := ClassRule.exists_near (fun i : Q => (i : Bins)) hq (half_pos ht0)
  refine ⟨fun X => R X, fun X => h1 (hQ (R X).2), h3.mono (range_subset_iff.mpr fun X => (R X).2),
    fun b => ?_, fun hn X => ⟨hQ (R X).2, fun D hD => ?_⟩⟩
  · by_cases hb : b ∈ Q
    · convert hR ⟨b, hb⟩ using 3
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · convert MeasurableSet.empty using 1
      exact eq_empty_of_forall_notMem fun X hX => hb (hX ▸ (R X).2)
  · obtain ⟨D', h5, h6⟩ := h4 _ (LinearTime.pilot_cont X) n hn X D hD _ (half_pos ht0)
    have h7 := hN X ⟨D', h5⟩
    rw [← loss_hist, ← loss_hist] at h7
    have h8 : t = (n:ℝ)^(-3:ℝ) := ite_eq_right hn.ne'
    change loss (spline n X) _ ≤ loss (spline n X) _ + _ at h7
    change loss (spline n X) _ ≤ loss (spline n X) _ + _ at h6
    linarith

/-- For large n the root mean of the loss L is at most that of M, plus twice the root risk of the spline, plus
n^(-3/2). Both means exist. The last two terms do not depend on L and M, and they are o(n^(-1/3)) by
`spline_pilot`. -/
def RootClose (f : ℝ → ℝ) (L M : ∀ n, Sample n → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Integrable (M n) (samples f n) ∧ Integrable (L n) (samples f n) ∧
    √(∫ X, L n X ∂samples f n) ≤
      √(∫ X, M n X ∂samples f n) + 2 * √(∫ X, loss f (spline n X) ∂samples f n) + (n:ℝ)^(-(3/2):ℝ)

/-- The least loss of such a class has a finite mean. -/
theorem Searchable.integrable (hP : Searchable P) (hf : Density f) (hn : 0 < n) :
    Integrable (best P f) (samples f n) := by
  obtain ⟨h1, Q, hQ, h2, h3, h4⟩ := hP
  have := h2.to_subtype
  have := h3.to_subtype
  have hF (B : Q) : FreePartition B.1 := isPartition_iff.mp (h1 (hQ B.2))
  have e : best (n := n) P f = ClassRule.classOracle (fun B : Q => B.1) f := by
    have hc : Continuous (ext f) := hf.h1.dens.cont
    have he (X : Sample n) (B : Bins) : loss (ext f) (hist X B) = loss f (hist X B) := by
      rw [loss_hist, loss_hist, histLoss_ext]
    funext X
    have : Nonempty P := (h3.mono hQ).to_subtype
    refine le_antisymm (le_ciInf fun B => ?_) (le_ciInf fun D => le_of_forall_pos_le_add fun e he0 => ?_)
    · rw [← loss_hist]; exact best_le f X (hQ B.2)
    · obtain ⟨D', h5, h6⟩ := h4 _ hc n hn X D D.2 e he0
      rw [he, he] at h6
      refine (ClassRule.classOracle_le _ f X ⟨D', h5⟩).trans ?_
      rwa [← loss_hist]
  rw [samples_eq, e]
  exact ClassRule.classOracle_integrable hF hf.h1 hn

/-- A root mean is a norm. -/
theorem eLpNorm_root {μ : Measure (Sample n)} {L : Sample n → ℝ} (h : Integrable L μ) (h0 : ∀ X, 0 ≤ L X) :
    eLpNorm (fun X => √(L X)) 2 μ = ENNReal.ofReal √(∫ X, L X ∂μ) := by
  have h1 : eLpNorm (fun X => √(L X)) 2 μ ^ 2 = ENNReal.ofReal √(∫ X, L X ∂μ) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg h0),
      ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ h0)]
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := fun X => √(L X)) (μ := μ) (p := 2) two_ne_zero
      (Real.continuous_sqrt.comp_aestronglyMeasurable h.1)
    norm_num at h2
    rw [h2]
    refine lintegral_congr fun X => ?_
    rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (h0 X)]
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h1

/-- `use_twice` in mean. -/
theorem root_risk (hf : Density f) (hn : 0 < n) {q : Sample n → ℝ → ℝ}
    (hq : ∀ X, MemLp (q X) 2 (volume.restrict (Icc 0 1))) {B : Sample n → Bins}
    (hB : ∀ X, Closest P (q X) X (B X) ((n:ℝ)^(-3:ℝ))) (ho : Integrable (best P f) (samples f n))
    (hm : AEStronglyMeasurable (fun X => loss f (hist X (B X))) (samples f n))
    (hs : Integrable (fun X => loss f (q X)) (samples f n)) :
    Integrable (fun X => loss f (hist X (B X))) (samples f n) ∧
      √(∫ X, loss f (hist X (B X)) ∂samples f n) ≤
        √(∫ X, best P f X ∂samples f n) + 2 * √(∫ X, loss f (q X) ∂samples f n) + (n:ℝ)^(-(3/2):ℝ) := by
  have hp : IsProbabilityMeasure (samples f n) := by rw [samples_eq]; exact sampleLaw_prob hf.h1 n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hτ : (0:ℝ) ≤ (n:ℝ)^(-3:ℝ) := by positivity
  have ht : √((n:ℝ)^(-3:ℝ)) = (n:ℝ)^(-(3/2):ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]; norm_num
  have hi : Integrable (fun X => loss f (hist X (B X))) (samples f n) := by
    refine ((ho.const_mul (1+1)).add (((hs.const_mul 8).add
      (integrable_const (2 * (n:ℝ)^(-3:ℝ)))).const_mul (1 + 1/1))).mono' hm (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (loss_nonneg _ _)]
    exact use_twice_sq hf (hq X) hτ (hB X) one_pos
  refine ⟨hi, ?_⟩
  have hms {L : Sample n → ℝ} (h : Integrable L (samples f n)) :
      AEStronglyMeasurable (fun X => √(L X)) (samples f n) := Real.continuous_sqrt.comp_aestronglyMeasurable h.1
  have h1 : eLpNorm (fun X => √(loss f (hist X (B X)))) 2 (samples f n) ≤
      eLpNorm (fun X => √(best P f X)) 2 (samples f n) + (eLpNorm (fun X => √(loss f (q X))) 2 (samples f n) +
        eLpNorm (fun X => √(loss f (q X))) 2 (samples f n)) +
        eLpNorm (fun _ => (n:ℝ)^(-(3/2):ℝ)) 2 (samples f n) := by
    refine (eLpNorm_mono_ae (g := fun X => √(best P f X) + (√(loss f (q X)) + √(loss f (q X))) +
      (n:ℝ)^(-(3/2):ℝ)) (hms hi) (ae_of_all _ fun X => ?_)).trans ?_
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity), ← ht, ← two_mul]
      exact use_twice hf (hq X) hτ (hB X)
    · refine (eLpNorm_add_le one_le_two).trans (add_le_add_left ?_ _)
      refine (eLpNorm_add_le one_le_two).trans (add_le_add_right ?_ _)
      exact eLpNorm_add_le one_le_two
  rw [eLpNorm_root hi fun _ => loss_nonneg _ _, eLpNorm_root ho (best_nonneg P f),
    eLpNorm_root hs fun _ => loss_nonneg _ _, eLpNorm_const _ two_ne_zero (NeZero.ne _), measure_univ,
    ENNReal.one_rpow, mul_one, Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- **One rule for all densities, in every class.** Let `P n` be the class of all partitions, the
class with at most K(n) ≥ 1 bins, or any nonempty countable class. Some rule computed from the sample alone has the following property for every density f
in H¹[0,1]. The rule picks the histogram of the class that is closest to the spline, up to n^(-3).

1. The root risk is that of the oracle of the class, up to an error o(n^(-1/3)) that does not depend on the class. No
   limit is assumed. This is `RootClose`.
2. If the oracle of the class has the risk a n^(-2/3), then the rule has it too. The same holds for the loss along
   almost every sequence. -/
theorem every_class {P : ℕ → Set Bins}
    (hP : ∀ n, Searchable (P n)) :
    ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
      (∀ n, 0 < n → ∀ X, Closest (P n) (spline n X) X (B n X) ((n:ℝ)^(-3:ℝ))) ∧
      ∀ f, Density f → RootClose f (fun n X => loss f (hist X (B n X))) (fun n => best (P n) f) ∧
      ∀ a, (HasRisk f (fun n => best (P n) f) a → HasRisk f (fun n X => loss f (hist X (B n X))) a) ∧
        (HasLoss f (fun n => best (P n) f) a → HasLoss f (fun n X => loss f (hist X (B n X))) a) := by
  choose B h1 h2 h3 h4 using fun n => exists_closest (hP n) n
  have hB : IsRule B := ⟨h1, h2, h3⟩
  refine ⟨B, hB, h4, fun f hf => ⟨?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · filter_upwards [eventually_gt_atTop 0, (spline_pilot hf).1.1] with n hn hs
    have ho := (hP n).integrable hf hn
    refine ⟨ho, root_risk hf hn (spline_isPilot.square n) (h4 n hn) ho (hB.measurable hf n).aestronglyMeasurable hs⟩
  · exact attain hf spline_isPilot (spline_pilot hf).1 tolerance.1 tolerance.2
      ((eventually_gt_atTop 0).mono fun n hn => ae_of_all _ (h4 n hn))
      (.of_forall fun n => (hB.measurable hf n).aestronglyMeasurable) h
  · exact attain_ae hf spline_isPilot (spline_pilot hf).2 tolerance.1 tolerance.2
      (ae_of_all _ fun ω => (eventually_gt_atTop 0).mono fun n hn => h4 n hn _) h

/-- **Linear time.** The program `LinearTime.run` returns a partition and the number of steps it made:
updates, table entries, kernel queries and comparisons. Which steps count is fixed by the
program. It makes at most 161 n steps for n ≥ 1. For a sample in
[0,1] it returns the histogram closest to the spline on a regular grid. It has the risk of the oracle
among all partitions, for every density in H¹[0,1]. -/
theorem linear_time :
    (∀ n, 1 ≤ n → ∀ X : Sample n, (LinearTime.run n X).2 ≤ 161*n) ∧
    (∀ n, ∀ X : Sample n, (∀ i, X i ∈ Icc (0:ℝ) 1) →
      Closest (edgesIn {x | ∃ i ≤ LinearTime.cells n, x = (i:ℝ) / LinearTime.cells n})
        (spline n X) X (LinearTime.run n X).1 0) ∧
    ∀ f, Density f → HasRisk f (fun n X => loss f (hist X (LinearTime.run n X).1)) (C * J f) := by
  obtain ⟨h1, h2, h3⟩ := LinearTime.linear_time_sharp
  refine ⟨h1, fun n X hX => ?_, fun f hf => ?_⟩
  · obtain ⟨⟨h4, h5⟩, -⟩ := h2 n X hX
    refine ⟨partitionOn_iff.mp h4, fun D hD => ?_⟩
    rw [loss_hist, loss_hist, add_zero]
    exact h5 D (partitionOn_iff.mpr hD)
  · obtain ⟨h4, h5, -⟩ := h3 f hf.h1
    rw [hasRisk_iff]
    simp only [loss_hist]
    exact ⟨h4, h5⟩

end Survey
