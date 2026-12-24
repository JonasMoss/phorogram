module
public import GeneralPilot
public import SharpRisk.Main
public import Information.Achieve
public import HaarRisk.RootMean
import Information.Positive
import SharpRisk.Scales
import H1Counts.Counts
import Mathlib.Tactic

/-! # The best histogram in a class of partitions, chosen from the sample

P is a countable family of partitions of [0,1]. The oracle of the class knows the density and
takes the best member for the sample. A rule that knows only an estimate g of the density takes a
member whose histogram is closest to g. The rule pays at most twice the root risk of g, whatever
the class is. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.ClassRule
open GeneralPilot SharpRisk Information HaarRisk

variable {ι : Type*} {P : ι → Bins} {f : ℝ → ℝ} {n : ℕ} {τ : ℝ}

/-- The least loss in the class P at this sample. -/
def classOracle (P : ι → Bins) (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := ⨅ i, histLoss f X (P i)

/-- i is within τ of the member of the class whose histogram is closest to g. -/
def Near (P : ι → Bins) (g : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) (i : ι) : Prop :=
  ∀ j, histLoss g X (P i) ≤ histLoss g X (P j) + τ

theorem classOracle_le (P : ι → Bins) (f : ℝ → ℝ) (X : Fin n → ℝ) (i : ι) :
    classOracle P f X ≤ histLoss f X (P i) :=
  ciInf_le ⟨0,forall_mem_range.mpr fun _ => histLoss_nonneg _ _ _⟩ i

theorem classOracle_nonneg (P : ι → Bins) (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ classOracle P f X :=
  Real.iInf_nonneg fun _ => histLoss_nonneg _ _ _

/-- At every sample the chosen histogram is almost as good as the oracle of the class. -/
theorem Near.attain {g : ℝ → ℝ} {X : Fin n → ℝ} {i : ι} (h : Near P g X τ i) (hτ : 0 ≤ τ)
    (hf : MemLp f 2 unitVol) (hg : MemLp g 2 unitVol) :
    √(histLoss f X (P i)) ≤ √(classOracle P f X) + 2 * √(pilotErr g f τ) := by
  have : Nonempty ι := ⟨i⟩
  have h1 : 2 * √(sqDist g f) + √τ ≤ 2 * √(pilotErr g f τ) := by
    have h2 := Real.sq_sqrt (sqDist_nonneg g f)
    have h3 := Real.sq_sqrt hτ
    have : √(sqDist g f) + √τ / 2 ≤ √(pilotErr g f τ) := by
      refine Real.le_sqrt_of_sq_le ?_
      unfold pilotErr
      nlinarith [sq_nonneg (√(sqDist g f) - √τ / 2)]
    linarith
  suffices h2 : √(histLoss f X (P i)) - (2 * √(sqDist g f) + √τ) ≤ √(classOracle P f X) by
    linarith
  rcases le_or_gt (√(histLoss f X (P i)) - (2 * √(sqDist g f) + √τ)) 0 with h0 | h0
  · exact h0.trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le (le_ciInf fun j => ?_)
  rw [← Real.sq_sqrt (histLoss_nonneg f X (P j))]
  refine pow_le_pow_left₀ h0.le ?_ 2
  have h3 : √(histLoss g X (P i)) ≤ √(histLoss g X (P j)) + √τ := by
    refine (Real.sqrt_le_sqrt (h j)).trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    nlinarith [Real.sq_sqrt (histLoss_nonneg g X (P j)),Real.sq_sqrt hτ,
      mul_nonneg (Real.sqrt_nonneg (histLoss g X (P j))) (Real.sqrt_nonneg τ)]
  simp only [histLoss_eq_sqDist] at h3 ⊢
  have h4 := sqrt_sqDist_tri (histogram_memLp X (P i)) hg hf
  have h5 := sqrt_sqDist_tri (histogram_memLp X (P j)) hf hg
  rw [sqDist_comm f g] at h5
  linarith

theorem h1_cont (h : H1Density f) : ContinuousOn f (Icc 0 1) := by
  have := h.ac.continuousOn
  rwa [uIcc_of_le zero_le_one] at this

theorem histLoss_integrable (h : H1Density f) (hn : 0 < n) {B : Bins} (hB : FreePartition B) :
    Integrable (fun X : Fin n → ℝ => histLoss f X B) (sampleLaw f n) := by
  have h1 : (fun X : Fin n → ℝ => histLoss f X B) =
      fun X => ∑ e ∈ B, binLossOf (ext f) X e.1 e.2 := by
    funext X
    rw [← histLoss_ext,PartitionOn.histLoss_cont hB X h.dens.cont,lossOf]
  rw [h1,sampleLaw,← h.law_ext]
  refine integrable_finsetSum _ fun e he => ?_
  obtain ⟨hl,hw,hr⟩ := hB.proper e he
  exact integrable_binLossOf h.dens hn hl hw hr

theorem classOracle_measurable [Countable ι] (P : ι → Bins) (h : H1Density f) (n : ℕ) :
    Measurable fun X : Fin n → ℝ => classOracle P f X :=
  Measurable.iInf fun i => measurable_histLoss_fixed (h1_cont h) (P i)

theorem classOracle_integrable [Countable ι] [Nonempty ι] (hP : ∀ i, FreePartition (P i))
    (h : H1Density f) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => classOracle P f X) (sampleLaw f n) :=
  (histLoss_integrable h hn (hP (Classical.arbitrary ι))).mono'
    (classOracle_measurable P h n).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (classOracle_nonneg _ _ _)]
      exact classOracle_le _ _ _ _)

/-- The loss of a measurable choice from the class is measurable. -/
theorem rule_measurable [Countable ι] (h : H1Density f) {R : (Fin n → ℝ) → ι}
    (hR : ∀ i, MeasurableSet {X | R X = i}) : Measurable fun X => histLoss f X (P (R X)) := by
  intro s hs
  have e : (fun X => histLoss f X (P (R X))) ⁻¹' s =
      ⋃ i, {X | R X = i} ∩ (fun X => histLoss f X (P i)) ⁻¹' s := by
    ext X; simp
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    (hR i).inter (measurable_histLoss_fixed (h1_cont h) (P i) hs)

/-- **One inequality for all classes.** At every sample size the root risk of the rule exceeds
that of the oracle of the class by at most twice the root risk of the estimate. The estimate may
use the same sample. -/
theorem class_risk [Countable ι] [Nonempty ι] (hP : ∀ i, FreePartition (P i)) (h : H1Density f)
    (hn : 0 < n) {g : (Fin n → ℝ) → ℝ → ℝ} (hg : L2Pilot g)
    (hi : Integrable (fun X => sqDist (g X) f) (sampleLaw f n)) (hτ : 0 ≤ τ)
    {R : (Fin n → ℝ) → ι} (hR : ∀ i, MeasurableSet {X | R X = i})
    (hN : ∀ X, Near P (g X) X τ (R X)) :
    Integrable (fun X => histLoss f X (P (R X))) (sampleLaw f n) ∧
      ∫ X, classOracle P f X ∂sampleLaw f n ≤ ∫ X, histLoss f X (P (R X)) ∂sampleLaw f n ∧
      √(∫ X, histLoss f X (P (R X)) ∂sampleLaw f n) ≤
        √(∫ X, classOracle P f X ∂sampleLaw f n) +
          2 * √(∫ X, pilotErr (g X) f τ ∂sampleLaw f n) := by
  have := sampleLaw_prob h n
  have hm := rule_measurable (P := P) h hR
  have ho := classOracle_measurable P h n
  have hoi := classOracle_integrable hP h hn
  have hpi : Integrable (fun X => pilotErr (g X) f τ) (sampleLaw f n) :=
    (hi.const_mul 2).add (integrable_const _)
  have hle (X) : (√(histLoss f X (P (R X))) - √(classOracle P f X))^2 ≤
      4 * pilotErr (g X) f τ := by
    have h1 := (hN X).attain hτ (h1_memLp h) (hg.memLp X)
    have h2 := Real.sqrt_le_sqrt (classOracle_le P f X (R X))
    have h3 := Real.sq_sqrt (pilotErr_nonneg (g X) f hτ)
    nlinarith [Real.sqrt_nonneg (pilotErr (g X) f τ)]
  have he : Integrable (fun X => (√(histLoss f X (P (R X))) - √(classOracle P f X))^2)
      (sampleLaw f n) :=
    (hpi.const_mul 4).mono' ((hm.sqrt.sub ho.sqrt).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X)
  obtain ⟨h1,h2⟩ := root_mean hm ho (fun X => histLoss_nonneg _ _ _)
    (fun X => classOracle_nonneg _ _ _) hoi he
  refine ⟨h1,integral_mono hoi h1 fun X => classOracle_le _ _ _ _,?_⟩
  have h3 : √(∫ X, (√(histLoss f X (P (R X))) - √(classOracle P f X))^2 ∂sampleLaw f n) ≤
      2 * √(∫ X, pilotErr (g X) f τ ∂sampleLaw f n) := by
    refine (Real.sqrt_le_sqrt (integral_mono he (hpi.const_mul 4) hle)).trans_eq ?_
    rw [integral_const_mul,Real.sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,
      Real.sqrt_sq zero_le_two]
  linarith [(abs_le.mp h2).2]

/-- A measurable rule exists for every countable class. It depends on the estimate only. -/
theorem exists_near [Countable ι] [Nonempty ι] (P : ι → Bins) {g : (Fin n → ℝ) → ℝ → ℝ}
    (hg : L2Pilot g) (hτ : 0 < τ) :
    ∃ R : (Fin n → ℝ) → ι, (∀ i, MeasurableSet {X | R X = i}) ∧
      ∀ X, Near P (g X) X τ (R X) := by
  classical
  obtain ⟨u,hu⟩ := exists_surjective_nat ι
  have hex (X : Fin n → ℝ) : ∃ k, histLoss (g X) X (P (u k)) < classOracle P (g X) X + τ := by
    obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (classOracle P (g X) X) hτ)
    obtain ⟨k,rfl⟩ := hu i
    exact ⟨k,hi⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (measurable_histLoss hg.meas _)
      ((Measurable.iInf fun i => measurable_histLoss hg.meas (P i)).add_const τ)
  refine ⟨fun X => u (Nat.find (hex X)),
    fun i => hN (MeasurableSet.of_discrete (s := {k | u k = i})),fun X j => ?_⟩
  exact (Nat.find_spec (hex X)).le.trans (add_le_add (classOracle_le _ _ _ _) le_rfl)

/-! ### Large samples -/

variable {κ : ℕ → Type*} [∀ n, Countable (κ n)] [∀ n, Nonempty (κ n)] {Q : ∀ n, κ n → Bins}
  {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {t : ℕ → ℝ} {R : ∀ n : ℕ, (Fin n → ℝ) → κ n}

/-- The scaled mean loss of a rule with values in the classes Q n. -/
def ruleRisk (Q : ∀ n, κ n → Bins) (R : ∀ n : ℕ, (Fin n → ℝ) → κ n) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (Q n (R n X)) ∂sampleLaw f n

/-- The scaled mean loss of the oracle of the class Q n. -/
def classRisk (Q : ∀ n, κ n → Bins) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * ∫ X, classOracle (Q n) f X ∂sampleLaw f n

omit [∀ n, Countable (κ n)] [∀ n, Nonempty (κ n)] in
theorem classRisk_nonneg (Q : ∀ n, κ n → Bins) (f : ℝ → ℝ) (n : ℕ) : 0 ≤ classRisk Q f n :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => classOracle_nonneg _ _ _)

/-- **The rule loses nothing to first order, uniformly over all classes.** The error depends on
the estimate only. The classes may change with n in any way. -/
theorem class_sharp (h : H1Density f) (hg : PilotRisk f g) (h0 : ∀ n, 0 ≤ t n)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * t n) atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ (κ : ℕ → Type) [∀ n, Countable (κ n)]
      [∀ n, Nonempty (κ n)] (Q : ∀ n, κ n → Bins) (R : ∀ n : ℕ, (Fin n → ℝ) → κ n),
      (∀ n i, FreePartition (Q n i)) → (∀ n i, MeasurableSet {X | R n X = i}) →
      (∀ n X, Near (Q n) (g n X) X (t n) (R n X)) →
      ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (Q n (R n X))) (sampleLaw f n) ∧
        classRisk Q f n ≤ ruleRisk Q R f n ∧
        √(ruleRisk Q R f n) ≤ √(classRisk Q f n) + e n := by
  obtain ⟨-,hl⟩ := pilotErr_lim h hg ht
  refine ⟨fun n => 2 * √((n:ℝ)^(2/3:ℝ) * ∫ X, pilotErr (g n X) f (t n) ∂sampleLaw f n),?_,?_⟩
  · simpa using hl.sqrt.const_mul 2
  intro κ _ _ Q R hQ hR hN
  filter_upwards [hg.int,eventually_gt_atTop 0] with n hi hn
  obtain ⟨h1,h2,h3⟩ := class_risk (hQ n) h hn (hg.l2 n) hi (h0 n) (hR n) (hN n)
  have hs : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by positivity
  refine ⟨h1,mul_le_mul_of_nonneg_left h2 hs,?_⟩
  simp only [ruleRisk,classRisk,Real.sqrt_mul hs]
  have := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg ((n:ℝ)^(2/3:ℝ)))
  linarith

/-- From root risks to risks, when the oracle of the class has the usual rate. -/
theorem excess_tendsto {a b e : ℕ → ℝ} {K : ℝ} (ha : ∀ n, 0 ≤ a n) (he : Tendsto e atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, a n ≤ K) (h : ∀ᶠ n in atTop, a n ≤ b n ∧ √(b n) ≤ √(a n) + e n) :
    Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 2*√K*|e n| + e n^2) atTop (𝓝 0) := by
    simpa using (he.abs.const_mul (2*√K)).add (he.pow 2)
  refine squeeze_zero' (h.mono fun n hn => sub_nonneg.mpr hn.1) ?_ h1
  filter_upwards [hK,h] with n h2 ⟨h3,h4⟩
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rw [Real.sq_sqrt ((ha n).trans h3),add_sq,Real.sq_sqrt (ha n)] at h5
  have h6 : √(a n) * e n ≤ √K * |e n| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (abs_nonneg _))
  linarith

/-- For a density that is not uniform the ratio of the two risks tends to one. -/
theorem class_ratio (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : ∀ n i, FreePartition (Q n i)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, classRisk Q f n ≤ ruleRisk Q R f n ∧
      √(ruleRisk Q R f n) ≤ √(classRisk Q f n) + e n) :
    Tendsto (fun n => ruleRisk Q R f n / classRisk Q f n) atTop (𝓝 1) := by
  let ℓ := sharpC * J f
  have hℓ : 0 < ℓ := mul_pos sharpC_pos (J_pos h hne)
  have hlow : ∀ᶠ n in atTop, ℓ/2 ≤ classRisk Q f n := by
    filter_upwards [(oracle_tendsto h).eventually (lt_mem_nhds (half_lt_self hℓ)),
      eventually_gt_atTop 0] with n h1 hn
    refine h1.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono ((oracle_risk h).choose_spec.2 n hn).1
      (classOracle_integrable (hQ n) h hn) fun X => le_ciInf fun i => oracleLoss_le f X (hQ n i)
  have hu : Tendsto (fun n => (1 + |e n|/√(ℓ/2))^2) atTop (𝓝 1) := by
    simpa using ((he.abs.div_const (√(ℓ/2))).const_add 1).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hlow,hr] with n h1 h2
    exact (one_le_div ((half_pos hℓ).trans_le h1)).mpr h2.1
  · filter_upwards [hlow,hr] with n h1 h2
    have ha := (half_pos hℓ).trans_le h1
    have hs := Real.sqrt_pos.mpr ha
    have hc := Real.sqrt_pos.mpr (half_pos hℓ)
    have h3 : √(ruleRisk Q R f n) ≤ √(classRisk Q f n) * (1 + |e n|/√(ℓ/2)) := by
      have h4 : |e n| ≤ √(classRisk Q f n) * (|e n|/√(ℓ/2)) := by
        rw [mul_div_assoc',le_div_iff₀ hc,mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (abs_nonneg _)
      linarith [h2.2,le_abs_self (e n)]
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt (ha.le.trans h2.1)] at h5
    rwa [div_le_iff₀' ha]

end OracleCount.ClassRule
