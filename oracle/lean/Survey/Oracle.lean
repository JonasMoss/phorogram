import Survey.Basic
import AlmostSure.OracleLoss
import BrownianC.Main
import BrownianRange.Main
import FixedPlaces.Main
import BiasShare.Main
import ClassRule.Basic

/-! # The best histogram for the sample

The statements of oracle/entries/oracle-loss.md about the least loss. For the number of bins and for
lists of allowed edges see `Survey.Edges`, for the line and for jumps see `Survey.Domains`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Survey
variable {f : ℝ → ℝ}

/-- **The least loss.** Let `f` be a density in H¹[0,1]. The loss of the oracle is
C n^(-2/3) ∫ (f|f'|)^(2/3) to first order, in mean and along almost every sequence of observations. The
constant C > 0 is the same for all densities. -/
theorem oracle_loss (hf : Density f) :
    HasRisk f (fun _ => oracle f) (C * J f) ∧ HasLoss f (fun _ => oracle f) (C * J f) := by
  obtain ⟨_, -, h⟩ := OracleCount.GeneralPilot.oracle_risk hf.h1
  refine ⟨hasRisk_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h n hn).1.congr (ae_of_all _ fun X => (oracle_eq f X).symm)
  · simp only [oracle_eq]
    exact OracleCount.SharpRisk.oracle_tendsto hf.h1
  · rw [HasLoss, sequences_eq]
    simp only [oracle_eq]
    exact OracleCount.AlmostSure.oracle_loss_ae hf.h1

/-- **What C is.** Let W be a Brownian motion. Cut [0,T) into bins, where a bin of length ℓ costs
ℓ³/12 + (ΔW)²/ℓ and ΔW is the increment of W over the bin. Choose the bins after seeing W. The least
cost per unit of length has mean C in the limit T → ∞. In numbers 0.11826 < C < 0.32509. -/
theorem constant :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
      Tendsto (fun T : ℝ => (∫ ω, ⨅ B : {B : Bins // Cuts 0 T B}, ∑ e ∈ B.1,
        ((e.2 - e.1)^3 / 12 + (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1)) ∂P) / T)
        atTop (𝓝 C)) ∧
    0.11826 < C ∧ C < 0.32509 := by
  refine ⟨fun Ω _ P W h => ?_, OracleCount.BrownianRange.sharpC_between⟩
  refine (OracleCount.BrownianC.sharpC_brownian h).congr fun T => ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => 
    (iInf_class (fun _ => cuts_iff) fun B => ∑ e ∈ B, ((e.2 - e.1)^3 / 12 +
      (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1))).symm)

/-- (3/4)^(2/3), about 0.8255, is the constant of the best partition fixed before the data. -/
theorem fixed_constant : (3/(2*(6:ℝ)^(1/3:ℝ))) = (3/4:ℝ)^(2/3:ℝ) := by
  have h6 : (0:ℝ) < (6:ℝ)^(1/3:ℝ) := by positivity
  have h1 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : ((3/4:ℝ)^(2/3:ℝ))^3 = 9/16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine (pow_left_inj₀ (by positivity) (by positivity) (three_ne_zero)).mp ?_
  rw [h2, div_pow, mul_pow, h1]; norm_num

theorem fixedRisk_eq (f : ℝ → ℝ) (n : ℕ) : fixedRisk f n = OracleCount.Information.fixedRisk f n := by
  simp only [fixedRisk, loss_hist, samples_eq]
  exact iInf_class (fun _ => isPartition_iff) fun B =>
    ∫ X, OracleCount.histLoss f X B ∂OracleCount.GeneralPilot.sampleLaw f n

/-- **Bins fixed before the data.** The partition may depend on `f` and `n`, but not on the sample. The
least mean loss has the constant (3/4)^(2/3) in place of C. For equal bins ∫ (f|f'|)^(2/3) becomes
(∫ f'²)^(1/3). This is as good only if f'² is a multiple of f. -/
theorem fixed_bins (hf : Density f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedRisk f n) atTop (𝓝 ((3/4)^(2/3:ℝ) * J f)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ⨅ k : {k : ℕ // 0 < k},
      ∫ X, loss f (hist X ((Finset.range k).image fun i : ℕ => ((i:ℝ)/k, ((i:ℝ)+1)/k))) ∂samples f n)
      atTop (𝓝 ((3/4)^(2/3:ℝ) * (∫ x in (0:ℝ)..1, deriv f x^2)^(1/3:ℝ))) ∧
    ((∫ x in (0:ℝ)..1, deriv f x^2)^(1/3:ℝ) = J f ↔
      ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), deriv f x^2 = a * f x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [fixedRisk_eq, ← fixed_constant]
    exact OracleCount.Information.fixed_tendsto hf.h1
  · simp only [loss_hist, samples_eq, ← fixed_constant]
    exact OracleCount.FixedPlaces.equal_limit hf.h1
  · rw [← restrict_Ioc_eq_restrict_Icc]
    exact OracleCount.FixedPlaces.equal_best_iff hf.h1

/-- The least sample size at which the best partition fixed before the data does as well as the oracle
does with `n` observations. -/
def sizeNeeded (f : ℝ → ℝ) (n : ℕ) : ℕ :=
  sInf {N | 0 < N ∧ fixedRisk f N ≤ ∫ X, oracle f X ∂samples f n}

/-- **What hindsight is worth.** Without hindsight one needs 3/(4 C^(3/2)) times as many observations,
for every density in H¹[0,1] that is not uniform. This factor lies between 4.046 and 18.45. -/
theorem more_observations (hf : Density f) (hu : NotUniform f) :
    (∀ᶠ n in atTop, IsLeast {N | 0 < N ∧ fixedRisk f N ≤ ∫ X, oracle f X ∂samples f n}
      (sizeNeeded f n)) ∧
    Tendsto (fun n : ℕ => (sizeNeeded f n : ℝ) / n) atTop (𝓝 (3 / (4 * C^(3/2:ℝ)))) ∧
    4.046 < 3 / (4 * C^(3/2:ℝ)) ∧ 3 / (4 * C^(3/2:ℝ)) < 18.45 := by
  have h := OracleCount.Information.sample_factor hf.h1 hu
  simp only [sizeNeeded, fixedRisk_eq, oracle_eq, samples_eq]
  exact ⟨h.1, h.2.1, OracleCount.BrownianRange.factor_between⟩

/-- `S` contains 0 and 1 and meets every interval of length `d` in [0,1]. -/
def Fine (S : Set ℝ) (d : ℝ) : Prop :=
  0 ∈ S ∧ 1 ∈ S ∧ ∀ x, 0 ≤ x → x + d ≤ 1 → (S ∩ Icc x (x + d)).Nonempty

/-- **Any fine set of allowed edges is enough, however it was chosen.** Let d n^(1/3) → 0. There is one
error R of mean o(n^(-2/3)), a function of the sample, such that for almost every sample and every set
S that is fine up to d, the best histogram with edges in S has loss at most R above the oracle. The set
may depend on the sample in any way. -/
theorem any_fine_edges (hf : Density f) {d : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, Sample n → ℝ, (∀ n X, 0 ≤ R n X) ∧ HasRisk f R 0 ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, ∀ S, Fine S (d n) →
        best (edgesIn S) f X ≤ oracle f X + R n X := by
  obtain ⟨R, h1, h2, h3, h4⟩ := OracleCount.SharpRisk.knots_uniform hf.h1 h0 hd
  refine ⟨R, h1, hasRisk_iff.mpr ⟨h2, h3⟩, ?_⟩
  simp only [samples_eq, best_edges, oracle_eq]
  filter_upwards [h4] with n hn
  filter_upwards [hn] with X hX S hS
  exact hX S ⟨hS.1, hS.2.1, fun z hz hz1 => by
    simpa using hS.2.2 (z - d n) (by linarith) (by linarith)⟩

/-! ### Bias and noise -/

/-- The histogram of the true averages of `f` over the bins. It is what the histogram would be without
noise. -/
def flat (f : ℝ → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => (∫ y in e.1..e.2, f y) / (e.2 - e.1)) x

/-- A function that has a constant value on each bin. -/
theorem step_eq {B : Bins} (hB : IsPartition B) (a : ℝ × ℝ → ℝ) {e : ℝ × ℝ} (he : e ∈ B) {x : ℝ}
    (hx : x ∈ Ico e.1 e.2) : ∑ d ∈ B, (Ico d.1 d.2).indicator (fun _ => a d) x = a e := by
  rw [Finset.sum_eq_single_of_mem e he, indicator_of_mem hx]
  intro d hd hne
  refine indicator_of_notMem (fun hxd => hne ?_) _
  have h := hB.proper e he
  exact (hB.cover x ⟨h.1.trans hx.1, hx.2.trans_le h.2.2⟩).unique ⟨hd, hxd⟩ ⟨he, hx⟩

/-- An integral over [0,1], bin by bin. -/
theorem integral_bins {B : Bins} (hB : IsPartition B) {F : ℝ → ℝ} {G : ℝ × ℝ → ℝ → ℝ}
    (hG : ∀ e ∈ B, ContinuousOn (G e) (Icc e.1 e.2))
    (h : ∀ e ∈ B, ∀ x ∈ Ico e.1 e.2, F x = G e x) :
    ∫ x in (0:ℝ)..1, F x = ∑ e ∈ B, ∫ x in e.1..e.2, G e x := by
  have hp := isPartition_iff.mp hB
  have hi (e) (he : e ∈ B) : IntegrableOn F (Ico e.1 e.2) volume :=
    (((hG e he).integrableOn_Icc).mono_set Ico_subset_Icc_self).congr_fun
      (fun x hx => (h e he x hx).symm) measurableSet_Ico
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, ← hp.union_eq,
    integral_biUnion_finset B (fun _ _ => measurableSet_Ico) hp.disjoint hi]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [intervalIntegral.integral_of_le (hB.proper e he).2.1.le, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico (h e he)

theorem bias_eq (hf : Density f) {B : Bins} (hB : IsPartition B) :
    loss f (flat f B) = OracleCount.BiasShare.biasOf f B := by
  have hc : ContinuousOn f (Icc 0 1) := by simpa using hf.smooth.continuousOn
  rw [loss, OracleCount.BiasShare.biasOf]
  refine integral_bins hB (fun e he => ?_) fun e he x hx => ?_
  · have h := hB.proper e he
    exact ((hc.mono (Icc_subset_Icc h.1 h.2.2)).sub continuousOn_const).pow 2
  · rw [flat, step_eq hB (fun e => (∫ y in e.1..e.2, f y) / (e.2 - e.1)) he hx]; ring

theorem noise_eq {n : ℕ} (X : Sample n) {B : Bins} (hB : IsPartition B) :
    loss (flat f B) (hist X B) = OracleCount.BiasShare.noiseOf f X B := by
  rw [loss, OracleCount.BiasShare.noiseOf]
  rw [integral_bins hB (G := fun e _ => (count X e / (n * (e.2 - e.1)) -
    (∫ y in e.1..e.2, f y) / (e.2 - e.1))^2) (fun e _ => continuousOn_const) fun e he x hx => by
      rw [flat, hist, step_eq hB (fun e => (∫ y in e.1..e.2, f y) / (e.2 - e.1)) he hx,
        step_eq hB (fun e => (count X e / (n * (e.2 - e.1)) : ℝ)) he hx]]
  refine Finset.sum_congr rfl fun e he => ?_
  have h : e.2 - e.1 ≠ 0 := (sub_pos.mpr (hB.proper e he).2.1).ne'
  rw [intervalIntegral.integral_const, smul_eq_mul, ← count_eq, ← div_div, ← sub_div]
  field_simp

/-- **One third is bias.** Let a rule have the risk of the oracle to first order. Then one third of it is
bias, the distance from `f` to its averages over the bins, and two thirds are noise, the distance from
there to the histogram. The rule may know `f`. -/
theorem shares (hf : Density f) {B : ∀ n, Sample n → Bins} (hB : IsRule B)
    (h : HasRisk f (fun n X => loss f (hist X (B n X))) (C * J f)) :
    HasRisk f (fun n X => loss f (flat f (B n X))) (C * J f / 3) ∧
    HasRisk f (fun n X => loss (flat f (B n X)) (hist X (B n X))) (2 * (C * J f) / 3) := by
  classical
  have hr := isRule_iff.mp hB
  obtain ⟨h1, h2⟩ := hasRisk_iff.mp h
  simp only [loss_hist] at h1 h2
  -- the finitely many sizes at which the loss has no mean do not matter
  let D (n : ℕ) : Sample n → Bins :=
    if Integrable (fun X => OracleCount.histLoss f X (B n X)) (OracleCount.GeneralPilot.sampleLaw f n)
      then B n else fun _ => {(0,1)}
  have h0 : OracleCount.FreePartition {(0,1)} := (OracleCount.unit_partition (G := 1) (by decide)).free
  have hD : ∀ᶠ n in atTop, D n = B n := h1.mono fun n hn => ite_eq_left hn
  have hp (n X) : OracleCount.FreePartition (D n X) := by
    by_cases hn : Integrable (fun X => OracleCount.histLoss f X (B n X))
      (OracleCount.GeneralPilot.sampleLaw f n)
    · simpa only [D, ite_eq_left hn] using hr.1 n X
    · simpa only [D, ite_eq_right hn] using h0
  have hc (n) : OracleCount.GeneralPilot.CountableRule (D n) := by
    by_cases hn : Integrable (fun X => OracleCount.histLoss f X (B n X))
      (OracleCount.GeneralPilot.sampleLaw f n)
    · simpa only [D, ite_eq_left hn] using hr.2 n
    · simp only [D, ite_eq_right hn]
      exact ⟨(countable_singleton _).mono range_const_subset, fun b => MeasurableSet.const _⟩
  have hi (n) : Integrable (fun X => OracleCount.histLoss f X (D n X))
      (OracleCount.GeneralPilot.sampleLaw f n) := by
    by_cases hn : Integrable (fun X => OracleCount.histLoss f X (B n X))
      (OracleCount.GeneralPilot.sampleLaw f n)
    · simpa only [D, ite_eq_left hn] using hn
    · simp only [D, ite_eq_right hn]
      have := OracleCount.GeneralPilot.sampleLaw_prob hf.h1 n
      rcases Nat.eq_zero_or_pos n with rfl | h3
      · exact Integrable.of_finite
      · exact OracleCount.ClassRule.histLoss_integrable hf.h1 h3 h0
  have key := OracleCount.BiasShare.loss_shares hf.h1 hc (fun n => ae_of_all _ (hp n)) hi
    (h2.congr' (hD.mono fun n hn => by simp only [hn]))
  have hb (n) := OracleCount.BiasShare.measurable_biasOf (f := f) (hc n)
  have e1 (n X) : loss f (flat f (B n X)) = OracleCount.BiasShare.biasOf f (B n X) :=
    bias_eq hf (hB.partition n X)
  have e2 (n X) : loss (flat f (B n X)) (hist X (B n X)) = OracleCount.BiasShare.noiseOf f X (B n X) :=
    noise_eq X (hB.partition n X)
  have hbi (n) : Integrable (fun X => OracleCount.BiasShare.biasOf f (D n X))
      (OracleCount.GeneralPilot.sampleLaw f n) := by
    refine (hi n).mono' (hb n).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (OracleCount.BiasShare.biasOf_nonneg (hp n X)),
      OracleCount.BiasShare.loss_split hf.h1 (hp n X)]
    linarith [OracleCount.BiasShare.noiseOf_nonneg (f := f) (X := X) (hp n X)]
  simp only [hasRisk_iff, e1, e2]
  refine ⟨⟨hD.mono fun n hn => by simpa only [hn] using hbi n,
    key.1.congr' (hD.mono fun n hn => by simp only [hn])⟩,
    hD.mono fun n hn => ?_, key.2.congr' (hD.mono fun n hn => by simp only [hn])⟩
  refine ((hi n).sub (hbi n)).congr (ae_of_all _ fun X => ?_)
  simp only [Pi.sub_apply, hn, OracleCount.BiasShare.loss_split hf.h1 (hn ▸ hp n X)]
  ring

end Survey
