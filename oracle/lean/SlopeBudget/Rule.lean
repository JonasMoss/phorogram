module

public import SlopeBudget.Family
import Mathlib.Tactic

/-! # The slope rule attains the whole curve of bin budgets

`budget_prob`: for a slope that is consistent in probability, the loss with at most l n^{1/3} bins is
that of the best such histogram for the same sample, up to o(n^{-2/3}) in probability.
`budget_mean`: the same in mean, for a slope that is consistent in mean.
`guardBy`: a guard that turns the first kind of slope into the second. Its threshold is any constant
times the size of the cosine slope. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeBudget
open GeneralPilot SharpRisk OracleCount.Budget FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {l a : ℝ} {b : ℕ → ℕ}

/-- B is on the grid with G cells, has at most l n^{1/3} bins of length at most `budgetWidth`, and
minimizes the criterion over all such partitions, up to τ. -/
def BudgetFit (a l : ℝ) (G : ℕ → ℕ) {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  capped l G n B ∧ FitOn (capped l G n) X (budgetWidth a l n X s) s τ B

theorem capped_finite (l : ℝ) (G : ℕ → ℕ) (n : ℕ) : {B | capped l G n B}.Finite := by
  classical
  let S : Finset ℝ := (Finset.range (G n + 1)).image fun j : ℕ => (j:ℝ) / G n
  have hS {x : ℝ} (h : OnGrid (G n) x) : x ∈ S := by
    obtain ⟨j, hj, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  refine (S ×ˢ S).powerset.finite_toSet.subset fun B hB => ?_
  refine Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun e he => Finset.mem_product.mpr ?_)
  exact ⟨hS (hB.1.knots e he).1, hS (hB.1.knots e he).2⟩

/-- **An exact minimizer exists**, for every sample and slope. -/
theorem exists_budgetFit (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (s : ℝ → ℝ),
      ∃ B, BudgetFit a l (fun n => 2 ^ b n) X s 0 B := by
  filter_upwards [capped_nonempty (a := a) hl hG] with n hn X s
  obtain ⟨B, ⟨h1, h2⟩, h3⟩ := Set.exists_min_image
    {B | capped l (fun n => 2 ^ b n) n B ∧ Short (budgetWidth a l n X s) B} (slopeCrit X s)
    ((capped_finite l (fun n => 2 ^ b n) n).subset fun B hB => hB.1) (hn X s)
  exact ⟨B, h1, h2, fun C hC hC' => by linarith [h3 C ⟨hC, hC'⟩]⟩

/-- The slope tends to f' in probability. -/
def Consistent (f : ℝ → ℝ) (s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, MemLp (s n X) 2 unitVol) ∧
  ∀ η : ℝ, 0 < η → Tendsto (fun n =>
    (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0)

open Classical in
/-- The slope, or 0 if it is not square integrable. -/
def clean {n : ℕ} (s : (Fin n → ℝ) → ℝ → ℝ) (X : Fin n → ℝ) : ℝ → ℝ :=
  if MemLp (s X) 2 unitVol then s X else 0

theorem clean_memLp {n : ℕ} (s : (Fin n → ℝ) → ℝ → ℝ) (X : Fin n → ℝ) :
    MemLp (clean s X) 2 unitVol := by
  unfold clean; split_ifs with h
  · exact h
  · exact MemLp.zero

theorem clean_eq {n : ℕ} {s : (Fin n → ℝ) → ℝ → ℝ} {X : Fin n → ℝ} (h : MemLp (s X) 2 unitVol) :
    clean s X = s X := ite_eq_left h

theorem Consistent.clean {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (h : Consistent f s) (η : ℝ)
    (hη : 0 < η) : Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (clean (s n) X) (deriv f)}) atTop (𝓝 0) := by
  refine (h.2 η hη).congr' ?_
  filter_upwards [h.1] with n hn
  refine measureReal_congr ?_
  filter_upwards [hn] with X hX
  rw [clean_eq hX]

theorem budget_integrable (h : H1Density f) {n : ℕ} (hn : 0 < n) (K : ℕ) :
    Integrable (fun X : Fin n → ℝ => budgetLoss f X K) (sampleLaw f n) := by
  have := sampleLaw_prob h
  obtain ⟨D, -, hD⟩ := budgetLoss_bdd h
  refine (integrable_const D).mono' (measurable_budgetLoss h hn K).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (budgetLoss_nonneg _ _ _)]
  exact hD n hn X K

/-- **The rule attains the loss of the budget oracle, in probability.** -/
theorem budget_prob (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : Consistent f s)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ b n) X (s n X) (τ n) (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - budgetLoss f X (cap l n))}) atTop (𝓝 0) := by
  refine fit_prob_to (capped_rich h hl hG) (ha.trans (le_max_left _ _)) (budgetWidth_ok ha hl) h
    ((eventually_gt_atTop 0).mono fun n hn => budget_integrable h hn _) (fun κ hκ => ?_)
    (.of_forall fun n X B hB hc => budgetLoss_le f X hB hc.2) (s := fun n => clean (s n))
    (fun n => clean_memLp (s n)) hs.clean hτ ?_ hη
  · exact ((budget_tendsto h hl).1.eventually_const_lt (sub_lt_self _ hκ)).mono fun n hn => hn.le
  · filter_upwards [hs.1, hB] with n h1 h2
    filter_upwards [h1, h2] with X k1 k2
    rw [clean_eq k1]; exact k2.2

/-- **Its scaled loss tends to G(l) in probability.** -/
theorem budget_limit (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : Consistent f s)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ b n) X (s n X) (τ n) (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < |(n:ℝ)^(2/3:ℝ) * histLoss f X (B n X) - budgetG f l|}) atTop (𝓝 0) := by
  have hprob := sampleLaw_prob h
  refine Metric.tendsto_atTop.mpr fun δ hδ => eventually_atTop.mp ?_
  filter_upwards [(budget_prob h hl ha hG hs hτ hB (half_pos hη)).eventually_lt_const (half_pos hδ),
    ((budget_tendsto h hl).2 (η/2) (half_pos hη)).mostly (show 0 < δ/4 by positivity), hB]
    with n h1 ⟨E, _, hE, hE'⟩ h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have h4 : (sampleLaw f n).real {X | η < |(n:ℝ)^(2/3:ℝ) * histLoss f X (B n X) - budgetG f l|} ≤
      (sampleLaw f n).real ({X | η/2 < (n:ℝ)^(2/3:ℝ) *
        (histLoss f X (B n X) - budgetLoss f X (cap l n))} ∪ Eᶜ) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h3] with X hX hlt
    by_cases hXE : X ∈ E
    · left
      have k1 := abs_le.mp (hE' X hXE)
      have k2 : budgetLoss f X (cap l n) ≤ histLoss f X (B n X) :=
        budgetLoss_le f X hX.2.1.1 hX.1.2
      have k3 : (n:ℝ)^(2/3:ℝ) * budgetLoss f X (cap l n) ≤ (n:ℝ)^(2/3:ℝ) * histLoss f X (B n X) :=
        mul_le_mul_of_nonneg_left k2 (by positivity)
      change η < |_| at hlt
      change η/2 < _
      rw [mul_sub]
      change _ ≤ (n:ℝ)^(2/3:ℝ) * budgetLoss f X (cap l n) - _ ∧
        (n:ℝ)^(2/3:ℝ) * budgetLoss f X (cap l n) - _ ≤ _ at k1
      rcases lt_abs.mp hlt with h | h <;> linarith [k1.1, k1.2]
    · exact Or.inr hXE
  linarith [measureReal_union_le (μ := sampleLaw f n) {X | η/2 < (n:ℝ)^(2/3:ℝ) *
        (histLoss f X (B n X) - budgetLoss f X (cap l n))} Eᶜ]

/-- **The rule attains the curve in mean**, if the mean squared error of the slope tends to zero. -/
theorem budget_mean (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    (h0 : Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ b n) X (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - budgetLoss f X (cap l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  have ho := (budget_tendsto h hl).1
  have key {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n - budgetG f l| ≤ η := by
    obtain ⟨U, u1, u2, u3⟩ := fits_to (capped_rich h hl hG) (ha.trans (le_max_left _ _))
      (budgetWidth_ok ha hl) h hs he hi h0 hτ hη
    filter_upwards [u1, u2, u3, hB, ho.eventually_const_lt (sub_lt_self _ hη),
      eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 hn
    have h6 : ∀ᵐ X ∂sampleLaw f n, histLoss f X (B n X) ≤ U n X := by
      filter_upwards [h3, h4] with X hX hF using hX _ hF.2
    have hint : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) :=
      h1.mono' (hm n).aestronglyMeasurable (h6.mono fun X hX => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (histLoss_nonneg _ _ _)])
    refine ⟨hint, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := mul_le_mul_of_nonneg_left (integral_mono_ae (budget_integrable h hn _) hint
        (h4.mono fun X hX => budgetLoss_le f X hX.2.1.1 hX.1.2))
        (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
      change (n:ℝ)^(2/3:ℝ) * ∫ X, budgetLoss f X (cap l n) ∂sampleLaw f n ≤ _ at this
      change _ < (n:ℝ)^(2/3:ℝ) * ∫ X, budgetLoss f X (cap l n) ∂sampleLaw f n at h5
      linarith
    · have := mul_le_mul_of_nonneg_left (integral_mono_ae hint h1 h6)
        (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
      linarith
  have hint := (key one_pos).mono fun n hn => hn.1
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (budgetG f l)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => eventually_atTop.mp ?_
    filter_upwards [key (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact hn.2.trans_lt (half_lt_self hε)
  refine ⟨hint, hlim, ?_⟩
  have := hlim.sub ho
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [hint, eventually_gt_atTop 0] with n h1 hn
  rw [integral_sub h1 (budget_integrable h hn _), mul_sub]
  rfl

/-! ### The guard -/

open Classical in
/-- The slope s, replaced by the cosine slope c if ∫(s-c)² > κ(1 + ∫c²). -/
def guardBy (κ : ℝ) {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ → ℝ :=
  if sqDist s (cosSlope (lowFreq n) X) ≤ κ * (1 + sqDist (cosSlope (lowFreq n) X) 0) then s
  else cosSlope (lowFreq n) X

theorem guardBy_memLp (κ : ℝ) {n : ℕ} (X : Fin n → ℝ) {s : ℝ → ℝ} (hs : MemLp s 2 unitVol) :
    MemLp (guardBy κ X s) 2 unitVol := by
  unfold guardBy; split_ifs
  · exact hs
  · exact sinePoly_memLp _ _

/-- The guarded slope is consistent in mean. -/
theorem guardBy_consistent (h : H1Density f) {κ : ℝ} (hκ : 0 < κ)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    (hp : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0)) :
    ∃ E : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, ∀ X, sqDist (guardBy κ X (s n X)) (deriv f) ≤ E n X) ∧
      (∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) := by
  have hprob := sampleLaw_prob h
  obtain ⟨E, e1, e2, e3⟩ := cosSlope_consistent h
  obtain ⟨η, h0, hη, hle⟩ := exists_diagonal
    (p := fun n η => (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)})
    (fun n η => measureReal_le_one) hp
  let A (n : ℕ) : Set (Fin n → ℝ) :=
    toMeasurable (sampleLaw f n) {X | η n < sqDist (s n X) (deriv f)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_toMeasurable _ _
  have hAp (n : ℕ) : (sampleLaw f n).real (A n) ≤ η n := by
    refine le_of_eq_of_le ?_ (hle n)
    simp only [A, measureReal_def, measure_toMeasurable]
  set J := sqDist (deriv f) 0
  have hJ : 0 ≤ J := sqDist_nonneg _ _
  set M := 2*κ*(1+2*J) with hM
  have hM0 : 0 ≤ M := by positivity
  have i1 (n : ℕ) : Integrable ((A n).indicator fun _ => M) (sampleLaw f n) :=
    (integrable_const M).indicator (hA n)
  refine ⟨fun n X => η n + (4*κ+2) * E n X + (A n).indicator (fun _ => M) X, ?_, ?_, ?_⟩
  · filter_upwards [e1] with n hE X
    have hc : MemLp (cosSlope (lowFreq n) X) 2 unitVol := sinePoly_memLp _ _
    have k0 := sqDist_nonneg (cosSlope (lowFreq n) X) (deriv f)
    have k1 := hE X
    have k2 : 0 ≤ (A n).indicator (fun _ => M) X := indicator_nonneg (fun _ _ => hM0) X
    have k3 := h0 n
    have k4 : 0 ≤ κ * E n X := mul_nonneg hκ.le (k0.trans k1)
    unfold guardBy
    split_ifs with hd
    · by_cases hX : η n < sqDist (s n X) (deriv f)
      · have hXA : X ∈ A n := subset_toMeasurable _ _ hX
        rw [indicator_of_mem hXA]
        have k5 := sqDist_tri hc (deriv_memLp h) (MemLp.zero (ε := ℝ))
        have k6 := mul_le_mul_of_nonneg_left (k5.trans (show _ ≤ 2 * E n X + 2 * J by linarith))
          hκ.le
        linarith [sqDist_tri (hs n X) hc (deriv_memLp h)]
      · linarith
    · linarith
  · filter_upwards [e2] with n hE
    exact ((integrable_const _).add (hE.const_mul _)).add (i1 n)
  · have hl : Tendsto (fun n => η n + (4*κ+2) * (∫ X, E n X ∂sampleLaw f n) + M * η n) atTop
        (𝓝 0) := by
      simpa using (hη.add (e3.const_mul (4*κ+2))).add (hη.const_mul M)
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [e1] with n hE
      refine integral_nonneg fun X => ?_
      have k1 := (sqDist_nonneg (cosSlope (lowFreq n) X) (deriv f)).trans (hE X)
      have k2 : 0 ≤ (A n).indicator (fun _ => M) X := indicator_nonneg (fun _ _ => hM0) X
      have k3 := h0 n
      change 0 ≤ η n + (4*κ+2) * E n X + (A n).indicator (fun _ => M) X
      positivity
    · filter_upwards [e2] with n hE
      have j1 : Integrable (fun X => η n + (4*κ+2) * E n X) (sampleLaw f n) :=
        (integrable_const _).add (hE.const_mul _)
      rw [integral_add j1 (i1 n), integral_add (integrable_const _) (hE.const_mul _),
        integral_const_mul, integral_indicator (hA n)]
      simp only [integral_const, probReal_univ, measureReal_restrict_apply_univ,
        smul_eq_mul]
      nlinarith [hAp n]

/-- **Consistency in probability is enough for the mean**, once the slope is guarded. -/
theorem budget_guarded (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a) {κ : ℝ} (hκ : 0 < κ)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : Consistent f s)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ b n) X (guardBy κ X (s n X)) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - budgetLoss f X (cap l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨E, e1, e2, e3⟩ := guardBy_consistent h hκ (s := fun n => clean (s n))
    (fun n => clean_memLp (s n)) hs.clean
  refine budget_mean h hl ha hG (s := fun n X => guardBy κ X (clean (s n) X))
    (fun n X => guardBy_memLp κ X (clean_memLp (s n) X)) e1 e2 e3 hτ hm ?_
  filter_upwards [hs.1, hB] with n h1 h2
  filter_upwards [h1, h2] with X k1 k2
  rwa [clean_eq k1]

end OracleCount.SlopeBudget
