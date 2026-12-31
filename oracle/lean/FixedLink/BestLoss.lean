import FewKnots.Main
import SharpRisk.MassVar
import Mathlib.Tactic

/-! # The least loss with at most K bins, for the density itself

`bestLoss f K` is the least squared distance of f from the histograms with at most K bins, when
the density is known and there is no sample.

* `best_loss_limit`: K² `bestLoss f K` → (∫ |f'|^(2/3))³/12 for every density f in H¹[0,1].
* `hindsight`: choosing K bins with f and the sample known gives a mean loss between
  `bestLoss f K` and `bestLoss f K` plus the sum of the heights of a best histogram over n. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot SharpRisk GridGeneral Budget FewKnots
variable {f : ℝ → ℝ} {n K : ℕ} {B : Bins}

/-- The average of f over a bin. -/
def mean (f : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := (∫ x in e.1..e.2, f x) / (e.2 - e.1)

/-- The squared distance of f from the step function with height c e on the bin e. -/
def stepLoss (f : ℝ → ℝ) (B : Bins) (c : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (f x - ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => c e) x)^2

/-- The least loss of a histogram with at most K bins, for the density itself. -/
def bestLoss (f : ℝ → ℝ) (K : ℕ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B ∧ B.card ≤ K}, stepLoss f B (mean f)

theorem mean_prim (hf : Continuous f) (e : ℝ × ℝ) :
    mean f e = (prim f e.2 - prim f e.1) / (e.2 - e.1) := by rw [mean, prim_sub hf]

/-- The loss of a step function is a sum over the bins. -/
theorem stepLoss_sum (hf : Continuous f) (hB : FreePartition B) (c : ℝ × ℝ → ℝ) :
    stepLoss f B c = ∑ e ∈ B, ∫ x in e.1..e.2, (c e - f x)^2 := by
  have h1 : ∀ x ∈ Ico (0:ℝ) 1, (f x - ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => c e) x)^2 =
      ∑ e ∈ B, (Ico e.1 e.2).indicator (fun x => (c e - f x)^2) x := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := hB.covers x hx
    have h2 : ∀ d ∈ B, d ≠ e → x ∉ Ico d.1 d.2 := fun d hd hne h => by
      rcases hB.sep d hd e he with h3 | h3 | h3
      · exact hne h3
      · linarith [h.2, hxe.1]
      · linarith [h.1, hxe.2]
    rw [Finset.sum_eq_single_of_mem e he fun d hd hne => indicator_of_notMem (h2 d hd hne) _,
      Finset.sum_eq_single_of_mem e he fun d hd hne => indicator_of_notMem (h2 d hd hne) _,
      indicator_of_mem hxe, indicator_of_mem hxe]
    ring
  rw [stepLoss, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico h1, integral_finsetSum]
  · refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h2, h3, h4⟩ := hB.proper e he
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.2 (Ico_subset_Ico h2 h4),
      intervalIntegral.integral_of_le h3.le, ← integral_Ico_eq_integral_Ioc]
  · intro e _
    have h2 : IntegrableOn (fun x => (c e - f x)^2) (Ico 0 1) :=
      (((continuous_const.sub hf).pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ico_subset_Icc_self
    exact h2.indicator measurableSet_Ico

theorem stepLoss_congr {g : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, f x = g x) (c : ℝ × ℝ → ℝ) :
    stepLoss f B c = stepLoss g B c :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; simp only [h x hx]

theorem mean_ext (f : ℝ → ℝ) (hB : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) :
    mean (ext f) e = mean f e := by
  obtain ⟨h1, h2, h3⟩ := hB.proper e he
  rw [mean, mean, intervalIntegral.integral_congr fun x hx => ?_]
  rw [uIcc_of_le h2.le] at hx
  exact ext_eq ⟨h1.trans hx.1, hx.2.trans h3⟩

/-- The loss of the averages is the squared bias. -/
theorem stepLoss_mean (h : H1Density f) (hB : FreePartition B) :
    stepLoss f B (mean f) = stepBias f B := by
  rw [← stepBias_ext hB, stepLoss_congr (g := ext f) fun x hx => (ext_eq hx).symm,
    stepLoss_sum h.dens.cont hB, stepBias]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [SharpRisk.bias, ← mean_prim h.dens.cont, mean_ext f hB he]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- The averages are the best heights. -/
theorem stepLoss_ge (h : H1Density f) (hB : FreePartition B) (c : ℝ × ℝ → ℝ) :
    stepLoss f B (mean f) ≤ stepLoss f B c := by
  rw [stepLoss_mean h hB, ← stepBias_ext hB, stepLoss_congr (g := ext f) fun x hx => (ext_eq hx).symm,
    stepLoss_sum h.dens.cont hB]
  exact Finset.sum_le_sum fun e he => SharpRisk.bias_le h.dens.cont (hB.proper e he).2.1.le _

theorem stepLoss_nonneg (f : ℝ → ℝ) (B : Bins) (c : ℝ × ℝ → ℝ) : 0 ≤ stepLoss f B c :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem bestLoss_mean (f : ℝ → ℝ) (hB : FreePartition B) (hK : B.card ≤ K) :
    bestLoss f K ≤ stepLoss f B (mean f) :=
  ciInf_le (f := fun B : {B : Bins // FreePartition B ∧ B.card ≤ K} => stepLoss f B (mean f))
    ⟨0, forall_mem_range.2 fun _ => stepLoss_nonneg _ _ _⟩ ⟨B, hB, hK⟩

/-- **It is the least loss of any step function with at most K bins, whatever its heights.** -/
theorem bestLoss_le (h : H1Density f) (hB : FreePartition B) (hK : B.card ≤ K) (c : ℝ × ℝ → ℝ) :
    bestLoss f K ≤ stepLoss f B c := (bestLoss_mean f hB hK).trans (stepLoss_ge h hB c)

/-- **The least loss with K bins.** For every density f in H¹[0,1] the least loss with at most K
bins, times K², tends to (∫ |f'|^(2/3))³/12. -/
theorem best_loss_limit (h : H1Density f) :
    Tendsto (fun K : ℕ => (K:ℝ)^2 * bestLoss f K) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) := by
  change Tendsto _ _ (𝓝 ((slopeI f)^3/12))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [best_steps_lower h (half_pos (sub_pos.2 ha)), eventually_gt_atTop 0]
      with K h1 h2
    have := budget_nonempty h2
    have h3 : (0:ℝ) < (K:ℝ)^2 := by have : (0:ℝ) < K := by exact_mod_cast h2
                                    positivity
    have h4 : ((slopeI f)^3/12 - ((slopeI f)^3/12 - a)/2) / (K:ℝ)^2 ≤ bestLoss f K :=
      le_ciInf fun B => (h1 B.1 B.2.1 B.2.2).trans_eq (stepLoss_mean h B.2.1).symm
    have := (div_le_iff₀' h3).1 h4
    linarith
  · obtain ⟨c, hc, r, hr, h1⟩ := best_density_near h (ε := 6*(a - (slopeI f)^3/12)) (by linarith)
    obtain ⟨p, hp⟩ := exists_points hc hr
    have h2 := (menu_bias_limit h hc hr fun K hK => (hp K hK).1).eventually
      (gt_mem_nhds (show _ < a by linarith))
    filter_upwards [h2, eventually_gt_atTop 0] with K h3 hK
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h3
    have hm := (hp K hK).1.1
    -- the cells as a partition
    have hinj : InjOn (fun J => (p K J, p K (J+1))) (Finset.range K : Set ℕ) := by
      intro i hi j hj hij
      have hi := Finset.mem_range.1 hi
      have hj := Finset.mem_range.1 hj
      have e : p K i = p K j := congrArg Prod.fst hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (hm.lt _ _ h hj.le).ne
      · exact h
      · exact absurd e (hm.lt _ _ h hi.le).ne'
    let B : Bins := (Finset.range K).image fun J => (p K J, p K (J+1))
    have hB : FreePartition B := by
      refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun x hx => ?_⟩
      · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 he
        have hJ := Finset.mem_range.1 hJ
        exact ⟨(hm.win_all.mem hJ.le).1, hm.lt _ _ (Nat.lt_succ_self J) hJ, (hm.win_all.mem hJ).2⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
        have hi := Finset.mem_range.1 hi
        have hj := Finset.mem_range.1 hj
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inr (Or.inl (hm.win_all.le h hj.le))
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inr (hm.win_all.le h hi.le))
      · have hex : ∃ j, x < p K j := ⟨K, by rw [hm.last]; exact hx.2⟩
        classical
        have hj := Nat.find_spec hex
        have hj0 : Nat.find hex ≠ 0 := fun h0 => by
          rw [h0, hm.first] at hj; linarith [hx.1]
        obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hle : Nat.find hex ≤ K := Nat.find_min' hex (by rw [hm.last]; exact hx.2)
        refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 (show J < K by omega)), ?_, ?_⟩
        · exact not_lt.1 (Nat.find_min hex (show J < Nat.find hex by omega))
        · rw [hJ] at hj; exact hj
    refine (bestLoss_mean f hB (Finset.card_image_le.trans_eq (Finset.card_range K))).trans_eq ?_
    rw [stepLoss_mean h hB, stepBias, Finset.sum_image hinj, cellBias]

/-- The mean loss of the histogram with fixed bins: the squared bias plus the count errors. -/
theorem fixed_loss (h : H1Density f) (hn : 0 < n) (hB : FreePartition B) :
    Integrable (fun X => histLoss f X B) (sampleLaw f n) ∧
    ∫ X, histLoss f X B ∂sampleLaw f n = stepLoss f B (mean f) +
      1/n * ∑ e ∈ B, mean f e * (1 - mean f e * (e.2 - e.1)) := by
  have := sampleLaw_prob h n
  have hD := h.dens
  have he (X : Fin n → ℝ) : histLoss f X B = stepLoss f B (mean f) +
      ∑ e ∈ B, massErr (ext f) X e.1 e.2^2 / (e.2 - e.1) := by
    rw [stepLoss_mean h hB, ← stepBias_ext hB, ← GeneralPilot.histLoss_ext, hB.histLoss_cont X hD.cont,
      lossOf, stepBias, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he => binLossOf_bias hD.cont X (hB.proper e he).2.1
  have hv (e : ℝ × ℝ) (hm : e ∈ B) := hD.mass_var (n := n) hn (hB.proper e hm).1
    (hB.proper e hm).2.1.le (hB.proper e hm).2.2
  have hq (e : ℝ × ℝ) (hm : e ∈ B) := mass_var_eq (n := n) hD hn (hB.proper e hm).1
    (hB.proper e hm).2.1.le (hB.proper e hm).2.2
  simp only [h.law_ext] at hv hq
  have hi := integrable_finsetSum B fun e hm => (hv e hm).1.div_const (e.2 - e.1)
  simp_rw [he]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun e hm => (hv e hm).1.div_const _, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e hm => ?_
  have hw := (sub_pos.2 (hB.proper e hm).2.1).ne'
  have hm' : prim (ext f) e.2 - prim (ext f) e.1 = mean f e * (e.2 - e.1) := by
    rw [← mean_ext f hB hm, mean_prim hD.cont, div_mul_cancel₀ _ hw]
  rw [integral_div, hq e hm, hm']
  field_simp

/-- **With a fixed number of bins hindsight gains at most (Σ aᵢ)/n.** Let `budgetLoss f X K` be the
least loss of a histogram of the sample X with at most K bins, chosen with f and X known. Its mean
is at least `bestLoss f K`. If the partition B of at most K bins is best for f, its mean is at most
`bestLoss f K` plus the sum of the averages of f over the bins of B, divided by n. -/
theorem hindsight (h : H1Density f) (hn : 0 < n) (hB : FreePartition B) (hK : B.card ≤ K)
    (hb : stepLoss f B (mean f) = bestLoss f K) :
    0 ≤ (∫ X, budgetLoss f X K ∂sampleLaw f n) - bestLoss f K ∧
    (∫ X, budgetLoss f X K ∂sampleLaw f n) - bestLoss f K ≤ 1/n * ∑ e ∈ B, mean f e := by
  have := sampleLaw_prob h n
  obtain ⟨hi, he⟩ := fixed_loss h hn hB
  have hle (X : Fin n → ℝ) : budgetLoss f X K ≤ histLoss f X B := budgetLoss_le f X hB hK
  have hbi : Integrable (fun X : Fin n → ℝ => budgetLoss f X K) (sampleLaw f n) :=
    hi.mono' (measurable_budgetLoss h hn K).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (budgetLoss_nonneg f X K)]; exact hle X)
  have hne : Nonempty {B : Bins // FreePartition B ∧ B.card ≤ K} := ⟨⟨B, hB, hK⟩⟩
  constructor
  · have h1 := integral_mono (integrable_const (bestLoss f K)) hbi fun X => le_ciInf fun C =>
      ((bestLoss_mean f C.2.1 C.2.2).trans_eq (stepLoss_mean h C.2.1)).trans (stepBias_le h X C.2.1)
    rw [integral_const, probReal_univ, one_smul] at h1
    linarith
  · have h1 := integral_mono hbi hi hle
    rw [he, hb] at h1
    refine le_trans (by linarith) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e hm => ?_)
      (by positivity : (0:ℝ) ≤ 1/n))
    have hw := sub_pos.2 (hB.proper e hm).2.1
    have h2 : 0 ≤ mean f e := by
      rw [← mean_ext f hB hm]
      exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (hB.proper e hm).2.1.le
        h.dens.nonneg) hw.le
    have := mul_nonneg h2 (mul_nonneg h2 hw.le)
    linarith

end OracleCount.FactorFour.FixedLink
