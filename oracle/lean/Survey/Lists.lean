import Survey.Oracle
import HaarRisk.FiniteRate

/-! # An oracle with a list of partitions

Theorem 3.5 of oracle/survey.md: how long a list must be before the best partition on it, chosen with f known, has
something to gain from the sample. The library also allows a random choice and counts the information in it, see
oracle/entries/freedom.md. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ}

/-- `M` is a list of at most e^b partitions, and not empty. It is fixed before the data. -/
structure IsList (M : Finset Bins) (b : ℝ) : Prop where
  nonempty : M.Nonempty
  partition : ∀ B ∈ M, IsPartition B
  size : (M.card : ℝ) ≤ Real.exp b

/-! ## The link to the library -/

open OracleCount OracleCount.GeneralPilot OracleCount.Information OracleCount.HaarRisk

theorem lossOf_hist (hf : Density f) {B : Bins} (hB : IsPartition B) (X : Sample n) :
    OracleCount.lossOf f X B = loss f (hist X B) := by
  rw [loss_hist, ← histLoss_ext f X B, (isPartition_iff.mp hB).histLoss_cont X hf.h1.dens.cont]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl, hlr, hr⟩ := hB.proper e he
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hlr.le] at hx
  simp only [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩)]

theorem best_list_le {M : Finset Bins} {B : Bins} (hB : B ∈ M) (X : Sample n) :
    best (M : Set Bins) f X ≤ loss f (hist X B) :=
  ciInf_le (f := fun B : (M : Set Bins) => loss f (hist X B)) (finite_range _).bddBelow ⟨B, hB⟩

theorem best_list_eq {M : Finset Bins} (hM : M.Nonempty) (X : Sample n) :
    ∃ B ∈ M, best (M : Set Bins) f X = loss f (hist X B) := by
  have : Nonempty (M : Set Bins) := hM.to_subtype
  obtain ⟨B, hB⟩ := exists_eq_ciInf_of_finite (f := fun B : (M : Set Bins) => loss f (hist X B))
  exact ⟨B, B.2, hB.symm⟩

theorem best_list_integrable (hf : Density f) {M : Finset Bins} (hM : M.Nonempty)
    (h : ∀ B ∈ M, IsPartition B) (hn : 0 < n) :
    Integrable (fun X : Sample n => best (M : Set Bins) f X) (samples f n) := by
  have : Nonempty (M : Set Bins) := hM.to_subtype
  have h1 := ClassRule.classOracle_integrable (P := fun B : (M : Set Bins) => (B : Bins))
    (fun B => isPartition_iff.mp (h B B.2)) hf.h1 hn
  rw [samples_eq]
  refine h1.congr (ae_of_all _ fun X => ?_)
  simp only [best, loss_hist]; rfl

theorem widthScale_sq (n : ℕ) : widthScale n ^ 2 = (n:ℝ)^(2/3:ℝ) := by
  rw [widthScale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- The bound of the library is a bound on the mean of the least loss in a list. -/
theorem list_iff (hf : Density f) (hn : 0 < n) {r : ℝ} : menuBound f n b r ↔
    ∃ M, IsList M b ∧ (n:ℝ)^(2/3:ℝ) * ∫ X, best (M : Set Bins) f X ∂samples f n ≤ r := by
  have hn' : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  have hp := sampleLaw_prob hf.h1 n
  constructor
  · rintro ⟨M, h1, h2, L, h3, h4, h5⟩
    have h6 (B) (hB : B ∈ M) : IsPartition B := isPartition_iff.mpr (h1 B hB)
    have h0 : M.Nonempty := by obtain ⟨B, hB, -⟩ := h4 fun _ => 0; exact ⟨B, hB⟩
    refine ⟨M, ⟨h0, h6, ?_⟩, ?_⟩
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h0.card_pos)).mp h2
    · rw [← integral_const_mul]
      refine (integral_mono ((best_list_integrable hf h0 h6 hn).const_mul _)
        (by rwa [samples_eq]) fun X => ?_).trans (by rwa [samples_eq])
      obtain ⟨B, hB, h7⟩ := h4 X
      rw [lossOf_hist hf (h6 B hB), widthScale_sq] at h7
      exact (mul_le_mul_of_nonneg_left (best_list_le hB X) hn'.le).trans h7
  · rintro ⟨M, ⟨h0, h1, h2⟩, h3⟩
    refine ⟨M, fun B hB => isPartition_iff.mp (h1 B hB),
      (Real.log_le_iff_le_exp (by exact_mod_cast h0.card_pos)).mpr h2,
      fun X => (n:ℝ)^(2/3:ℝ) * best (M : Set Bins) f X, ?_, fun X => ?_, ?_⟩
    · rw [← samples_eq]; exact (best_list_integrable hf h0 h1 hn).const_mul _
    · obtain ⟨B, hB, h4⟩ := best_list_eq (f := f) h0 X
      exact ⟨B, hB, by dsimp only; rw [lossOf_hist hf (h1 B hB), widthScale_sq, h4]⟩
    · rwa [integral_const_mul, ← samples_eq]

theorem oracle_le_list (hf : Density f) {M : Finset Bins} (hM : IsList M b) (hn : 0 < n) :
    ∫ X, oracle f X ∂samples f n ≤ ∫ X, best (M : Set Bins) f X ∂samples f n := by
  obtain ⟨_, -, h⟩ := oracle_risk hf.h1
  refine integral_mono ?_ (best_list_integrable hf hM.nonempty hM.partition hn) fun X => ?_
  · rw [samples_eq]
    exact (h n hn).1.congr (ae_of_all _ fun X => (oracle_eq f X).symm)
  · obtain ⟨B, hB, e⟩ := best_list_eq (f := f) hM.nonempty X
    dsimp only
    rw [e]
    exact ciInf_le (f := fun B : partitions => loss f (hist X B))
      ⟨0, by rintro _ ⟨B, rfl⟩; exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _⟩
      ⟨B, hM.partition B hB⟩

/-! ## The theorem -/

/-- **How much freedom.** Let b n be any numbers. Consider lists of at most e^(b n) partitions, fixed before the
data, and the least loss in the list for the sample. The list may depend on f.

* Some lists beat the best fixed partition by a fixed factor for all large n if and only if b n ≥ c n^(1/3) for some
  c > 0 and all large n.
* Some lists have the risk C J(f) n^(-2/3) of the oracle to first order if and only if b n / n^(1/3) → ∞. -/
theorem list_length (hf : Density f) (hu : NotUniform f) (b : ℕ → ℝ) :
    ((∃ q < 1, ∀ᶠ n : ℕ in atTop, ∃ M, IsList M (b n) ∧
        ∫ X, best (M : Set Bins) f X ∂samples f n ≤ q * fixedRisk f n) ↔
      ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ b n) ∧
    ((∃ M : ℕ → Finset Bins, (∀ᶠ n in atTop, IsList (M n) (b n)) ∧
        HasRisk f (fun n => best (M n : Set Bins) f) (C * J f)) ↔
      Tendsto (fun n : ℕ => b n / (n:ℝ)^(1/3:ℝ)) atTop atTop) := by
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedRisk f n) atTop (𝓝 (baseline f)) := by
    simp only [fixedRisk_eq]
    exact fixed_tendsto hf.h1
  have hD : 0 < baseline f := by
    have h1 : 0 < OracleCount.Information.J f := J_pos hf.h1 hu
    have h2 : 0 < classicalK := by unfold classicalK; positivity
    exact mul_pos h2 h1
  constructor
  · refine Iff.trans ?_ (((budget_iff hf.h1 hu b).2).trans ?_)
    · constructor
      · rintro ⟨q, hq, h⟩
        have h1 : q * baseline f < baseline f := by nlinarith
        refine ⟨(baseline f - q * baseline f)/2, by linarith, ?_⟩
        filter_upwards [h, (hlim.const_mul q).eventually_le_const
          (show q * baseline f < baseline f - (baseline f - q * baseline f)/2 by linarith),
          eventually_gt_atTop 0] with n ⟨M, hM, h2⟩ h3 hn
        refine (list_iff hf hn).mpr ⟨M, hM, le_trans ?_ h3⟩
        calc _ ≤ (n:ℝ)^(2/3:ℝ) * (q * fixedRisk f n) := by gcongr
          _ = _ := by ring
      · rintro ⟨ε, hε, h⟩
        refine ⟨1 - ε/(2*baseline f), by linarith [show 0 < ε/(2*baseline f) by positivity], ?_⟩
        have e : (1 - ε/(2*baseline f)) * baseline f = baseline f - ε/2 := by field_simp
        filter_upwards [h, (hlim.const_mul (1 - ε/(2*baseline f))).eventually_const_le
          (show baseline f - ε < (1 - ε/(2*baseline f)) * baseline f by rw [e]; linarith),
          eventually_gt_atTop 0] with n h1 h2 hn
        obtain ⟨M, hM, h3⟩ := (list_iff hf hn).mp h1
        have hn' : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
        refine ⟨M, hM, le_of_mul_le_mul_left ?_ hn'⟩
        calc _ ≤ _ := h3.trans h2
          _ = _ := by ring
    · simp only [PositiveRate, widthScale, mul_comm, gt_iff_lt]
  · refine Iff.trans ?_ (sharp_budget_iff hf.h1 hu b).2
    constructor
    · rintro ⟨M, h1, h2⟩
      refine ⟨_, h2.2, ?_⟩
      filter_upwards [h1, eventually_gt_atTop 0] with n h3 hn using (list_iff hf hn).mpr ⟨M n, h3, le_rfl⟩
    · rintro ⟨R, hR, h⟩
      have h1 : ∀ᶠ n : ℕ in atTop, ∃ M, IsList M (b n) ∧
          (n:ℝ)^(2/3:ℝ) * ∫ X, best (M : Set Bins) f X ∂samples f n ≤ R n := by
        filter_upwards [h, eventually_gt_atTop 0] with n h1 hn using (list_iff hf hn).mp h1
      obtain ⟨M, hM⟩ := h1.choice
      refine ⟨M, hM.mono fun n h => h.1, ?_, ?_⟩
      · filter_upwards [hM, eventually_gt_atTop 0] with n h2 hn using
          best_list_integrable hf h2.1.nonempty h2.1.partition hn
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (oracle_loss hf).1.2 hR ?_ (hM.mono fun n h => h.2)
        filter_upwards [hM, eventually_gt_atTop 0] with n h2 hn
        exact mul_le_mul_of_nonneg_left (oracle_le_list hf h2.1 hn) (by positivity)

end Survey
