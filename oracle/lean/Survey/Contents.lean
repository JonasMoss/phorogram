import Survey.OneRule
import AlmostSure.FinalMain
import Tolerance.Order

/-! # Number and contents of the bins

Theorem 7.1 of oracle/survey.md and the remark after it. A best partition need not exist, so the statements are about
partitions with a loss within τ of the least.

* `number_and_contents`: the number of bins with observations, and the shares of bins that hold k observations.
* `few_suffice`: how many bins are needed for a loss within τ of the least. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {n : ℕ} {f : ℝ → ℝ} {τ : ℕ → ℝ}

/-- The loss of the partition B is within τ of the least loss at this sample. -/
def Within (f : ℝ → ℝ) (X : Sample n) (τ : ℝ) (B : Bins) : Prop :=
  IsPartition B ∧ loss f (hist X B) ≤ oracle f X + τ

theorem within_iff {X : Sample n} {τ : ℝ} {B : Bins} :
    Within f X τ B ↔ OracleCount.GeneralPilot.PilotNear f X B τ := by
  have : Nonempty {C : Bins // OracleCount.FreePartition C} :=
    ⟨⟨_, (OracleCount.unit_partition (G := 1) (by decide)).free⟩⟩
  have hb : BddBelow (range fun C : {C : Bins // OracleCount.FreePartition C} =>
      OracleCount.histLoss f X C.1) :=
    ⟨0, by
      rintro _ ⟨C, rfl⟩
      dsimp only
      rw [← loss_hist]
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _⟩
  rw [Within, OracleCount.GeneralPilot.PilotNear, isPartition_iff, loss_hist, oracle_eq]
  refine and_congr_right fun _ => ⟨fun h C hC => h.trans ?_, fun h => ?_⟩
  · gcongr; exact ciInf_le hb ⟨C, hC⟩
  · rw [← sub_le_iff_le_add]
    exact le_ciInf fun C => sub_le_iff_le_add.mpr (h C.1 C.2)

/-- For τ > 0 there is such a partition. -/
theorem exists_within (f : ℝ → ℝ) (X : Sample n) {τ : ℝ} (hτ : 0 < τ) : ∃ B, Within f X τ B := by
  have : Nonempty partitions := ⟨⟨_, isPartition_iff.mpr (OracleCount.unit_partition (G := 1) (by decide)).free⟩⟩
  obtain ⟨B, hB⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (oracle f X) hτ)
  exact ⟨B, B.2, hB.le⟩

/-- **Number and contents.** Let f be a density in H¹[0,1] and n^(7/3) τ_n → 0. Almost surely the following holds for all
sequences of partitions with loss within τ_n of the least. The number of occupied bins, divided by n^(2/3), tends to
κ ∫ (f|f'|)^(1/3). If f is not uniform, the share of occupied bins with exactly k observations tends to
e^(-k) k^(k-1) / k!. The sum over k of the distances tends to zero. -/
theorem number_and_contents (hf : Density f) (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂sequences f, ∀ B : ℕ → Bins, (∀ᶠ n in atTop, Within f (first n ω) (τ n) (B n)) →
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (κ * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) ∧
      (NotUniform f → Tendsto (fun n => ∑' k : ℕ,
        |(withCount (first n ω) (B n) (k+1) : ℝ) / occupied (first n ω) (B n) -
          Real.exp (-(k+1)) * (k+1:ℝ)^k / (k+1).factorial|) atTop (𝓝 0)) := by
  have h2 : ∀ᵐ ω ∂sequences f, NotUniform f → ∀ B : ℕ → Bins,
      (∀ᶠ n in atTop, Within f (first n ω) (τ n) (B n)) →
      Tendsto (fun n => ∑' k : ℕ, |(withCount (first n ω) (B n) (k+1) : ℝ) / occupied (first n ω) (B n) -
        Real.exp (-(k+1)) * (k+1:ℝ)^k / (k+1).factorial|) atTop (𝓝 0) := by
    by_cases hu : NotUniform f
    · rw [sequences_eq]
      filter_upwards [OracleCount.AlmostSure.oracle_contents_ae hf.h1 hu hτ] with ω h _ B hB
      refine (h B (hB.mono fun n h => within_iff.mp h)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine tsum_congr fun k => ?_
      rw [occupied_eq, withCount_eq hn, OracleCount.borelMass, ite_eq_right k.succ_ne_zero]
      push_cast
      rfl
    · exact ae_of_all _ fun _ h => absurd h hu
  have h1 := OracleCount.AlmostSure.oracle_count_ae hf.h1 hτ
  rw [← sequences_eq] at h1
  filter_upwards [h1, h2] with ω h1 h2 B hB
  refine ⟨?_, fun hu => h2 hu B hB⟩
  simp only [occupied_eq]
  exact h1 B (hB.mono fun n h => within_iff.mp h)

/-- The least number of bins of a partition with loss within τ of the least. -/
def binsWithin (f : ℝ → ℝ) (X : Sample n) (τ : ℝ) : ℕ := sInf (Finset.card '' {B | Within f X τ B})

theorem binsWithin_eq (X : Sample n) (τ : ℝ) : binsWithin f X τ = OracleCount.Tolerance.leastBins f X τ := by
  unfold binsWithin OracleCount.Tolerance.leastBins
  congr 1
  ext k
  simp only [mem_image, mem_ofPred_eq, Within, isPartition_iff, loss_hist, oracle_eq]
  exact exists_congr fun B => by tauto

/-- **They are not needed.** Let f > 0 be a density in H¹[0,1] that is not uniform, τ_n > 0 and n^(2/3) τ_n → 0. The least
number of bins with a loss within τ_n of the least is of the order min((n/τ_n)^(1/5), n^(2/3)) in probability: for each
δ > 0 it lies between two multiples of this with probability at least 1 - δ, for all large n. The constants do not
depend on τ, and the lower one not on δ. -/
theorem few_suffice (hf : Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hu : NotUniform f) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, samples f n {X | ¬ (c * min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) ≤ binsWithin f X (τ n) ∧
        binsWithin f X (τ n) ≤ K * min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)))} ≤ ENNReal.ofReal δ := by
  obtain ⟨c, hc, h⟩ := OracleCount.Tolerance.needed_small_order hf.h1 h0 hu
  refine ⟨c, hc, fun δ hδ => ?_⟩
  obtain ⟨K, hK, h⟩ := h δ hδ
  refine ⟨K, hK, fun τ h1 h2 => ?_⟩
  filter_upwards [h τ h1 h2] with n ⟨E, _, hE, h3⟩
  have := OracleCount.GeneralPilot.sampleLaw_prob hf.h1 n
  simp only [samples_eq, binsWithin_eq]
  have h4 : {X | ¬ (c * min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) ≤ OracleCount.Tolerance.leastBins f X (τ n) ∧
      OracleCount.Tolerance.leastBins f X (τ n) ≤ K * min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)))} ⊆ Eᶜ :=
    fun X hX hXE => hX (h3 X hXE)
  refine (measure_mono h4).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ Eᶜ)]
  exact ENNReal.ofReal_le_ofReal hE

end Survey
