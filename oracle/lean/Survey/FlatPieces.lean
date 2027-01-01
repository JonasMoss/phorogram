import Survey.Basic
import StepCounts.TreeLaw
import StepCounts.Asymptotics

/-! # The uniform density

Theorem 8.7 of oracle/survey.md, and the remark on flat pieces in section 7. For the uniform density a best partition
exists, and there are many.

* `flat_best`: all best histograms are the flat one, and their partitions have no empty bins. So the number of occupied
  bins is the number of bins.
* `birthdays`: there is one finest best partition, and its number of bins has the birthday law.
* `flat_numbers`: the least number of bins of a best partition is one, and the greatest has a mean of about √(πn/2). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount
variable {n : ℕ} {f : ℝ → ℝ} {X : Sample n} {B : Bins}

/-- The uniform density on [0,1]. -/
def uniform : ℝ → ℝ := fun _ => 1

/-- B is a best partition: no partition has a smaller loss. -/
def BestPartition (f : ℝ → ℝ) (X : Sample n) (B : Bins) : Prop :=
  IsPartition B ∧ ∀ D, IsPartition D → loss f (hist X B) ≤ loss f (hist X D)

/-- B is a finest best partition: every edge of every best partition is an edge of B. -/
def Finest (f : ℝ → ℝ) (X : Sample n) (B : Bins) : Prop :=
  BestPartition f X B ∧ ∀ D, BestPartition f X D → ∀ e ∈ D, (∃ b ∈ B, b.1 = e.1) ∧ ∃ b ∈ B, b.2 = e.2

/-- The numbers of bins of the best partitions. -/
def bestNumbers (f : ℝ → ℝ) (X : Sample n) : Set ℕ := Finset.card '' {B | BestPartition f X B}

/-! ## The definitions of the library -/

theorem uniform_samples (n : ℕ) : samples uniform n = iidLaw uniformLaw n := by
  have : law (Icc 0 1) uniform = uniformLaw := by
    simp only [law, uniform, ENNReal.ofReal_one, uniformLaw, restrict_Ico_eq_restrict_Icc]
    exact withDensity_one
  simp only [samples, this]; rfl

theorem bestPartition_iff : BestPartition f X B ↔ IsBest f X B := by
  simp only [BestPartition, IsBest, isPartition_iff, loss_hist]

theorem finest_iff : Finest f X B ↔ IsFinest f X B := by
  simp only [Finest, IsFinest, bestPartition_iff]

/-- The least loss is zero. -/
theorem flat_zero (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (h : BestPartition uniform X B) :
    loss uniform (hist X B) = 0 := by
  obtain ⟨D, h1, h2, -⟩ := meetings_attained hn hX
  have h3 := h.2 D (isPartition_iff.mpr h1)
  rw [loss_hist uniform X D] at h3
  exact le_antisymm (h3.trans_eq h2) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)

/-! ## The theorems -/

/-- **All best histograms are the flat one**, for n ≥ 1 observations in [0,1). And no bin of a best
partition is empty. -/
theorem flat_best (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (h : BestPartition uniform X B) :
    (∀ x ∈ Ico (0:ℝ) 1, hist X B x = 1) ∧ ∀ e ∈ B, 0 < count X e := by
  have hB := isPartition_iff.mp h.1
  have key (e) (he : e ∈ B) : sampleHeight X e.1 e.2 = 1 := by
    obtain ⟨h0, h1, h2⟩ := hB.proper e he
    have hi := (hB.integrate X (fun c _ => (c - 1)^2) fun _ => continuous_const).1
    have h3 : ∫ x in e.1..e.2, (histogram X B x - 1)^2 ≤ 0 := by
      rw [← flat_zero hn hX h, loss, hist_eq]
      exact intervalIntegral.integral_mono_interval h0 h1.le h2 (.of_forall fun _ => sq_nonneg _) hi
    have h4 : ∫ x in e.1..e.2, (histogram X B x - 1)^2 = (e.2 - e.1) * (sampleHeight X e.1 e.2 - 1)^2 := by
      rw [intervalIntegral.integral_of_le h1.le, ← integral_Ico_eq_integral_Ioc,
        setIntegral_congr_fun (g := fun _ => (sampleHeight X e.1 e.2 - 1)^2) measurableSet_Ico
          fun x hx => by simp only [hB.histogram_eq X he hx],
        setIntegral_const, Real.volume_real_Ico_of_le h1.le, smul_eq_mul]
    have h5 : (sampleHeight X e.1 e.2 - 1)^2 = 0 := by nlinarith [sq_nonneg (sampleHeight X e.1 e.2 - 1)]
    linarith [pow_eq_zero_iff two_ne_zero |>.mp h5]
  refine ⟨fun x hx => ?_, fun e he => Nat.pos_of_ne_zero fun h0 => ?_⟩
  · obtain ⟨e, he, hxe⟩ := hB.covers x hx
    rw [hist_eq, hB.histogram_eq X he hxe, key e he]
  · have := key e he
    rw [sampleHeight, ← count_eq, h0] at this
    simp at this

/-- **Birthdays** (Theorem 8.7). Take n ≥ 1 observations from the uniform density. Almost surely there is exactly one
finest best partition. It has r bins, all of them occupied, with probability r n(n-1)⋯(n-r+1)/n^(r+1), for 1 ≤ r ≤ n. -/
theorem birthdays (hn : 0 < n) : (∀ᵐ X ∂samples uniform n, ∃! B, Finest uniform X B) ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ n → (samples uniform n).real {X | ∃ B, Finest uniform X B ∧ B.card = r} =
      r * n.descFactorial r / (n:ℝ)^(r+1) := by
  simp only [uniform_samples, finest_iff]
  exact ⟨finest_ae hn, fun r h1 h2 => (bins_count_trees h1 h2).2⟩

/-- **The least and the greatest number of bins.** For the uniform density and n ≥ 1, almost surely some best partition
has one bin, and there is a greatest number of bins of a best partition. The mean of the greatest number, divided by
√n, tends to √(π/2). -/
theorem flat_numbers : (∀ n : ℕ, 0 < n → ∀ᵐ X ∂samples uniform n,
      IsLeast (bestNumbers uniform X) 1 ∧ IsGreatest (bestNumbers uniform X) (sSup (bestNumbers uniform X))) ∧
    Tendsto (fun n : ℕ => (∫ X, ((sSup (bestNumbers uniform X) : ℕ) : ℝ) ∂samples uniform n) / √n) atTop
      (𝓝 √(Real.pi / 2)) := by
  have key {n : ℕ} (hn : 0 < n) : ∀ᵐ X ∂samples uniform n, IsLeast (bestNumbers uniform X) 1 ∧
      IsGreatest (bestNumbers uniform X) (maxCount flat X) := by
    rw [uniform_samples]
    filter_upwards [uniform_ae n] with X ⟨hX, hg⟩
    have e : maxCount flat X = (meetTimes (unitCell X) n).card := (uniform_greatest hn hX hg).csSup_eq
    have hone : BestPartition uniform X {(0,1)} := by
      have h1 : IsPartition {((0:ℝ),(1:ℝ))} := ⟨by simp, fun x hx => ⟨(0,1), by simpa using hx, by simp⟩⟩
      refine ⟨h1, fun D _ => le_of_eq_of_le ?_ (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)⟩
      have h2 : count X (0,1) = n := by simp [count, hX, Finset.filter_true_of_mem]
      have hn' : (n:ℝ) ≠ 0 := by positivity
      rw [loss, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
        setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ico fun x hx => ?_, integral_zero]
      simp only [hist, Finset.sum_singleton, indicator_of_mem hx, h2, uniform]
      field_simp; simp
    refine ⟨⟨⟨_, hone, by simp⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨B, hB, rfl⟩
      obtain ⟨e, ⟨he, -⟩, -⟩ := hB.1.cover 0 (by simp)
      exact Finset.card_pos.mpr ⟨e, he⟩
    · obtain ⟨B, hB, -⟩ := exists_finest hn hX
      exact ⟨B, bestPartition_iff.mpr hB.1, by rw [e, finest_card hn hX hB]⟩
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : B.card = OracleCount.occupied X B := by
        rw [OracleCount.occupied, Finset.filter_true_of_mem]
        intro d hd
        rw [← count_eq]
        have := (flat_best hn hX hB).2 d hd
        positivity
      rw [h1, e]
      refine occupied_le_meetings hn hX le_rfl (fun i j hj => abs_pos.mpr (sub_ne_zero.mpr (hg i j hj)))
        (isPartition_iff.mp hB.1) ?_
      have := flat_zero hn hX hB
      rw [loss_hist] at this
      rw [zero_pow two_ne_zero]; exact this.le
  refine ⟨fun n hn => (key hn).mono fun X h => ⟨h.1, by rw [h.2.csSup_eq]; exact h.2⟩, ?_⟩
  refine uniform_oracle_mean_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← uniform_samples]
  congr 1
  exact integral_congr_ae ((key hn).mono fun X h => by simp only [h.2.csSup_eq])

end Survey
