import GeneralPilot.Excess
import FrequencyRule.Score

/-! # A constant added to a pilot changes no comparison

Every histogram of a sample in [0,1) integrates to one. So adding c to the pilot changes all squared
distances by the same amount, and the same partitions are nearly best (`near_shift`). In particular
the pilot f + c gives a best partition for f, although its squared distance to f is c²
(`shift_exact`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.SmallClaims
open GeneralPilot FrequencyRule
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f g : ℝ → ℝ}

theorem histogram_one (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) :
    ∫ x in (0:ℝ)..1, histogram X B x = 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (hB.integrate X (fun c _ => c) fun _ => continuous_const).2
  rw [h1]
  have h2 : ∑ e ∈ B, sampleMass X e.1 e.2 = 1 := by
    have := sum_bins hX hB fun _ => 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hn'.ne'] at this
    exact this
  rw [← h2]
  refine Finset.sum_congr rfl fun e he => ?_
  have := sub_pos.2 (hB.proper e he).2.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sampleHeight]; field_simp

/-- The change of the squared distance does not depend on the histogram. -/
theorem loss_shift (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B)
    (hg : MemLp g 2 unitVol) (c : ℝ) :
    histLoss (fun x => g x + c) X B = histLoss g X B + (2*c*(∫ x in (0:ℝ)..1, g x) - 2*c + c^2) := by
  have ii {φ : ℝ → ℝ} (hφ : Integrable φ unitVol) : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hφ
  have hH := histogram_memLp X B
  have i1 := ii (hH.sub hg).integrable_sq
  have i2 := ii (hH.integrable one_le_two)
  have i3 := ii (hg.integrable one_le_two)
  simp only [Pi.sub_apply] at i1
  unfold histLoss
  have e : ∀ x, (histogram X B x - (g x + c))^2 =
      (histogram X B x - g x)^2 + (2*c*g x - 2*c*histogram X B x + c^2) := fun x => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add i1 (((i3.const_mul _).sub (i2.const_mul _)).add
      intervalIntegrable_const), intervalIntegral.integral_add ((i3.const_mul _).sub (i2.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (i3.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, histogram_one hn hX hB,
    intervalIntegral.integral_const]
  simp

/-- **A constant changes nothing.** Let g be square integrable on [0,1] and let the observations lie
in [0,1). A partition is within τ of the best fit to g + c exactly when it is within τ of the best
fit to g. -/
theorem near_shift (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hg : MemLp g 2 unitVol) (c τ : ℝ) :
    PilotNear (fun x => g x + c) X B τ ↔ PilotNear g X B τ := by
  refine and_congr_right fun hB => forall₂_congr fun C hC => ?_
  rw [loss_shift hn hX hB hg, loss_shift hn hX hC hg]
  constructor <;> intro h <;> linarith

/-- **An accurate pilot is not needed.** The best partition for the pilot f + c has the oracle loss,
whatever c is. The squared distance of this pilot to f is c². -/
theorem shift_exact (hf : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (c : ℝ)
    (hB : PilotNear (fun x => f x + c) X B 0) :
    histLoss f X B = oracleLoss f X ∧ sqDist (fun x => f x + c) f = c^2 := by
  have h := (near_shift hn hX (h1_memLp hf) c 0).1 hB
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨B, h.1⟩⟩
  refine ⟨le_antisymm (le_ciInf fun C => by simpa using h.2 C.1 C.2)
    (ciInf_le (f := fun C : {C : Bins // FreePartition C} => histLoss f X C.1)
      ⟨0, by rintro _ ⟨C, rfl⟩; exact histLoss_nonneg _ _ _⟩ ⟨B, h.1⟩), by simp [sqDist]⟩

end OracleCount.SmallClaims
