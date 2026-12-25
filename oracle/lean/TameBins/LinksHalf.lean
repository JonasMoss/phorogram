module

public import TameBins.LinksLine
public import TameBins.LinksUnit
public import H1Counts.Counts

/-!
# The unit interval: the same counts as in `H1Counts`

`OracleCount.loCount` and `hiCount` use partitions of [0,1) into bins [l,r), without a choice at
the knots, and the integrated squared error. If `f²` is integrable, no two observations are equal
and none is 1, then they are `least` and `greatest`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss)
open OracleCount (Bins LineFit lineLoss binValue occupied FreePartition histLoss histogram
  oracleCounts loCount hiCount)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {m : ℕ} {B : Bins}

/-- Partitions of [0,1) are finite sets of bins that contain all observations. -/
theorem partition_fit (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (h : FreePartition B) :
    LineFit X B ∧ ∀ e ∈ B, e.1 ∈ Icc (0 : ℝ) 1 ∧ e.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨fun e he => (h.proper e he).2.1, h.sep, fun k => h.covers _ (hX k)⟩, fun e he => by
    obtain ⟨h1, h2, h3⟩ := h.proper e he
    exact ⟨⟨h1, h2.le.trans h3⟩, ⟨h1.trans h2.le, h3⟩⟩⟩

/-- For `f` that vanishes outside [0,1] the two integrated squared errors agree. -/
theorem histLoss_line (h0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → f x = 0) (h : FreePartition B) :
    histLoss f X B = lineLoss f X B := by
  rw [histLoss, lineLoss, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [h0 x hx, OracleCount.histogram_eq_zero fun e he hxe => hx ?_]
  · simp
  · obtain ⟨h1, -, h3⟩ := h.proper e he
    exact ⟨h1.trans hxe.1, hxe.2.le.trans h3⟩

/-- Knots that count strictly to the left give a partition of [0,1). -/
theorem exists_partition (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) {s : List Knot}
    (h : IsHist (Icc 0 1) X s) (hl : ∀ p ∈ s, p.2 = below X p.1) (f : ℝ → ℝ) :
    ∃ B, FreePartition B ∧ ∑ e ∈ B, binValue f X e.1 e.2 = loss f n s ∧
      occupied X B = (contents s).length := by
  obtain ⟨t, h1, h2, h3, h4, h5, h6⟩ := h.pad (f := f) (a := 0) (b := 1) (by simp) (by simp)
    fun x hx => hx
  have ht : ∀ p ∈ t, p.2 = below X p.1 := by
    intro p hp
    rcases h6 p hp with h | rfl | rfl
    · exact hl p h
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => ?_)).symm
      exact not_lt.2 (hX i).1
    · simp only [below]
      rw [Finset.filter_true_of_mem fun i _ => (hX i).2]; simp
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := h1.exists_bins ht f
  exact ⟨B, ⟨fun e he => ⟨(b2 e he).1.1, b1.proper e he, (b2 e he).2.2⟩, by simp, b1.sep,
    fun x hx => b5 _ _ h2 h3 x hx⟩, b3.trans h4, b4.trans (by rw [h5])⟩

/-- **The counts on [0,1]** are those of `H1Counts`, for samples in [0,1) without ties. Only the
values of `f` on [0,1] matter, and `f` need not be continuous. -/
theorem lengths_half (hf : IntegrableOn f (Icc 0 1))
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Icc 0 1)) (hX : Function.Injective X)
    (hX' : ∀ i, X i ∈ Ico (0 : ℝ) 1) :
    List.length '' best f (Icc 0 1) X = oracleCounts f X := by
  -- replace `f` by zero outside [0,1]
  let g := (Icc (0 : ℝ) 1).indicator f
  have hg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x := fun x hx => (indicator_of_mem hx f).symm
  have hg0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → g x = 0 := fun x hx => indicator_of_notMem hx f
  have i1 : Integrable g := (integrable_indicator_iff measurableSet_Icc).2 hf
  have i2 : Integrable fun x => g x ^ 2 := by
    have e : (fun x => g x ^ 2) = (Icc (0 : ℝ) 1).indicator fun x => f x ^ 2 := by
      ext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [← hg x hx, indicator_of_mem hx]
      · rw [hg0 x hx, indicator_of_notMem hx]; simp
    rw [e]; exact (integrable_indicator_iff measurableSet_Icc).2 hf2
  have hh (B : Bins) : histLoss f X B = histLoss g X B :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      simp only [hg x hx]
  have ho : oracleCounts f X = oracleCounts g X := by simp only [oracleCounts, hh]
  rw [best_congr ordConnected_Icc hg, ho]
  ext m
  rw [lengths_eq_bins (P := FreePartition) (l := histLoss g X) i1 ordConnected_Icc
    ⟨0, by simp⟩ hX (fun i _ => ⟨1, by simp, (hX' i).2⟩) (∫ x, g x ^ 2)
    (fun B h => partition_fit hX' h)
    (fun B h => by rw [histLoss_line hg0 h, (partition_fit hX' h).1.loss_eq i1 i2])
    (fun s h h' => exists_partition hX' h h' g)]
  simp only [oracleCounts, mem_ofPred_eq, and_assoc]

/-- **The least and the greatest count on [0,1]** are those of `H1Counts`. -/
theorem counts_half (hf : IntegrableOn f (Icc 0 1))
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Icc 0 1)) (hX : Function.Injective X)
    (hX' : ∀ i, X i ∈ Ico (0 : ℝ) 1) :
    (least f (Icc 0 1) X : ℝ) = loCount f X ∧ (greatest f (Icc 0 1) X : ℝ) = hiCount f X := by
  obtain ⟨k, hk, h1⟩ := OracleCount.loCount_least f X
  obtain ⟨l, hl, h2⟩ := OracleCount.hiCount_greatest f X
  rw [least, greatest, lengths_half hf hf2 hX hX', h1, h2, hk.csInf_eq, hl.csSup_eq]
  exact ⟨rfl, rfl⟩

/-- For a density on [0,1] with integrable square they agree for almost every sample. -/
theorem ae_half (hf : FreeCuts.IsDensity f) (hf2 : IntegrableOn (fun x => f x ^ 2) (Icc 0 1))
    (n : ℕ) : ∀ᵐ X ∂samples f n,
      (least f (Icc 0 1) X : ℝ) = loCount f X ∧ (greatest f (Icc 0 1) X : ℝ) = hiCount f X := by
  have h1 : ∀ᵐ x : ℝ, f x ≠ 0 → x ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx h
    have : x ∈ Icc (0 : ℝ) 1 := by by_contra hc; exact h (hf.outside x hc)
    exact ⟨this.1, this.2.lt_of_ne hx⟩
  filter_upwards [ae_injective f n, ae_samples (unit_density hf) n h1] with X hX hX'
  exact counts_half hf.integrable.integrableOn hf2 hX hX'

/-- For a density on [0,1] with a square integrable derivative they agree for almost every sample.
Here `f` may be any continuous function outside [0,1]. -/
theorem ae_half_dens {g : ℝ → ℝ} (hf : OracleCount.Dens f g) (n : ℕ) :
    ∀ᵐ X ∂OracleCount.iidLaw (OracleCount.densLaw f) n,
      (least f (Icc 0 1) X : ℝ) = loCount f X ∧ (greatest f (Icc 0 1) X : ℝ) = hiCount f X := by
  filter_upwards [hf.reg n] with X h1
  have h2 : Function.Injective X := fun i j e => h1.inj (congrArg (OracleCount.prim f) e)
  exact counts_half hf.cont.continuousOn.integrableOn_Icc
    (hf.cont.pow 2).continuousOn.integrableOn_Icc h2 fun i => ⟨(h1.mem i).1.le, (h1.mem i).2⟩

end TameBins
