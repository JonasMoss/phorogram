module
public import Penalised.FastRawTransfer
import Mathlib.Tactic

/-! Deterministic bounds for the integral assigned to selected bins.
The covering intervals may overlap and need only cover the part of each
selected bin that meets the support of the weight. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointCover
open MeasureTheory Real Set Filter

variable {D H : Bins} {e : ℝ × ℝ} {p q M m : ℝ} {f : ℝ → ℝ}
    {ι : Type*} {J : Finset ι} {l r : ι → ℝ}

theorem integrable (hf : RawTransfer.Weight p q M f) :
    IntegrableOn f (Icc (0:ℝ) 1) := by
  have hc : IntegrableOn (fun _ => M) (Icc (0:ℝ) 1) := integrableOn_const
  refine Integrable.mono' hc hf.meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (norm_eq_abs _).trans_le (hf.bound x hx)

theorem on_bin (hd : FreePartition D) (hf : RawTransfer.Weight p q M f) (he : e ∈ D) :
    IntervalIntegrable f volume e.1 e.2 := by
  obtain ⟨hl,hw,hr⟩ := hd.proper _ he
  apply IntegrableOn.intervalIntegrable
  rw [uIcc_of_le hw.le]
  exact (integrable hf).mono_set (Icc_subset_Icc hl hr)

theorem nonneg (hd : FreePartition D) (hf : RawTransfer.Weight p q M f) (he : e ∈ D) :
    0 ≤ ∫ x in e.1..e.2, f x := by
  obtain ⟨hl,hw,hr⟩ := hd.proper _ he
  exact intervalIntegral.integral_nonneg hw.le fun x hx => hf.pos x (Icc_subset_Icc hl hr hx)

theorem single (hd : FreePartition D) (hf : RawTransfer.Weight p q M f) (he : e ∈ D) :
    (∫ x in e.1..e.2, f x) ≤ M * (e.2-e.1) := by
  obtain ⟨hl,hw,hr⟩ := hd.proper _ he
  refine (intervalIntegral.integral_mono_on hw.le (on_bin hd hf he)
    (intervalIntegrable_const (c := M)) (fun x hx =>
      (le_abs_self _).trans (hf.bound x (Icc_subset_Icc hl hr hx)))).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem total (hd : FreePartition D) (hf : RawTransfer.Weight p q M f) :
    (∑ e ∈ D, ∫ x in e.1..e.2, f x) = ∫ x in (0:ℝ)..1, f x := by
  apply sum_integral_eq hd
  apply IntegrableOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact integrable hf

theorem total_piece (hd : FreePartition D) (hf : RawTransfer.Weight p q M f)
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
    (∑ e ∈ D, ∫ x in e.1..e.2, f x) = ∫ x in p..q, f x := by
  have he : (Icc p q).indicator f = f :=
    indicator_eq_self.mpr (fun x hx => hf.supp x hx)
  rw [total hd hf,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hpq,← integral_Icc_eq_integral_Ioc]
  conv_lhs => rw [← he, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc hp hq)]

/-- The price of one covering interval, allowing empty intervals and
intervals extending beyond either endpoint of the density domain. -/
theorem interval {a b : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m) (hab : b-a ≤ m) :
    (∫ x in (0:ℝ)..1, (Icc a b).indicator (fun _ => M) x) ≤ M*m := by
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator measurableSet_Icc,
    setIntegral_const,smul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_right).trans ?_) hM
  rw [volume_real_Icc]
  exact max_le hab hm

/-- Charge all covered mass to the intervals. Each interval is integrated
only once, even if it crosses many partition bins. -/
theorem cover (hd : FreePartition D) (hsub : H ⊆ D) (hf : RawTransfer.Weight p q M f)
    (hm : 0 ≤ m) (hl : ∀ i ∈ J, r i - l i ≤ m)
    (hc : ∀ e ∈ H, ∀ x ∈ Icc e.1 e.2 ∩ Icc p q, ∃ i ∈ J, x ∈ Icc (l i) (r i)) :
    (∑ e ∈ H, ∫ x in e.1..e.2, f x) ≤ M * m * J.card := by
  have hM := (abs_nonneg _).trans (hf.bound 0 ⟨le_rfl,zero_le_one⟩)
  let g := fun i => (Icc (l i) (r i)).indicator (fun _ => M)
  have hi (i : ι) : Integrable (g i) :=
    (integrableOn_const (s := Icc (l i) (r i))).integrable_indicator measurableSet_Icc
  have hn (x : ℝ) (i : ι) (_ : i ∈ J) : 0 ≤ g i x := indicator_nonneg (fun _ _ => hM) _
  have hg := integrable_finsetSum J (f := g) fun i _ => hi i
  calc
    _ ≤ ∑ e ∈ H, ∫ x in e.1..e.2, ∑ i ∈ J, g i x := by
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨ha,hw,hb⟩ := hd.proper e (hsub he)
      refine intervalIntegral.integral_mono_on hw.le (on_bin hd hf (hsub he))
        hg.intervalIntegrable (fun x hx => ?_)
      by_cases hz : f x = 0
      · rw [hz]
        exact Finset.sum_nonneg (hn x)
      obtain ⟨i,hi',hx'⟩ := hc e he x ⟨hx,hf.supp x hz⟩
      refine le_trans ?_ (Finset.single_le_sum (hn x) hi')
      rw [show g i x = M from indicator_of_mem hx' _]
      exact (le_abs_self _).trans (hf.bound x (Icc_subset_Icc ha hb hx))
    _ ≤ ∑ e ∈ D, ∫ x in e.1..e.2, ∑ i ∈ J, g i x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ =>
        intervalIntegral.integral_nonneg (hd.proper e he).2.1.le
          fun x _ => Finset.sum_nonneg (hn x)
    _ = ∑ i ∈ J, ∫ x in (0:ℝ)..1, g i x := by
      rw [sum_integral_eq hd hg.intervalIntegrable,
        intervalIntegral.integral_finsetSum (f := g) (fun i _ => (hi i).intervalIntegrable)]
    _ ≤ ∑ _ ∈ J, M*m := Finset.sum_le_sum fun i hj => interval hM hm (hl i hj)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end OracleCount.Penalised.Extreme.Fast.EndpointCover
