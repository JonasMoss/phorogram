module
public import Penalised.Rate
import Mathlib.Tactic

/-! Exact centering of the tilted empirical criterion, including the finite-sample
variance weight. The common centering term is integrable and independent of the cuts. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {B : Bins} {l r : ℝ}

def empiricalIntegral (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  (∑ i, if l ≤ X i ∧ X i < r then f (X i) else 0) / n

def cellAverage (f : ℝ → ℝ) (l r : ℝ) : ℝ := (∫ x in l..r, f x) / (r-l)

def cellBias (f : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ x in l..r, (f x - cellAverage f l r)^2

def cellNoise (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  (r-l) * (sampleHeight X l r - cellAverage f l r)^2

/-- Subtract the population residual integral against f, equal to the squared bias. -/
def cellCross (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  empiricalIntegral (fun x => f x - cellAverage f l r) X l r - cellBias f l r

def empiricalCell (f : ℝ → ℝ) (X : Fin n → ℝ) (price q l r : ℝ) : ℝ :=
  n * ((1+q)*cellBias f l r - (1-q)*cellNoise f X l r + 2*cellCross f X l r) +
    price * sampleHeight X l r * (1 - sampleMass X l r)

def empiricalBase (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  2 * (∑ i, f (X i)) - n * (∫ x in (0:ℝ)..1, f x ^ 2)

theorem empirical_support (hf : H1Density f) (n : ℕ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ∈ Ico (0:ℝ) 1 := by
  have := hf.prob
  have hx : ∀ᵐ x ∂densLaw f, x ∈ Ico (0:ℝ) 1 := by
    unfold densLaw
    apply (withDensity_absolutelyContinuous _ _).ae_le
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ico
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae hx

theorem empiricalBase_int (hf : H1Density f) (n : ℕ) :
    Integrable (empiricalBase f (n := n)) (iidLaw (densLaw f) n) := by
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  have hi (i : Fin n) : Integrable (fun X : Fin n → ℝ => f (X i)) (iidLaw (densLaw f) n) := by
    have he : Integrable (fun X : Fin n → ℝ => ext f (X i)) (iidLaw (densLaw f) n) := by
      apply (integrable_const M).mono' ((hf.dens.cont.comp (continuous_apply i)).aestronglyMeasurable)
      filter_upwards [empirical_support hf n] with X hX
      exact hM _ (Ico_subset_Icc_self (hX i))
    apply he.congr
    filter_upwards [empirical_support hf n] with X hX
    exact ext_eq (Ico_subset_Icc_self (hX i))
  exact ((integrable_finsetSum _ (fun i _ => hi i)).const_mul 2).sub (integrable_const _)

private theorem sq_cell (hf : H1Density f) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (c : ℝ) :
    (∫ x in l..r, (f x - c)^2) =
      (∫ x in l..r, f x ^ 2) - 2*c*((r-l)*cellAverage f l r) + (r-l)*c^2 := by
  have h : ContinuousOn f (uIcc l r) := hf.ac.continuousOn.mono (by
    rw [uIcc_of_le hlr.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr)
  have h1 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (h.pow 2).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => 2*c*f x) volume l r :=
    (continuousOn_const.mul h).intervalIntegrable
  rw [cellAverage,mul_div_cancel₀ _ (sub_pos.mpr hlr).ne', ← intervalIntegral.integral_const_mul,
    ← smul_eq_mul (r-l), ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub h1 h2,
    ← intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const]
  congr 1; ext x; ring

theorem cellCross_eq (f : ℝ → ℝ) (X : Fin n → ℝ) (hlr : l < r) :
    cellCross f X l r = empiricalIntegral f X l r - cellAverage f l r *
      ((r-l)*sampleHeight X l r) - cellBias f l r := by
  rw [height_mass X hlr]
  unfold cellCross empiricalIntegral sampleMass
  congr 1
  rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem empiricalCell_eq (hf : H1Density f) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    (X : Fin n → ℝ) (price q : ℝ) :
    empiricalCell f X price q l r =
    n * (2*empiricalIntegral f X l r - (∫ x in l..r, f x^2) -
      (r-l)*sampleHeight X l r ^ 2 + q * (∫ x in l..r, (f x - sampleHeight X l r)^2)) +
      price * sampleHeight X l r * (1 - sampleMass X l r) := by
  rw [empiricalCell,cellCross_eq f X hlr,cellBias,cellNoise,sq_cell hf hl hr hlr,
    sq_cell hf hl hr hlr]
  ring

theorem empiricalIntegral_sum (f : ℝ → ℝ) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hb : FreePartition B) :
    (∑ e ∈ B, empiricalIntegral f X e.1 e.2) = (∑ i, f (X i)) / n := by
  unfold empiricalIntegral
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨e, he, hx⟩ := hb.covers _ (hX i)
  rw [Finset.sum_eq_single_of_mem e he, ite_eq_left (show e.1 ≤ X i ∧ X i < e.2 from hx)]
  intro d hd hne
  exact ite_eq_right fun hdx => Set.disjoint_left.mp (hb.disjoint hd he hne) hdx hx

theorem histLoss_ise (hf : H1Density f) (X : Fin n → ℝ) (hb : FreePartition B) :
    histLoss f X B = ise f X B := by
  rw [histLoss_ext, hb.histLoss_cont X hf.dens.cont]
  unfold lossOf binLossOf ise
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hlr,hr⟩ := hb.proper e he
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hlr.le] at hx
  simp only [ext_eq (Icc_subset_Icc hl hr hx)]

theorem empirical_sum (hf : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hb : FreePartition B) (price q : ℝ) :
    (∑ e ∈ B, empiricalCell f X price q e.1 e.2) =
      empiricalBase f X - lsScore X price B + q*n*histLoss f X B := by
  have he : (n:ℝ) * ((∑ i, f (X i)) / n) = ∑ i, f (X i) := by
    by_cases hn : n = 0
    · subst n; simp
    exact mul_div_cancel₀ _ (by exact_mod_cast hn)
  have hi : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    (hf.ac.continuousOn.pow 2).intervalIntegrable
  rw [Finset.sum_congr (s₂ := B) rfl (fun e hm =>
    empiricalCell_eq hf (hb.proper e hm).1 (hb.proper e hm).2.2 (hb.proper e hm).2.1 X price q)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    empiricalIntegral_sum f hX hb, sum_integral_eq hb hi, histLoss_ise hf X hb]
  unfold empiricalBase lsScore energy weight ise
  simp only [mul_assoc price, ← Finset.mul_sum]
  linear_combination 2 * he

end OracleCount.Penalised
