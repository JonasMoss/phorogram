import Penalised.FastKL
import SharpRisk.MassVar
import Mathlib.Tactic

/-! # An empty bin makes the expected likelihood loss infinite

With positive probability all observations lie in the first bin, whatever the rule is. If there is a
second bin, it is then empty and the Kullback-Leibler loss is infinite. So the expected loss is
infinite for every rule with at least two bins of width at least w > 0 (`mean_kl_top`). -/

open MeasureTheory Set InformationTheory
open scoped ENNReal
noncomputable section
namespace OracleCount.SmallClaims
open GeneralPilot SharpRisk
variable {n : ℕ} {w : ℝ} {f : ℝ → ℝ} {B : Bins} {X : Fin n → ℝ}

theorem law_pos (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) {l r : ℝ} (hl : 0 ≤ l)
    (hlr : l < r) (hr : r ≤ 1) : densLaw f (Ico l r) ≠ 0 := by
  intro h0
  have h1 := densLaw_Ico h.dens hl hlr.le hr
  rw [h.law_ext, measureReal_def, h0, ENNReal.toReal_zero, prim_sub h.dens.cont] at h1
  have h2 : 0 < ∫ x in l..r, ext f x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (h.dens.cont.intervalIntegrable _ _)
      (fun x hx => ?_) hlr
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩
    rw [ext_eq hx']; exact hf x hx'
  linarith

/-- An empty bin makes the loss infinite. -/
theorem kl_empty (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hB : FreePartition B)
    {e : ℝ × ℝ} (he : e ∈ B) (hz : sampleHeight X e.1 e.2 = 0) :
    klDiv (densLaw f) (densLaw (histogram X B)) = ∞ := by
  apply klDiv_of_not_ac
  intro hac
  obtain ⟨hl, hlr, hr⟩ := hB.proper e he
  apply law_pos h hf hl hlr hr
  apply hac
  rw [densLaw, withDensity_apply _ measurableSet_Ico]
  have eq : EqOn (fun x => ENNReal.ofReal (histogram X B x)) (fun _ => 0) (Ico e.1 e.2) := by
    intro x hx
    simp [hB.histogram_eq X he hx, hz]
  rw [setLIntegral_congr_fun measurableSet_Ico eq]
  simp

/-- With two bins and all observations close to 0, some bin is empty. -/
theorem exists_empty (hB : FreePartition B) (hw : ∀ e ∈ B, w ≤ e.2 - e.1) (h2 : 2 ≤ B.card)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) w) : ∃ e ∈ B, sampleHeight X e.1 e.2 = 0 := by
  obtain ⟨a, ha, ha'⟩ := hB.covers 0 ⟨le_rfl, zero_lt_one⟩
  have ha0 := le_antisymm ha'.1 (hB.proper a ha).1
  obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) a
  refine ⟨b, hb, ?_⟩
  have h1 : a.2 ≤ b.1 := by
    rcases hB.sep b hb a ha with h | h | h
    · exact (hne h).elim
    · have := hB.proper b hb; linarith [this.1, this.2.1]
    · exact h
  have hz (i : Fin n) : ¬ (b.1 ≤ X i ∧ X i < b.2) := fun hi => by
    linarith [(hX i).2, hw a ha, hi.1]
  simp [sampleHeight, sampleMass, hz]

/-- **Without mixing the expected likelihood loss is infinite.** Let f ∈ H¹[0,1] be a density that is
positive on [0,1] and let w > 0. Let E choose, for almost every sample, a partition of [0,1] into at
least two bins of width at least w. Then the mean Kullback-Leibler divergence from f to the histogram
is infinite. The rule need not be measurable: the lower integral is infinite. -/
theorem mean_kl_top (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hw : 0 < w)
    {E : (Fin n → ℝ) → Bins} (hE : ∀ᵐ X ∂sampleLaw f n,
      FreePartition (E X) ∧ (∀ e ∈ E X, w ≤ e.2 - e.1) ∧ 2 ≤ (E X).card) :
    (∫⁻ X, klDiv (densLaw f) (densLaw (histogram X (E X))) ∂sampleLaw f n) = ∞ := by
  have := h.prob
  have : IsProbabilityMeasure (sampleLaw f n) := by unfold sampleLaw iidLaw; infer_instance
  have hw1 : w ≤ 1 := by
    obtain ⟨X, h1, h2, -⟩ := hE.exists
    obtain ⟨e, he, -⟩ := h1.covers 0 ⟨le_rfl, zero_lt_one⟩
    have := h1.proper e he
    linarith [h2 e he, this.1, this.2.2]
  let S := univ.pi (fun _ : Fin n => Ico (0:ℝ) w)
  have hm : MeasurableSet S := (measurableSet_pi (countable_univ)).mpr
    (Or.inl fun _ _ => measurableSet_Ico)
  have hpos : sampleLaw f n S ≠ 0 := by
    unfold S sampleLaw iidLaw
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => law_pos h hf le_rfl hw hw1
  apply top_unique
  have htop : (∫⁻ X, S.indicator (fun _ => ∞) X ∂sampleLaw f n) = ∞ := by
    rw [lintegral_indicator hm, setLIntegral_const, ENNReal.top_mul hpos]
  refine htop.ge.trans (lintegral_mono_ae ?_)
  filter_upwards [hE] with X hx
  by_cases hX : X ∈ S
  · obtain ⟨e, he, hz⟩ := exists_empty hx.1 hx.2.1 hx.2.2 fun i => hX i (mem_univ i)
    rw [kl_empty h hf hx.1 he hz]
    exact le_top
  rw [indicator_of_notMem hX]
  exact bot_le

end OracleCount.SmallClaims
