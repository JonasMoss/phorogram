module

public import PseudoRegular.Averages
public import SharpRisk.Weak
import Mathlib.Tactic

/-! The regional sum has the same limit along every vanishing-mesh family.
Use Pratt's lemma with the cost of the fixed intensity one as majorant. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {B : Bins}

theorem avg_nonneg (hg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hb : FreePartition B)
    {e} (he : e ∈ B) : 0 ≤ avg f e :=
  div_nonneg (cell_nonneg hg hb he) (sub_nonneg.mpr (hb.proper _ he).2.1.le)

theorem regionSum_integral (h : H1Density f) (hb : FreePartition B) :
    (∫ x, regional (avg (energy f) (atBin B x)) (avg f (atBin B x)) ∂base) = regionSum f B := by
  rw [(step_integral hb (fun e => regional (avg (energy f) e) (avg f e))).2]
  refine Finset.sum_congr rfl fun e he => ?_
  have hw := sub_pos.mpr (hb.proper _ he).2.1
  rw [← regional_scale (avg_nonneg (f := energy f) (fun _ _ => sq_nonneg _) hb he)
    (avg_nonneg h.nonneg hb he) hw.le]
  unfold avg
  rw [mul_div_cancel₀ _ hw.ne',mul_div_cancel₀ _ hw.ne']

theorem base_int (hg : IntervalIntegrable f volume 0 1) : Integrable f base := by
  change IntegrableOn f (Ico (0:ℝ) 1)
  rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
  exact hg.1

theorem regionSum_limit (h : H1Density f) {P : ℕ → Bins}
    (hb : ∀ n, FreePartition (P n)) (hm : Fine P) :
    Tendsto (fun n => regionSum f (P n)) atTop (𝓝 (limitingC f)) := by
  let A := fun n x => avg (energy f) (atBin (P n) x)
  let M := fun n x => avg f (atBin (P n) x)
  have ha : IntervalIntegrable (energy f) volume 0 1 := h.sq
  have hp := int_density h
  have ia (n) : Integrable (A n) base := (step_integral (hb n) (avg (energy f))).1
  have im (n) : Integrable (M n) base := (step_integral (hb n) (avg f)).1
  have la := avg_limit hb hm ha
  have lm := avg_limit hb hm hp
  have nn (n) : ∀ᵐ x ∂base, 0 ≤ A n x ∧ 0 ≤ M n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have he := (atBin_spec (hb n) hx).1
    exact ⟨avg_nonneg (fun _ _ => sq_nonneg _) (hb n) he, avg_nonneg h.nonneg (hb n) he⟩
  have goal : (∫ x, localCost f x ∂base) = limitingC f := by
    rw [base,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,localCost_eq h]
  simp_rw [← regionSum_integral h (hb _), ← goal]
  refine SharpRisk.pratt (φ := fun n x => regional (A n x) (M n x))
    (G := fun n x => A n x / 12 + M n x) (G' := fun x => energy f x / 12 + f x)
    (μ := base) (φ' := localCost f) ?_ (fun n => ((ia n).div_const _).add (im n))
    (((base_int ha).div_const _).add (base_int hp)) ?_ ?_ ?_ ?_ ?_
  · exact fun n => (step_integral (hb n) (fun e =>
      regional (avg (energy f) e) (avg f e))).1.aestronglyMeasurable
  · exact fun n => (nn n).mono fun x hx => regional_nonneg hx.1 hx.2
  · intro n
    filter_upwards [nn n] with x hx
    simpa [charge] using regional_le hx.1 hx.2 one_pos
  · filter_upwards [la,lm] with x hx hy
    exact (regional_cont.tendsto _).comp (hx.prodMk_nhds hy)
  · filter_upwards [la,lm] with x hx hy
    exact (hx.div_const _).add hy
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [integral_add ((ia n).div_const _) (im n),integral_add ((base_int ha).div_const _)
      (base_int hp),integral_div,integral_div]
    unfold A M
    rw [int_avg (hb n) ha,int_avg (hb n) hp]

end OracleCount.PseudoRegular
