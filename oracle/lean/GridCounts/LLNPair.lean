module
public import GridCounts.PathPair
public import GridCounts.LLNCenter
import GridCounts.GaussMean
import Mathlib.Tactic

/-! # Distant pairs of centered, clipped window statistics

For oracle/notes/ratio-one-general.md, §5, Step 4.
At each fixed score pair the two path integrals factor under the
ideal law. The event bound of Lemma 4 then controls the mixed moment
under the actual law, even when the scores are dependent.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

private theorem mean_signed {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {H : α → ℝ} {e M : ℝ}
    (htv : ∀ E, MeasurableSet E → |P.real E - Q.real E| ≤ e)
    (hm : Measurable H) (hb : ∀ z, |H z| ≤ M) (hM : 0 < M) :
    |(∫ z, H z ∂P) - ∫ z, H z ∂Q| ≤ 2 * M * e := by
  have hi (μ : Measure α) [IsProbabilityMeasure μ] : Integrable H μ :=
    (integrable_const M).mono' hm.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have h := mean_bounded (H := fun z => H z + M) (M := 2 * M) htv
    (hm.add measurable_const) (fun z => by linarith [(abs_le.mp (hb z)).1])
    (fun z => by linarith [(abs_le.mp (hb z)).2]) (by positivity)
  rw [integral_add (hi P) (integrable_const _),integral_add (hi Q) (integrable_const _)] at h
  simpa using h

theorem idealGap.centered_pair {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ}
    {l r a b C D δ ε δ' ε' e K : ℝ} {S : (Fin n → ℝ) → ScorePair}
    {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
    {L : Measure (LocalPoints × WindowPath a b)} [IsProbabilityMeasure L]
    {F : WindowPath l r × ℝ → ℝ} {G : WindowPath a b × ℝ → ℝ}
    (h : idealGap (densLaw f) n (Ico l r) (Ico a b) S e) (hs : Measurable S)
    (hj : StrongWindow f n l r C δ ε J) (hl : StrongWindow f n a b D δ' ε' L)
    (hK : 0 < K)
    (hmF : Measurable F) (hnF : ∀ z, 0 ≤ F z) (hbF : ∀ z, F z ≤ K)
    (hmG : Measurable G) (hnG : ∀ z, 0 ≤ G z) (hbG : ∀ z, G z ≤ K) :
    |∫ z, centered J.snd F (z.1.1.2,z.2.1) * centered L.snd G (z.1.2.2,z.2.2)
      ∂(((recordKernel J ∥ₖ recordKernel L) ∥ₖ (Kernel.id : Kernel ScorePair ScorePair)) ∘ₘ
        ((iidLaw (densLaw f) n).map (fun X => (windowPair (Ico l r) (Ico a b) X,S X))))| ≤
      2 * K ^ 2 * e := by
  let H := fun z : ((LocalPoints × WindowPath l r) × (LocalPoints × WindowPath a b)) × ScorePair =>
    centered J.snd F (z.1.1.2,z.2.1) * centered L.snd G (z.1.2.2,z.2.2)
  have hm : Measurable H :=
    ((measurable_centered J.snd hmF).comp (measurable_fst.fst.snd.prodMk measurable_snd.fst)).mul
      ((measurable_centered L.snd hmG).comp (measurable_fst.snd.snd.prodMk measurable_snd.snd))
  have hb (z) : |H z| ≤ K ^ 2 := by
    unfold H
    rw [abs_mul,sq]
    exact mul_le_mul (abs_centered_le J.snd hmF hnF hbF _)
      (abs_centered_le L.snd hmG hnG hbG _) (abs_nonneg _) hK.le
  let μ := iidLaw (densLaw f) n
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hs.aemeasurable).mpr inferInstance
  have hi : Integrable H ((J.prod L).prod (μ.map S)) :=
    (integrable_const (K ^ 2)).mono' hm.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hz : (∫ z, H z ∂(J.prod L).prod (μ.map S)) = 0 := by
    rw [integral_prod_symm H hi]
    have hz' (s : ScorePair) : (∫ v, H (v,s) ∂J.prod L) = 0 := by
      refine (integral_prod_mul (μ := J) (ν := L) (fun v => centered J.snd F (v.2,s.1))
        (fun v => centered L.snd G (v.2,s.2))).trans ?_
      rw [integral_centered_snd J hmF hnF hbF,zero_mul]
    simp only [hz',integral_zero]
  have hJ : IsMarkovKernel (recordKernel J) := by unfold recordKernel; infer_instance
  have hL : IsMarkovKernel (recordKernel L) := by unfold recordKernel; infer_instance
  have hw : Measurable (fun X => (windowPair (Ico l r) (Ico a b) X,S X)) :=
    (measurable_windowPair measurableSet_Ico measurableSet_Ico).prodMk hs
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hw.aemeasurable).mpr inferInstance
  have ht := mean_signed (h.path_pair hs hj hl) hm hb (by positivity)
  rw [hz,sub_zero] at ht
  exact ht

end OracleCount.GridCone
