module

public import Information.Design

@[expose] public section

/-! A measurable finite-alphabet encoding of a best fit in each finite menu. -/
open MeasureTheory Set
namespace OracleCount.Information
open SharpRisk GeneralPilot
noncomputable section
variable {n k G : ℕ} {f : ℝ → ℝ} {budget risk : ℝ}

/-- Use the globally continuous extension for the bin integrals. -/
private theorem histogram_identity (hf : H1Density f) {B : Bins} (hb : FreePartition B)
    (X : Fin n → ℝ) : lossOf f X B = histLoss f X B := by
  rw [← histLoss_ext f X B, hb.histLoss_cont X hf.dens.cont]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hlr,hr⟩ := hb.proper e he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr.le]
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

private theorem choose_min {Ω : Type} [MeasurableSpace Ω] (hk : 0 < k)
    (S : Ω × Fin k → ℝ) (hs : Measurable S) :
    ∃ y : Ω → Fin k, Measurable y ∧ ∀ X i, S (X,y X) ≤ S (X,i) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat (Fin k)
  have h (X : Ω) : ∃ j, ∀ i, S (X,u j) ≤ S (X,i) := by
    obtain ⟨i,hi⟩ := Finite.exists_min (fun i => S (X,i))
    obtain ⟨j,rfl⟩ := hu i
    exact ⟨j,hi⟩
  have hN : Measurable (fun X => Nat.find (h X)) := measurable_find h fun j => by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (hs.comp (measurable_id.prodMk measurable_const))
        (hs.comp (measurable_id.prodMk measurable_const))
  exact ⟨_,(measurable_of_countable u).comp hN,fun X => Nat.find_spec (h X)⟩

/-- A deterministic finite menu with an integrable upper envelope admits
a measurable loss minimizer. The label type is a finite discrete space. -/
theorem menu_selection (hf : H1Density f) (hm : menuBound f n budget risk) :
    ∃ k : ℕ, 0 < k ∧ Real.log k ≤ budget ∧
      ∃ (bins : Fin k → Bins) (y : (Fin n → ℝ) → Fin k),
        (∀ i, FreePartition (bins i)) ∧ Measurable y ∧
        Measurable (scaledLoss (n := n) f bins) ∧
        (∀ M, Measurable (fun z : (Fin n → ℝ) × Fin k =>
          score f (widthScale n) M z.1 (bins z.2))) ∧
        Integrable (fun X => widthScale n ^ 2 * lossOf f X (bins (y X))) (sampleLaw f n) ∧
        (∫ X, widthScale n ^ 2 * lossOf f X (bins (y X)) ∂sampleLaw f n) ≤ risk := by
  classical
  obtain ⟨menu,hB,hcard,L,hi,he,hL⟩ := hm
  obtain ⟨B,hb,-⟩ := he (fun _ => 0)
  have hk : 0 < menu.card := Finset.card_pos.mpr ⟨B,hb⟩
  let bins := fun i => (menu.equivFin.symm i).val
  have hbin (i) : FreePartition (bins i) := hB _ (menu.equivFin.symm i).property
  have hc : ContinuousOn f (Icc 0 1) := by
    have := hf.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hs : Measurable (scaledLoss (n := n) f bins) := by
    apply measurable_from_prod_countable_left
    intro i
    simp only [scaledLoss,histogram_identity hf (hbin i)]
    exact (measurable_histLoss_fixed hc _).const_mul _
  obtain ⟨y,hy,hmin⟩ := choose_min hk _ hs
  refine ⟨menu.card,hk,hcard,bins,y,hbin,hy,hs,
    fun M => measurable_from_prod_countable_left fun i =>
      measurable_score hc (hbin i) n (widthScale n) M,?_⟩
  have hl (X) : scaledLoss f bins (X,y X) ≤ L X := by
    obtain ⟨C,hc',hC⟩ := he X
    refine (hmin X (menu.equivFin ⟨C,hc'⟩)).trans ?_
    simpa only [scaledLoss,bins,Equiv.symm_apply_apply] using hC
  have hint : Integrable (fun X => scaledLoss f bins (X,y X)) (sampleLaw f n) := by
    apply hi.mono' (hs.comp (measurable_id.prodMk hy)).aestronglyMeasurable
    filter_upwards with X
    have h0 : 0 ≤ scaledLoss f bins (X,y X) := by
      rw [scaledLoss,histogram_identity hf (hbin _)]
      exact mul_nonneg (sq_nonneg _) (histLoss_nonneg _ _ _)
    change ‖scaledLoss f bins (X,y X)‖ ≤ L X
    rw [Real.norm_of_nonneg h0]
    exact hl X
  exact ⟨hint,(integral_mono hint hi hl).trans hL⟩

/-- Apply the menu bound to the full finite grid family. -/
theorem grid_menuBound (hf : H1Density f) (hn : 0 < n) (hG : 0 < G)
    (hbudget : Real.log (gridPartitions G).card ≤ budget) :
    menuBound f n budget ((n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X G ∂sampleLaw f n) := by
  have hB : ∀ B ∈ gridPartitions G, FreePartition B := by
    intro B h
    have hp := mem_gridPartitions.mp h
    exact ⟨hp.proper,fun _ _ => ⟨trivial,trivial⟩,hp.sep,hp.covers⟩
  refine ⟨gridPartitions G,hB,hbudget,_,(h1_integrable_gridLoss hf hn hG).const_mul
    (widthScale n ^ 2),?_,?_⟩
  · intro X
    have hne : (gridPartitions G).Nonempty := ⟨_,mem_gridPartitions.mpr (unit_partition hG)⟩
    obtain ⟨C,hc,hmin⟩ := Finset.exists_min_image (gridPartitions G) (histLoss f X) hne
    refine ⟨C,hc,mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
    rw [histogram_identity hf (hB C hc)]
    have : Nonempty ↥(gridPartitions G) := ⟨⟨C,hc⟩⟩
    exact le_ciInf fun D => hmin D.1 D.2
  · rw [integral_const_mul,widthScale,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num

end
end OracleCount.Information
