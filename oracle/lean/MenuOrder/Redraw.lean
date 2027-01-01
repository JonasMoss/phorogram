import Count.Mixture

/-! # Drawing the points of two blocks again

Every observation in the block U is replaced by a new point with the law on U, and the same for the
block V. The old and the new sample may change places (`redraw_swap`). `exchange` is the use of
this: a bound for one sample by a function of the other one. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
noncomputable section
namespace OracleCount.MenuOrder

variable {μ : Measure ℝ} {U V : Set ℝ} {n : ℕ}

/-- The point x, or a new point if x is in a block. -/
def renew (U V : Set ℝ) (x : ℝ) (y : ℝ × ℝ) : ℝ := if x ∈ U then y.1 else if x ∈ V then y.2 else x

/-- The new points: one for each block. -/
def newLaw (μ : Measure ℝ) (U V : Set ℝ) : Measure (ℝ × ℝ) := (μ[|U]).prod (μ[|V])

theorem renew_measurable (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Measurable fun p : ℝ × (ℝ × ℝ) => renew U V p.1 p.2 :=
  Measurable.ite (measurable_fst hU) (by fun_prop)
    (Measurable.ite (measurable_fst hV) (by fun_prop) measurable_fst)

variable [IsProbabilityMeasure μ]

theorem renew_box (hU : MeasurableSet U) (hV : MeasurableSet V) (hd : Disjoint U V)
    (h1 : μ U ≠ 0) (h2 : μ V ≠ 0) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ((μ.prod (newLaw μ U V)).map fun p => (p.1, renew U V p.1 p.2)) (s ×ˢ t) =
      μ (s ∩ U) * ((μ U)⁻¹ * μ (U ∩ t)) + (μ (s ∩ V) * ((μ V)⁻¹ * μ (V ∩ t)) +
        μ (s ∩ t ∩ (U ∪ V)ᶜ)) := by
  have p1 := cond_isProbabilityMeasure h1
  have p2 := cond_isProbabilityMeasure h2
  have : IsProbabilityMeasure (newLaw μ U V) := by unfold newLaw; infer_instance
  have hm : Measurable fun p : ℝ × (ℝ × ℝ) => (p.1, renew U V p.1 p.2) :=
    measurable_fst.prodMk (renew_measurable hU hV)
  rw [Measure.map_apply hm (hs.prod ht)]
  have e : (fun p : ℝ × (ℝ × ℝ) => (p.1, renew U V p.1 p.2)) ⁻¹' (s ×ˢ t) =
      (s ∩ U) ×ˢ (t ×ˢ univ) ∪ ((s ∩ V) ×ˢ (univ ×ˢ t) ∪ (s ∩ t ∩ (U ∪ V)ᶜ) ×ˢ univ) := by
    ext ⟨x, y, z⟩
    have : x ∈ U → x ∉ V := fun hx => disjoint_left.1 hd hx
    simp only [renew, mem_preimage, mem_prod, mem_union, mem_inter_iff, mem_compl_iff, mem_univ,
      and_true, true_and]
    split_ifs <;> tauto
  rw [e, measure_union, measure_union, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    newLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, cond_apply hU,
    cond_apply hV]
  · simp
  · refine disjoint_left.2 ?_
    rintro ⟨x, y, z⟩ hx hy
    simp only [mem_prod, mem_inter_iff, mem_compl_iff, mem_union] at hx hy
    tauto
  · exact ((hs.inter ht).inter (hU.union hV).compl).prod MeasurableSet.univ
  · refine disjoint_left.2 ?_
    rintro ⟨x, y, z⟩ hx hy
    have : x ∈ U → x ∉ V := fun hx => disjoint_left.1 hd hx
    simp only [mem_prod, mem_inter_iff, mem_compl_iff, mem_union] at hx hy
    tauto
  · exact ((hs.inter hV).prod (MeasurableSet.univ.prod ht)).union
      (((hs.inter ht).inter (hU.union hV).compl).prod MeasurableSet.univ)

/-- One observation and its replacement. -/
theorem renew_swap (hU : MeasurableSet U) (hV : MeasurableSet V) (hd : Disjoint U V)
    (h1 : μ U ≠ 0) (h2 : μ V ≠ 0) :
    (μ.prod (newLaw μ U V)).map (fun p => (renew U V p.1 p.2, p.1)) =
      (μ.prod (newLaw μ U V)).map (fun p => (p.1, renew U V p.1 p.2)) := by
  have p1 := cond_isProbabilityMeasure h1
  have p2 := cond_isProbabilityMeasure h2
  have : IsProbabilityMeasure (newLaw μ U V) := by unfold newLaw; infer_instance
  have hm : Measurable fun p : ℝ × (ℝ × ℝ) => (p.1, renew U V p.1 p.2) :=
    measurable_fst.prodMk (renew_measurable hU hV)
  have hm' : Measurable fun p : ℝ × (ℝ × ℝ) => (renew U V p.1 p.2, p.1) :=
    (renew_measurable hU hV).prodMk measurable_fst
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have e : ((μ.prod (newLaw μ U V)).map fun p => (renew U V p.1 p.2, p.1)) (s ×ˢ t) =
      ((μ.prod (newLaw μ U V)).map fun p => (p.1, renew U V p.1 p.2)) (t ×ˢ s) := by
    rw [Measure.map_apply hm (ht.prod hs), Measure.map_apply hm' (hs.prod ht)]
    congr 1; ext p; simp [and_comm]
  rw [e, renew_box hU hV hd h1 h2 ht hs, renew_box hU hV hd h1 h2 hs ht, inter_comm t U,
    inter_comm s U, inter_comm t V, inter_comm s V, inter_comm t s]
  ring

/-- The new sample. -/
def redraw (U V : Set ℝ) (X : Fin n → ℝ) (Y : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  fun i => renew U V (X i) (Y i)

theorem redraw_measurable (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => redraw U V p.1 p.2 :=
  measurable_pi_iff.2 fun i => (renew_measurable hU hV).comp
    (f := fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => (p.1 i, p.2 i)) (by fun_prop)

def newPi (μ : Measure ℝ) (U V : Set ℝ) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => newLaw μ U V

/-- **The old and the new sample may change places.** -/
theorem redraw_swap (hU : MeasurableSet U) (hV : MeasurableSet V) (hd : Disjoint U V)
    (h1 : μ U ≠ 0) (h2 : μ V ≠ 0) (n : ℕ) :
    ((iidLaw μ n).prod (newPi μ U V n)).map (fun p => (redraw U V p.1 p.2, p.1)) =
      ((iidLaw μ n).prod (newPi μ U V n)).map (fun p => (p.1, redraw U V p.1 p.2)) := by
  have p1 := cond_isProbabilityMeasure h1
  have p2 := cond_isProbabilityMeasure h2
  have : IsProbabilityMeasure (newLaw μ U V) := by unfold newLaw; infer_instance
  have hr := renew_measurable hU hV
  have hR := redraw_measurable (n := n) hU hV
  have mp := measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n) (fun _ => μ)
    (fun _ => newLaw μ U V)
  have mq : Measurable (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
  unfold newPi iidLaw
  rw [← mp.map_eq, Measure.map_map (hR.prodMk measurable_fst) mp.measurable,
    Measure.map_map (measurable_fst.prodMk hR) mp.measurable]
  have a1 : Measurable fun p : ℝ × (ℝ × ℝ) => (renew U V p.1 p.2, p.1) := hr.prodMk measurable_fst
  have a2 : Measurable fun p : ℝ × (ℝ × ℝ) => (p.1, renew U V p.1 p.2) := measurable_fst.prodMk hr
  have e1 := Measure.pi_map_pi (μ := fun _ : Fin n => μ.prod (newLaw μ U V))
    (f := fun _ p => (renew U V p.1 p.2, p.1)) fun _ => a1.aemeasurable
  have e2 := Measure.pi_map_pi (μ := fun _ : Fin n => μ.prod (newLaw μ U V))
    (f := fun _ p => (p.1, renew U V p.1 p.2)) fun _ => a2.aemeasurable
  have e : (Measure.pi fun _ : Fin n => μ.prod (newLaw μ U V)).map
      (fun w i => (renew U V (w i).1 (w i).2, (w i).1)) =
      (Measure.pi fun _ : Fin n => μ.prod (newLaw μ U V)).map
      (fun w i => ((w i).1, renew U V (w i).1 (w i).2)) := by
    rw [e1, e2]; congr 1; funext _; exact renew_swap hU hV hd h1 h2
  have h := congrArg (Measure.map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))) e
  have b1 : Measurable fun (w : Fin n → ℝ × (ℝ × ℝ)) i => (renew U V (w i).1 (w i).2, (w i).1) :=
    measurable_pi_iff.2 fun i => a1.comp (measurable_pi_apply i)
  have b2 : Measurable fun (w : Fin n → ℝ × (ℝ × ℝ)) i => ((w i).1, renew U V (w i).1 (w i).2) :=
    measurable_pi_iff.2 fun i => a2.comp (measurable_pi_apply i)
  rw [Measure.map_map mq b1, Measure.map_map mq b2] at h
  exact h

/-- A function of the old sample against functions of the old and the new one. F, N, W are bounded.
The set 𝒞 does not see the change. -/
theorem exchange (hU : MeasurableSet U) (hV : MeasurableSet V) (hd : Disjoint U V)
    (h1 : μ U ≠ 0) (h2 : μ V ≠ 0) {F N W : (Fin n → ℝ) → ℝ} {𝒞 G : Set (Fin n → ℝ)} {K B : ℝ}
    (hF : Measurable F) (hN : Measurable N) (hW : Measurable W) (h𝒞 : MeasurableSet 𝒞)
    (hG : MeasurableSet G) (F0 : ∀ X, 0 ≤ F X) (N0 : ∀ X, 0 ≤ N X) (W0 : ∀ X, 0 ≤ W X)
    (FK : ∀ X, F X ≤ K) (NK : ∀ X, N X ≤ K) (WK : ∀ X, W X ≤ K) (hB : 0 ≤ B)
    (hin : ∀ X, X ∉ 𝒞 → F X = 0)
    (h𝒞' : ∀ X Y, (∀ i, Y i ∈ U ×ˢ V) → (redraw U V X Y ∈ 𝒞 ↔ X ∈ 𝒞))
    (key : ∀ X Y, (∀ i, Y i ∈ U ×ˢ V) → X ∈ 𝒞 → redraw U V X Y ∈ G →
      F X ≤ N (redraw U V X Y) * W X)
    (half : ∀ X ∈ 𝒞, 1/2 ≤ (newPi μ U V n).real {Y | redraw U V X Y ∈ G})
    (inner : ∀ X ∈ 𝒞, ∫ Y, W (redraw U V X Y) ∂newPi μ U V n ≤ B) :
    ∫ X, F X ∂iidLaw μ n ≤ 2*B * ∫ X, N X ∂iidLaw μ n := by
  have p1 := cond_isProbabilityMeasure h1
  have p2 := cond_isProbabilityMeasure h2
  have : IsProbabilityMeasure (newLaw μ U V) := by unfold newLaw; infer_instance
  have : IsProbabilityMeasure (newPi μ U V n) := by unfold newPi; infer_instance
  have : IsProbabilityMeasure (iidLaw μ n) := by unfold iidLaw; infer_instance
  set P := iidLaw μ n
  set ρ := newPi μ U V n with hρ
  have hR := redraw_measurable (n := n) hU hV
  have hK : 0 ≤ K := (F0 0).trans (FK 0)
  have hin' : ∀ᵐ Y ∂ρ, ∀ i, Y i ∈ U ×ˢ V := by
    refine ae_all_iff.2 fun i => ?_
    have h3 : ∀ᵐ y ∂newLaw μ U V, y ∈ U ×ˢ V := by
      unfold newLaw
      have a := ae_cond_mem (μ := μ) hU
      have b := ae_cond_mem (μ := μ) hV
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
        Measure.quasiMeasurePreserving_snd.ae b] with y ha hb using ⟨ha, hb⟩
    exact (measurePreserving_eval (fun _ : Fin n => newLaw μ U V) i).quasiMeasurePreserving.ae h3
  -- the function of both samples
  let H (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := 𝒞.indicator N p.1 * W p.2
  have hHm : Measurable H := ((hN.indicator h𝒞).comp measurable_fst).mul (hW.comp measurable_snd)
  have H0 (p) : 0 ≤ H p := mul_nonneg (indicator_nonneg (fun X _ => N0 X) _) (W0 _)
  have HK (p) : ‖H p‖ ≤ K*K := by
    rw [Real.norm_of_nonneg (H0 p)]
    refine mul_le_mul ?_ (WK _) (W0 _) hK
    exact indicator_le' (fun X _ => NK X) (fun _ _ => hK) p.1
  have m1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => (p.1, redraw U V p.1 p.2) :=
    measurable_fst.prodMk hR
  have m2 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => (redraw U V p.1 p.2, p.1) :=
    hR.prodMk measurable_fst
  have i1 : Integrable (H ∘ fun p => (p.1, redraw U V p.1 p.2)) (P.prod ρ) :=
    Integrable.of_bound (hHm.comp m1).aestronglyMeasurable _ (ae_of_all _ fun p => HK _)
  have i2 : Integrable (H ∘ fun p => (redraw U V p.1 p.2, p.1)) (P.prod ρ) :=
    Integrable.of_bound (hHm.comp m2).aestronglyMeasurable _ (ae_of_all _ fun p => HK _)
  have sw : ∫ p, H (redraw U V p.1 p.2, p.1) ∂P.prod ρ = ∫ p, H (p.1, redraw U V p.1 p.2) ∂P.prod ρ := by
    rw [← integral_map (f := H) m2.aemeasurable hHm.aestronglyMeasurable,
      ← integral_map (f := H) m1.aemeasurable hHm.aestronglyMeasurable, redraw_swap hU hV hd h1 h2 n]
  have iF : Integrable F P := Integrable.of_bound hF.aestronglyMeasurable K
    (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (F0 X)]; exact FK X)
  have iN : Integrable N P := Integrable.of_bound hN.aestronglyMeasurable K
    (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (N0 X)]; exact NK X)
  have a1 : ∫ X, (1/2) * F X ∂P ≤ ∫ X, ∫ Y, H (redraw U V X Y, X) ∂ρ ∂P := by
    refine integral_mono_ae (iF.const_mul _) i2.integral_prod_left ?_
    filter_upwards [i2.prod_right_ae] with X hX
    by_cases hc : X ∈ 𝒞
    · have hGm : MeasurableSet {Y | redraw U V X Y ∈ G} := (hR.comp measurable_prodMk_left) hG
      have h3 : ∫ Y, {Y | redraw U V X Y ∈ G}.indicator (fun _ => F X) Y ∂ρ ≤
          ∫ Y, H (redraw U V X Y, X) ∂ρ := by
        refine integral_mono_ae ((integrable_const _).indicator hGm) hX ?_
        filter_upwards [hin'] with Y hY
        by_cases hg : redraw U V X Y ∈ G
        · rw [indicator_of_mem (show Y ∈ {Y | redraw U V X Y ∈ G} from hg)]
          refine (key X Y hY hc hg).trans (le_of_eq ?_)
          simp only [H, indicator_of_mem ((h𝒞' X Y hY).2 hc)]
        · rw [indicator_of_notMem (show Y ∉ {Y | redraw U V X Y ∈ G} from hg)]
          exact H0 _
      rw [integral_indicator_const _ hGm, smul_eq_mul] at h3
      exact (mul_le_mul_of_nonneg_right (half X hc) (F0 X)).trans h3
    · rw [hin X hc, mul_zero]
      exact integral_nonneg fun Y => H0 _
  have a2 : ∫ X, ∫ Y, H (X, redraw U V X Y) ∂ρ ∂P ≤ ∫ X, N X * B ∂P := by
    refine integral_mono i1.integral_prod_left (iN.mul_const _) fun X => ?_
    simp only [H]
    rw [integral_const_mul]
    by_cases hc : X ∈ 𝒞
    · rw [indicator_of_mem hc]; exact mul_le_mul_of_nonneg_left (inner X hc) (N0 X)
    · rw [indicator_of_notMem hc, zero_mul]; exact mul_nonneg (N0 X) hB
  have b1 := integral_prod _ i1
  have b2 := integral_prod _ i2
  simp only [Function.comp_apply] at b1 b2
  rw [← b1, ← sw, b2, integral_mul_const] at a2
  rw [integral_const_mul] at a1
  linarith

end OracleCount.MenuOrder
