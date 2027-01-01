import OneBin.Descent
import RandomCuts.Starting

/-! # One cut at a place that does not depend on the sample

`fixedRisk` is the mean loss of greedy splitting of a window for fixed candidates. If the first cut is
made at a candidate that is chosen without the sample, the two pieces are windows with fresh
candidates. So the distance of the mean loss from an additive function T of the window is at most the
mean of the distances of the two pieces, plus the error of the forced cut. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace OracleCount.RandomCuts.OneBin

variable {f g : ℝ → ℝ} {n m : ℕ} {a w : ℝ}

/-- The mean loss of greedy splitting on [a,a+w] times n, for fixed candidates. -/
def fixedRisk (f : ℝ → ℝ) (n : ℕ) (a w : ℝ) {M : ℕ} (V : Tree (Fin M → ℝ)) : ℝ :=
  ∫ X : Fin n → ℝ, lastCost (winCost f X a w) V 0 1 ∂iidLaw (densLaw f) n

theorem fixedRisk_meas (hD : Dens f g) {M : ℕ} {Ω : Type} [MeasurableSpace Ω] {b u : Ω → ℝ} {V : Ω → Tree (Fin M → ℝ)}
    (hb : Measurable b) (hu : Measurable u) (hV : Measurable V) :
    Measurable fun o => fixedRisk f n (b o) (u o) (V o) := by
  have := hD.prob
  have hK : CostMeas fun q : Ω × (Fin n → ℝ) => winCost f q.2 (b q.1) (u q.1) := fun s t hs ht =>
    (binLoss_meas hD.cont n measurable_snd _ _ ((hb.comp measurable_fst).add ((hu.comp measurable_fst).mul hs))
      ((hb.comp measurable_fst).add ((hu.comp measurable_fst).mul ht))).const_mul _
  exact ((lastCost_joint hK (hV.comp measurable_fst) 0 1).stronglyMeasurable.integral_prod_right').measurable

theorem fixedRisk_mem (hD : Dens f g) (h : Bin a w) {M : ℕ} {V : Tree (Fin M → ℝ)} (hV : Inside V) :
    0 ≤ fixedRisk f n a w V ∧ fixedRisk f n a w V ≤ rootBound f g n a w :=
  (inner_bound hD n h.2.1 h.1 h.2.2 hV).2

theorem fixedRisk_int (hD : Dens f g) (h : Bin a w) (M : ℕ) : Integrable (fixedRisk f n a w (M := M)) (cutLaw M) := by
  refine (integrable_const (rootBound f g n a w)).mono'
    (fixedRisk_meas hD measurable_const measurable_const measurable_id).aestronglyMeasurable
    (inside_ae.mono fun V hV => ?_)
  rw [Real.norm_of_nonneg (fixedRisk_mem hD h hV).1]
  exact (fixedRisk_mem hD h hV).2

/-- The mean loss after a first cut at the candidate e U, where U are the candidates at the root. -/
def cutRisk (f : ℝ → ℝ) (n : ℕ) (a w : ℝ) (e : (Fin (m+1) → ℝ) → Fin (m+1)) (V : Tree (Fin (m+1) → ℝ)) : ℝ :=
  fixedRisk f n a (V [] (e (V []))*w) (below false V) +
    fixedRisk f n (a + V [] (e (V []))*w) ((1-V [] (e (V [])))*w) (below true V)

theorem pick_meas {e : (Fin (m+1) → ℝ) → Fin (m+1)} (he : Measurable e) : Measurable fun U : Fin (m+1) → ℝ => U (e U) := by
  have : Measurable fun q : (Fin (m+1) → ℝ) × Fin (m+1) => q.1 q.2 :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact this.comp (measurable_id.prodMk he)

/-- The law of the place of the cut. -/
def pickLaw (e : (Fin (m+1) → ℝ) → Fin (m+1)) : Measure ℝ := (fracs m).map fun U => U (e U)

theorem pick_cutLaw {e : (Fin (m+1) → ℝ) → Fin (m+1)} (he : Measurable e) : CutLaw m (pickLaw e) where
  prob := (Measure.isProbabilityMeasure_map_iff (pick_meas he).aemeasurable).mpr inferInstance
  inside := by
    have h0 : ∀ᵐ U ∂fracs m, U (e U) ∈ Ioo (0:ℝ) 1 := root_ae.mono fun U hU => hU _
    exact (ae_map_iff (pick_meas he).aemeasurable measurableSet_Ioo).mpr h0
  le S hS := by
    rw [pickLaw, map_measureReal_apply (pick_meas he) hS]
    calc (fracs m).real ((fun U => U (e U)) ⁻¹' S) ≤ (fracs m).real (⋃ i, (fun U : Fin (m+1) → ℝ => U i) ⁻¹' S) :=
          measureReal_mono fun U hU => mem_iUnion.mpr ⟨e U, hU⟩
      _ ≤ ∑ i, (fracs m).real ((fun U : Fin (m+1) → ℝ => U i) ⁻¹' S) := measureReal_iUnion_fintype_le _
      _ = ∑ _i : Fin (m+1), volume.real (S ∩ Ioo 0 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(measurePreserving_eval (fun _ : Fin (m+1) => uniform) i).measureReal_preimage hS.nullMeasurableSet,
            uniform, ← restrict_Ioo_eq_restrict_Icc, measureReal_restrict_apply hS]
      _ = _ := by simp

theorem cutRisk_meas (hD : Dens f g) {e : (Fin (m+1) → ℝ) → Fin (m+1)} (he : Measurable e) (a w : ℝ) :
    Measurable (cutRisk f n a w e) := by
  have hr : Measurable fun V : Tree (Fin (m+1) → ℝ) => V [] := measurable_pi_apply []
  have hp : Measurable fun V : Tree (Fin (m+1) → ℝ) => V [] (e (V [])) := (pick_meas he).comp hr
  exact (fixedRisk_meas hD measurable_const (hp.mul_const w) (below_meas _)).add
    (fixedRisk_meas hD ((hp.mul_const w).const_add a) ((hp.const_sub 1).mul_const w) (below_meas _))

/-- **One forced cut.** -/
theorem falls_of_cut (hD : Dens f g) (hb : Bin a w) {e : (Fin (m+1) → ℝ) → Fin (m+1)} (he : Measurable e)
    {T : ℝ → ℝ → ℝ} (hT : ∀ p ∈ Ioo (0:ℝ) 1, T a w = T a (p*w) + T (a+p*w) ((1-p)*w)) {Q : Tree (Fin (m+1) → ℝ) → ℝ} {E : ℝ}
    (hQ : Integrable Q (cutLaw (m+1))) (hE : ∫ V, Q V ∂cutLaw (m+1) ≤ E)
    (h : ∀ᵐ V ∂cutLaw (m+1), |fixedRisk f n a w V - cutRisk f n a w e V| ≤ Q V) :
    Falls (fun a w => |windowRisk (m+1) f n a w - T a w|) (pickLaw e) a w E := by
  intro ψ hψ ⟨B, hB⟩ hle
  have i0 := fixedRisk_int (n := n) hD hb (m+1)
  have mc := cutRisk_meas (n := n) hD he a w
  have i1 : Integrable (cutRisk f n a w e) (cutLaw (m+1)) := by
    refine (i0.norm.add hQ).mono' mc.aestronglyMeasurable (h.mono fun V hV => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (cutRisk f n a w e V) (fixedRisk f n a w V)
    rw [abs_sub_comm] at this
    linarith
  have h1 : |windowRisk (m+1) f n a w - ∫ V, cutRisk f n a w e V ∂cutLaw (m+1)| ≤ E := by
    change |(∫ V, fixedRisk f n a w V ∂cutLaw (m+1)) - _| ≤ E
    rw [← integral_sub i0 i1]
    exact (abs_integral_le_integral_abs.trans (integral_mono_ae (i0.sub i1).abs hQ h)).trans hE
  have h2 : |∫ V, (cutRisk f n a w e V - T a w) ∂cutLaw (m+1)| ≤ ∫ p, ψ p ∂pickLaw e := by
    have sp := split (fracs m)
    have i2 : Integrable (fun V => cutRisk f n a w e V - T a w) (cutLaw (m+1)) := i1.sub (integrable_const _)
    have i3 : Integrable (fun q => cutRisk f n a w e (join q) - T a w)
        ((fracs m).prod ((cutLaw (m+1)).prod (cutLaw (m+1)))) := (sp.integrable_comp i2.aestronglyMeasurable).mpr i2
    have e1 : ∫ V, (cutRisk f n a w e V - T a w) ∂cutLaw (m+1) =
        ∫ q, (cutRisk f n a w e (join q) - T a w) ∂(fracs m).prod ((cutLaw (m+1)).prod (cutLaw (m+1))) := by
      have := integral_map sp.measurable.aemeasurable (f := fun V => cutRisk f n a w e V - T a w)
        (by rw [sp.map_eq]; exact i2.aestronglyMeasurable)
      rw [sp.map_eq] at this
      exact this
    have iψ : Integrable (fun U : Fin (m+1) → ℝ => ψ (U (e U))) (fracs m) :=
      (integrable_const B).mono' (hψ.comp (pick_meas he)).aestronglyMeasurable (ae_of_all _ fun U => hB _)
    have e2 : ∫ p, ψ p ∂pickLaw e = ∫ U, ψ (U (e U)) ∂fracs m :=
      integral_map (pick_meas he).aemeasurable hψ.aestronglyMeasurable
    rw [e1, e2, integral_prod _ i3]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae i3.integral_prod_left.abs iψ (root_ae.mono fun U hU => ?_))
    dsimp only
    have hp := hU (e U)
    set p := U (e U) with hpd
    have j1 := (fixedRisk_int (n := n) hD (hb.left hp) (m+1)).comp_fst (cutLaw (m+1))
    have j2 := (fixedRisk_int (n := n) hD (hb.right hp) (m+1)).comp_snd (cutLaw (m+1))
    have e3 : ∫ y : Tree (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ), (cutRisk f n a w e (join (U, y)) - T a w)
        ∂(cutLaw (m+1)).prod (cutLaw (m+1)) =
        (windowRisk (m+1) f n a (p*w) - T a (p*w)) + (windowRisk (m+1) f n (a+p*w) ((1-p)*w) - T (a+p*w) ((1-p)*w)) := by
      have e4 (y : Tree (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ)) : cutRisk f n a w e (join (U, y)) - T a w =
          (fixedRisk f n a (p*w) y.1 + fixedRisk f n (a+p*w) ((1-p)*w) y.2) - T a w := rfl
      simp only [e4]
      have j3 : Integrable (fun y : Tree (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) =>
          fixedRisk f n a (p*w) y.1 + fixedRisk f n (a+p*w) ((1-p)*w) y.2) ((cutLaw (m+1)).prod (cutLaw (m+1))) := j1.add j2
      rw [integral_sub j3 (integrable_const _), integral_add j1 j2,
        integral_fun_fst (μ := cutLaw (m+1)) (ν := cutLaw (m+1)) (fixedRisk f n a (p*w)),
        integral_fun_snd (μ := cutLaw (m+1)) (ν := cutLaw (m+1)) (fixedRisk f n (a+p*w) ((1-p)*w)), hT p hp]
      simp only [probReal_univ, one_smul, integral_const]
      change windowRisk (m+1) f n a (p*w) + windowRisk (m+1) f n (a+p*w) ((1-p)*w) - _ = _
      ring
    rw [e3]
    exact (abs_add_le _ _).trans (hle p hp)
  rw [integral_sub i1 (integrable_const _)] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  have := abs_sub_le (windowRisk (m+1) f n a w) (∫ V, cutRisk f n a w e V ∂cutLaw (m+1)) (T a w)
  dsimp only
  linarith

end OracleCount.RandomCuts.OneBin
