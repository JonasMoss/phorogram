module

public import JumpRisk.Line.Move

/-! # Partitions of an interval with a bound for the risk

`Fits P f z e c`: there are partitions of [z,e], which may depend on the sample, with an integrable
loss and n times its mean at most c. Such partitions can be joined, and they can be moved from
[0,1] to the line. If they exist for larger and larger intervals with the same bound c, then c is a
bound for the oracle risk. The far tails need no estimate for this. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open LineRisk HalfRisk SharpRisk

variable {f v : ℝ → ℝ} {M V o W α β l r z s e c d : ℝ} {n : ℕ}

/-- Partitions of [z,e] with scaled risk at most c. -/
def Fits (P : Measure (Fin n → ℝ)) (f : ℝ → ℝ) (z e c : ℝ) : Prop :=
  ∃ C : (Fin n → ℝ) → Bins, (∀ᵐ X ∂P, Patch (fun _ => True) z e (C X)) ∧
    Integrable (fun X => lossOf f X (C X)) P ∧ n * ∫ X, lossOf f X (C X) ∂P ≤ c

theorem Fits.mono {P : Measure (Fin n → ℝ)} (h : Fits P f z e c) (hcd : c ≤ d) :
    Fits P f z e d := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, h2, h3.trans hcd⟩

theorem fits_empty (P : Measure (Fin n → ℝ)) (f : ℝ → ℝ) (z : ℝ) : Fits P f z z 0 :=
  ⟨fun _ => ∅, ae_of_all _ fun _ => patch_empty z, by simp [lossOf], by simp [lossOf]⟩

theorem Fits.join {P : Measure (Fin n → ℝ)} (h : Fits P f z s c) (h' : Fits P f s e d)
    (hzs : z ≤ s) (hse : s ≤ e) : Fits P f z e (c+d) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  obtain ⟨D, g1, g2, g3⟩ := h'
  have he : (fun X => lossOf f X (C X ∪ D X)) =ᵐ[P]
      (fun X => lossOf f X (C X)) + fun X => lossOf f X (D X) := by
    filter_upwards [h1, g1] with X a b using a.lossOf_append b f X
  refine ⟨fun X => C X ∪ D X, ?_, (h2.add g2).congr he.symm, ?_⟩
  · filter_upwards [h1, g1] with X a b using a.append b hzs hse
  · rw [integral_congr_ae he, integral_add' h2 g2]; linarith

/-- **From [0,1] to the line.** -/
theorem Fits.to_line (w : Win f o W α β) (h : LineV f M v V) (hl : α ≤ l) (hr : r ≤ β)
    (hF : Fits (iidLaw (densLaw (emb f o W α β)) n) (emb f o W α β) l r c) :
    Fits (sampleLaw n (tailLaw f)) f (o+W*l) (o+W*r) (c/W) := by
  obtain ⟨C, h1, h2, h3⟩ := hF
  have hW := w.hW
  have hm := w.moveAll_law h n
  let D (X : Fin n → ℝ) : Bins := (C (moveAll f o W α β X)).image fun e => (o+W*e.1, o+W*e.2)
  have he : (fun X => lossOf f X (D X)) =ᵐ[sampleLaw n (tailLaw f)] fun X =>
      lossOf (emb f o W α β) (moveAll f o W α β X) (C (moveAll f o W α β X)) / W := by
    filter_upwards [w.ae_same h n, hm.quasiMeasurePreserving.ae h1] with X hX hC
    have hinj : Function.Injective fun e : ℝ × ℝ => (o+W*e.1, o+W*e.2) := fun a b hab => by
      simp only [Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hW.ne', or_false] at hab
      exact Prod.ext hab.1 hab.2
    simp only [D, lossOf]
    rw [Finset.sum_image fun a _ b _ hab => hinj hab, Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨a1, a2, a3⟩ := hC.proper e he
    rw [hX.bin hW (hl.trans a1) a2 (a3.trans hr), mul_div_cancel_left₀ _ hW.ne']
  have hi := (hm.integrable_comp_of_integrable h2).div_const W
  refine ⟨D, ?_, hi.congr he.symm, ?_⟩
  · filter_upwards [hm.quasiMeasurePreserving.ae h1] with X hC using hC.affine o hW
  · rw [integral_congr_ae he, integral_div]
    have h4 := preserve_integral hm h2
    rw [h4, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3 hW.le

theorem knotLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) : 0 ≤ lineKnotLoss f X S :=
  Real.iInf_nonneg fun C => lineLoss_nonneg f X C.1

/-- **A bound on larger and larger intervals is a bound for the oracle risk.** -/
theorem oracle_le_of_fits (h : LineV f M v V) {S : Set ℝ} {t s : ℕ → ℝ} (hts : ∀ m, t m ≤ s m)
    (hS : ∀ m, Icc (t m) (s m) ⊆ S) (hF : ∀ m, Fits (sampleLaw n (tailLaw f)) f (t m) (s m) c)
    (hX : ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ᶠ m in atTop, ∀ i, X i ∈ Ico (t m) (s m))
    (hf : Tendsto (fun m => ∫ x in t m..s m, f x ^ 2) atTop (𝓝 (∫ x, f x ^ 2)))
    (hb : ∀ᵐ X ∂sampleLaw n (tailLaw f), lineKnotLoss f X S ≤ ∫ x, f x ^ 2) :
    n * ∫ X, lineKnotLoss f X S ∂sampleLaw n (tailLaw f) ≤ c := by
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  set P := sampleLaw n (tailLaw f)
  set I := ∫ x, f x ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let A (m : ℕ) : Set (Fin n → ℝ) := {X | ¬ ∀ i, X i ∈ Ico (t m) (s m)}
  have hA (m : ℕ) : MeasurableSet (A m) := by
    have : A m = (⋂ i, (fun X : Fin n → ℝ => X i) ⁻¹' Ico (t m) (s m))ᶜ := by
      ext X; simp [A]
    rw [this]
    exact (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ico).compl
  have h1 : Tendsto (fun m => ∫ X, (A m).indicator (fun _ => I) X ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun m X => (A m).indicator (fun _ => I) X) (f := fun _ => 0) (fun _ => I)
      (fun m => (measurable_const.indicator (hA m)).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun X => ?_) ?_
    · simpa using this
    · exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg hI)
    · filter_upwards [hX] with X hX
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hX] with m hm
      rw [indicator_of_notMem (by simpa [A] using hm)]
  have h2 : Tendsto (fun m => c + n*((I - ∫ x in t m..s m, f x ^ 2) +
      ∫ X, (A m).indicator (fun _ => I) X ∂P)) atTop (𝓝 (c + n*((I - I) + 0))) :=
    (((hf.const_sub I).add h1).const_mul _).const_add _
  rw [sub_self, add_zero, mul_zero, add_zero] at h2
  refine ge_of_tendsto h2 (Eventually.of_forall fun m => ?_)
  obtain ⟨C, c1, c2, c3⟩ := hF m
  have h4 : Integrable ((A m).indicator fun _ => I) P := (integrable_const I).indicator (hA m)
  have ho : 0 ≤ I - ∫ x in t m..s m, f x ^ 2 := sub_nonneg.mpr
    (interval_le_integral h.sq (fun _ => sq_nonneg _) (hts m))
  have h5 : ∀ᵐ X ∂P, lineKnotLoss f X S ≤ (lossOf f X (C X) +
      (I - ∫ x in t m..s m, f x ^ 2)) + (A m).indicator (fun _ => I) X := by
    filter_upwards [c1, hb] with X hC hbX
    have h6 : 0 ≤ lossOf f X (C X) := Finset.sum_nonneg fun e he =>
      binLossOf_nonneg (hC.proper e he).2.1.le
    by_cases hXm : X ∈ A m
    · rw [indicator_of_mem hXm]; linarith
    · rw [indicator_of_notMem hXm, add_zero]
      have hC' : Patch (· ∈ S) (t m) (s m) (C X) := ⟨hC.proper, fun e he => by
        obtain ⟨a1, a2, a3⟩ := hC.proper e he
        exact ⟨hS m ⟨a1, a2.le.trans a3⟩, hS m ⟨a1.trans a2.le, a3⟩⟩, hC.sep, hC.covers⟩
      obtain ⟨f1, f2, f3⟩ := patch_fit h.int h.sq hC' (hts m) (not_not.mp hXm)
      exact (lineKnotLoss_le f f1 f2).trans_eq f3
  have h7 := integral_mono_of_nonneg (ae_of_all _ fun X => knotLoss_nonneg f X S)
    ((c2.add (integrable_const _)).add h4) h5
  rw [integral_add' (c2.add (integrable_const _)) h4, integral_add' c2 (integrable_const _),
    integral_const, probReal_univ, one_smul] at h7
  have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end OracleCount.JumpRisk.OnLine
