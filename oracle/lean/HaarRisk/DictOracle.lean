module
public import HaarRisk.DictBase
public import Information.Threshold
public import AlmostSure.Sequence
import SharpRisk.Scales
import H1Counts.Counts
import Mathlib.Tactic

/-! The samplewise dictionary oracle is a countable infimum, even without
a uniform depth bound. A simultaneous lower bound transfers to its mean
and to almost every infinite sample sequence. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk Information AlmostSure GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ} {η : ℝ}

def dictLoss (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (D : ℝ → ℝ → Finset ℝ) (η : ℝ) :=
  ⨅ T : {T : Tree // T.Valid η 0 1 ∧ T.Allowed D 0 1},
    widthScale n^2 * lossOf f X (T.val.bins 0 1)

private theorem dict_countable (D : ℝ → ℝ → Finset ℝ) (η : ℝ) :
    Countable {T : Tree // T.Valid η 0 1 ∧ T.Allowed D 0 1} := by
  let S := fun (k : ℕ) (l r : ℝ) => {T : Tree | T.Allowed D l r ∧ sizeOf T ≤ k}
  have hS (k : ℕ) (l r : ℝ) : (S k l r).Countable := by
    induction k generalizing l r with
    | zero =>
      apply (countable_singleton Tree.leaf).mono
      rintro (_|⟨t,L,R⟩) ⟨_,h⟩
      · exact rfl
      · simp at h
    | succ k ih =>
      have h : (⋃ t ∈ (↑(D l r) : Set ℝ),
          (fun p : Tree × Tree => Tree.split t p.1 p.2) '' (S k l t ×ˢ S k t r)).Countable :=
        (D l r).countable_toSet.biUnion fun t _ =>
          ((ih l t).prod (ih t r)).image _
      apply (h.insert Tree.leaf).mono
      rintro (_|⟨t,L,R⟩) ⟨ha,hs⟩
      · exact Or.inl rfl
      rw [Tree.Allowed] at ha
      simp only [Tree.split.sizeOf_spec] at hs
      exact Or.inr (mem_iUnion₂.mpr ⟨t,ha.1,(L,R),
        ⟨⟨ha.2.1,by change sizeOf L ≤ k; omega⟩,⟨ha.2.2,by change sizeOf R ≤ k; omega⟩⟩,rfl⟩)
  have h : {T : Tree | T.Valid η 0 1 ∧ T.Allowed D 0 1}.Countable := by
    refine (countable_iUnion (fun k => hS k 0 1)).mono ?_
    intro T h
    apply mem_iUnion.mpr
    exact ⟨sizeOf T,h.2,le_rfl⟩
  exact h.to_subtype

private theorem loss_ext_dict (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B) :
    lossOf f X B = lossOf (ext f) X B := by
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hw,hr⟩ := hB.proper _ he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hw.le]
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

theorem dictLoss_measurable (hf : H1Density f) (D : ℝ → ℝ → Finset ℝ) (η : ℝ) (n : ℕ) :
    Measurable (fun X : Fin n → ℝ => dictLoss f X D η) := by
  have := dict_countable D η
  unfold dictLoss
  refine Measurable.iInf fun T => ?_
  have hb := T.property.1.bins_free
  simp_rw [loss_ext_dict (f:=f) _ hb]
  exact (measurable_lossOf hb hf.dens.cont n).const_mul _

private theorem tree_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) {T : Tree} (h : T.Valid η 0 1) :
    0 ≤ widthScale n^2 * lossOf f X (T.bins 0 1) :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ he =>
    intervalIntegral.integral_nonneg_of_forall (h.bins_free.proper _ he).2.1.le
      fun _ => sq_nonneg _)

theorem dictLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (D : ℝ → ℝ → Finset ℝ) (η : ℝ) :
    0 ≤ dictLoss f X D η := by
  have : Nonempty {T : Tree // T.Valid η 0 1 ∧ T.Allowed D 0 1} :=
    ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
  exact le_ciInf fun T => tree_nonneg f X T.property.1

theorem dictLoss_integrable (hf : H1Density f) (D : ℝ → ℝ → Finset ℝ) (η : ℝ) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => dictLoss f X D η) (sampleLaw f n) := by
  have h := (integrable_binLossOf hf.dens hn le_rfl zero_lt_one le_rfl).const_mul (widthScale n ^ 2)
  rw [hf.law_ext] at h
  refine h.mono' (dictLoss_measurable hf D η n).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (dictLoss_nonneg _ _ _ _)]
  unfold dictLoss
  refine (ciInf_le ?_ ⟨.leaf,zero_lt_one,trivial⟩).trans_eq ?_
  · exact ⟨0,forall_mem_range.mpr fun T => tree_nonneg f X T.property.1⟩
  · have hv : Tree.leaf.Valid η 0 1 := zero_lt_one
    rw [loss_ext_dict X hv.bins_free]
    simp [Tree.bins,lossOf]

theorem dict_transfer (hf : H1Density f) (D : ℕ → ℝ → ℝ → Finset ℝ) {η B ε : ℝ}
    (hB : 0 ≤ B) (he : 0 < ε) (hs : Sure f fun n X => ∀ T : Tree, T.Valid η 0 1 →
      T.Allowed (D n) 0 1 → B+ε ≤ widthScale n^2 * lossOf f X (T.bins 0 1)) :
    (∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, B+ε ≤ dictLoss f (first n ω) (D n) η) ∧
      ∀ᶠ n in atTop, B+ε/2 ≤ ∫ X, dictLoss f X (D n) η ∂sampleLaw f n := by
  have hd : Sure f fun n X => B+ε ≤ dictLoss f X (D n) η := by
    refine hs.mono (Eventually.of_forall fun n X h => ?_)
    have : Nonempty {T : Tree // T.Valid η 0 1 ∧ T.Allowed (D n) 0 1} :=
      ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
    exact le_ciInf fun T => h _ T.property.1 T.property.2
  refine ⟨hd.ae hf,?_⟩
  have hp : 0 < B + ε := by positivity
  filter_upwards [hd.mostly (by positivity : 0 < (ε/2)/(B+ε)),eventually_gt_atTop 0]
    with n ⟨E,hE,hpE,h⟩ hn
  have := sampleLaw_prob hf n
  have hh := integral_mono ((integrable_const (μ:=sampleLaw f n) (B+ε)).indicator hE)
    (dictLoss_integrable hf (D n) η hn) (fun X => by
      by_cases hX : X ∈ E
      · rw [indicator_of_mem hX]; exact h X hX
      rw [indicator_of_notMem hX]; exact dictLoss_nonneg _ _ _ _)
  rw [integral_indicator_const _ hE,smul_eq_mul] at hh
  rw [probReal_compl_eq_one_sub hE,le_div_iff₀ hp] at hpE
  linarith

end OracleCount.HaarRisk
