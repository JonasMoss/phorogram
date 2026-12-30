module
public import GridCounts.StableTollChoice
import Mathlib.Tactic

/-! # A measurable test for avoidance up to a chosen knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The endpoint is read from the unchanged suffix. Both the prefix
and the whole-window assertions use only comparisons of route costs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}
    {rule : ℝ → Finset ℝ → ℝ}

def tollSwitch (S : Set ℝ) (l r z s R v γ d : ℝ) (n : ℕ) (rule : ℝ → Finset ℝ → ℝ)
    (W : ℝ → ℝ) : Prop :=
  z ∈ S ∩ Set.Ioo l r ∧
  (∀ i : ℕ, 0 < i → i ≤ n →
    ¬ visitAvoid S l r z 0 0 (fun t => W t + if t=z then i*d else 0)) ∧
  ∃ e b : ↥(S ∩ Icc l r), z < e.val ∧ tollSuccessor S l r z e.val s R W ∧
    tollTailChoice S e.val r z b.val rule W ∧ visitSwitch S l b.val z v γ d n W

theorem tollSwitch.congr (hs : (S ∩ Icc l r).Finite)
    (hv : ∀ a ∈ S ∩ Icc l r, V a = W a + c) :
    tollSwitch S l r z s R v γ d n rule W ↔ tollSwitch S l r z s R v γ d n rule V := by
  unfold tollSwitch
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ =>
      not_congr (visitAvoid.congr (c:=c) hs ?_)
    intro t ht
    rw [hv t ht,add_right_comm]
  refine exists_congr fun e => exists_congr fun b => ?_
  have he := Set.inter_subset_inter_right S (Set.Icc_subset_Icc e.property.2.1 (le_refl r))
  have hb := Set.inter_subset_inter_right S (Set.Icc_subset_Icc (le_refl l) b.property.2.2)
  rw [tollSuccessor.congr hs hv,tollTailChoice.congr (c:=c) (fun a h => hv a (he h)),
    visitSwitch.congr (c:=c) (hs.subset hb) (fun a h => hv a (hb h))]

theorem measurableSet_tollSwitch {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ}
    (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => Y ω a))
    (z s R v γ d : ℝ) (n : ℕ) (rule : ℝ → Finset ℝ → ℝ) :
    MeasurableSet {ω | tollSwitch S l r z s R v γ d n rule (Y ω)} := by
  have : Finite ↥(S ∩ Icc l r) := hs.to_subtype
  unfold tollSwitch
  simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_visitAvoid (Y:=fun ω t => Y ω t + if t=z then i*d else 0) hs
      (fun a ha => (hw a ha).add_const _) z 0 0).compl
  refine MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun b => ?_
  have he := Set.inter_subset_inter_right S (Set.Icc_subset_Icc e.property.2.1 (le_refl r))
  have hb := Set.inter_subset_inter_right S (Set.Icc_subset_Icc (le_refl l) b.property.2.2)
  exact (MeasurableSet.const _).inter ((measurableSet_tollSuccessor hs hw z _ s R).inter
    ((measurableSet_tollTailChoice (hs.subset he) (fun a h => hw a (he h)) z _ rule).inter
      (measurableSet_visitSwitch (hs.subset hb) (fun a h => hw a (hb h)) z v γ d n)))

theorem tollSwitch.shift (hs : (S ∩ Icc l r).Finite)
    (h : tollSwitch S l r z s R v γ d n rule W)
    (hi : 0 < i) (hin : i ≤ n) (hd : n*|d| ≤ R)
    (hv : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=z then i*d else 0) :
    ¬ visitAvoid S l r z 0 0 V ∧ ¬ tollSwitch S l r z s R v γ d n rule V := by
  obtain ⟨_,hm,e,b,hz,he,hb,h⟩ := h
  refine ⟨(not_congr (visitAvoid.congr (c:=0) hs (fun a ha => by rw [hv a ha,add_zero]))).mp
    (hm i hi hin),?_⟩
  rintro ⟨_,_,e',b',_,he',hb',h'⟩
  have hd' : |(i:ℝ)*d| ≤ R := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin) (abs_nonneg d)).trans hd
  have heq : e = e' := Subtype.ext (he.eq hs he' hd' hv)
  subst e'
  have hsub := Set.inter_subset_inter_right S (Set.Icc_subset_Icc e.property.2.1 (le_refl r))
  have hf (a) (ha : a ∈ S ∩ Icc e.val r) : V a = W a + 0 := by
    rw [hv a (hsub ha),ite_eq_right (hz.trans_le ha.2.1).ne']
  have heq : b = b' := Subtype.ext (((tollTailChoice.congr hf).mp hb).eq hb')
  subst b'
  have hsub' := Set.inter_subset_inter_right S (Set.Icc_subset_Icc (le_refl l) b.property.2.2)
  apply h.2.2 i hi hin
  exact (visitAvoid.congr (c:=0) (hs.subset hsub') (fun a ha => by
    rw [hv a (hsub' ha),add_zero])).mpr h'.2.1

end OracleCount.GridCone
