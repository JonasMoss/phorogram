module
public import GridCounts.StableSlopeTrace
import Mathlib.Tactic

/-! # Independence of Brownian traces on successive cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Cut the Brownian path at a deterministic boundary. The centered trace
to its right is independent of the full trace to its left. Each earlier
cell can be read from that full trace by restriction and recentering.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem slopeTrace_pair {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IndepFun (slopeTrace a b) (slopeTrace c d) lineLaw := by
  let B := fun (x : ℝ≥0) p => linePath p (a+x) - linePath p a
  let r := (b-a).toNNReal
  have hr : a+(r:ℝ) = b := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]; ring
  let j := fun t : ℝ => (⟨(min b (max a t) - a).toNNReal,
    Real.toNNReal_le_toNNReal (sub_le_sub (min_le_left _ _) le_rfl)⟩ : Iic r)
  have hj : slopeTrace a b = (fun y : Iic r → ℝ => fun t => y (j t)) ∘
      (fun p (q : Iic r) => B q p) := by
    funext p t
    have hm := le_min hab (le_max_left a t)
    have he : a + ((j t).val:ℝ) = min b (max a t) := by
      simp only [j,Real.coe_toNNReal _ (sub_nonneg.mpr hm)]
      ring
    simp only [Function.comp_apply,B,he,slopeTrace]
  let k := fun t : ℝ => (t-b).toNNReal
  have hk (x : ℝ) (hx : b ≤ x) : a+((r+k x:ℝ≥0):ℝ) = x := by
    rw [NNReal.coe_add,← add_assoc,hr,show (k x:ℝ) = x-b from
      Real.coe_toNNReal _ (sub_nonneg.mpr hx),add_sub_cancel]
  have he : slopeTrace c d =
      (fun y : ℝ≥0 → ℝ => fun t => y (k (min d (max c t))) - y (k c)) ∘
        (fun p q => B (r+q) p - B r p) := by
    funext p t
    simp only [Function.comp_apply,B,slopeTrace,hk c hbc,
      hk _ (hbc.trans (le_min hcd (le_max_left c t))),sub_sub_sub_cancel_right]
  rw [hj,he]
  exact ((linePath_brownian a).toIsPreBrownianReal.indepFun_shift r).symm.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
    (Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))

private theorem trace_restrict {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (fun y : ℝ → ℝ => fun t => y (min c (max b t)) - y b) ∘ slopeTrace a d = slopeTrace b c := by
  funext p t
  have hm : min c (max b t) ∈ Icc a d :=
    ⟨hab.trans (le_min hbc (le_max_left _ _)),(min_le_left _ _).trans hcd⟩
  simp only [Function.comp_apply,slopeTrace,max_eq_right hm.1,min_eq_right hm.2,
    max_eq_right hab,min_eq_right (hbc.trans hcd),sub_sub_sub_cancel_right]

theorem cell_trace_indep {a D : ℝ} (hD : 0 < D) :
    iIndepFun (fun i : ℕ => slopeTrace (a+i*D) (a+((i:ℝ)+1)*D)) lineLaw := by
  let q (i : ℕ) := a+(i:ℝ)*D
  have hq : Monotone q := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hD.le) a
  have ha (i) : a ≤ q i := le_add_of_nonneg_right (by positivity)
  suffices h : iIndepFun (fun i => slopeTrace (q i) (q (i+1))) lineLaw by
    simpa only [q,Nat.cast_add,Nat.cast_one] using h
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S E hE
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hlt ih =>
    have hi : i ∉ S := fun hi => (hlt i hi).false
    have hS (j) (hj : j ∈ S) := hE j (Finset.mem_insert_of_mem hj)
    have hind := slopeTrace_pair (ha i) le_rfl (hq (Nat.le_succ i))
    rw [Finset.prod_insert hi,← ih hS,Finset.set_biInter_insert]
    apply (IndepFun_iff _ _ _).mp hind.symm
    · exact ⟨_,hE _ (Finset.mem_insert_self _ _),rfl⟩
    · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      let f := fun y : ℝ → ℝ => fun t => y (min (q (j+1)) (max (q j) t)) - y (q j)
      have hf : Measurable f :=
        Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
      refine ⟨f ⁻¹' E j,(hS j hj).preimage hf,?_⟩
      rw [← preimage_comp, show f ∘ slopeTrace a (q i) = _ from
        trace_restrict (ha j) (hq (Nat.le_succ j)) (hq (hlt j hj))]

end OracleCount.GridCone
