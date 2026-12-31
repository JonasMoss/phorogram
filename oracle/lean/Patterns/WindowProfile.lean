module
public import Patterns.Homogeneous
public import Patterns.WindowUniform
import Mathlib.Tactic

/-! # Equality of the profiles for visible finite menus

See oracle/notes/split-patterns.md, section 7.1. The continuous
Wiener path used to move endpoints induces the canonical path law
of the split recursion. The existing profile theorem therefore
supplies the one-interval input to the simultaneous bound.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real HaarRisk
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {P Q : ℝ → ℝ}
    {l r L : ℝ}

/-- Change from a cost on a subinterval to the cost per unit length of
its rescaled tree. The log parameter uses physical length. -/
theorem fold_rel (t : PTree S) (w : ℝ → ℝ) (hL : 0 < L) (hlr : l < r) :
    t.fold (bill L w) l r =
      (r-l) * rel t (log (L*(r-l))) (zoom 1 l r w) := by
  have hp := sub_pos.mpr hlr
  induction t generalizing l r with
  | leaf =>
    rw [PTree.fold,bill,abs_of_pos hp,zoom_value w one_pos hlr,rel,
      two_mul,exp_add,exp_neg,exp_log (mul_pos hL hp)]
    field_simp
  | node i c ih =>
    rw [PTree.fold,rel,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hw := (S i).knot_lt hlr j
    have he : zoom 1 ((S i).knot l r j) ((S i).knot l r (j+1)) w =
        child (S i) j (zoom 1 l r w) := by
      rw [child,zoom_nested w ((S i).cut_nonneg j) ((S i).cut_lt j) ((S i).cut_le j.isLt)]
      unfold Pattern.knot
      rw [mul_comm (r-l),mul_comm (r-l)]
    rw [ih j hw (sub_pos.mpr hw),he,Pattern.knot_diff,mul_comm ((S i).p j),
      ← mul_assoc L,log_mul (mul_pos hL hp).ne' ((S i).pos j).ne',mul_assoc]

theorem optimum_eq (S : ι → Pattern) (w : ℝ → ℝ) (hL : 0 < L) :
    optimum S L w = best S (log L) (zoom 1 0 1 w) := by
  apply iInf_congr
  intro t
  simpa only [sub_zero,mul_one,one_mul] using fold_rel t w hL zero_lt_one

abbrev motion (t : ℝ≥0) (W : Path) : ℝ := W t

/-- Restrict a continuous Wiener path to [0,1], center it and clamp its ends. -/
def canonical (W : Path) := zoom 1 0 1 (path motion W)

theorem canonical_law : MeasurePreserving canonical wiener pathLaw := by
  let X := fun t : ℝ => motion t.toNNReal
  let A := fun t : ℝ => (t.toNNReal : ℝ)
  have hB : IsPreBrownianReal motion wiener := wiener_brownian.toIsPreBrownianReal
  have hx : GaussianClock wiener X A := by
    refine ⟨hB.isGaussianProcess.comp_right Real.toNNReal,
      fun t => ContinuousMap.measurable_eval _,fun t => hB.integral_eval _,?_⟩
    intro s t
    unfold X A
    rw [hB.covariance_eval,(show Monotone Real.toNNReal from fun _ _ h => Real.toNNReal_mono h).map_min]
  apply zoom_law hx zero_lt_one zero_lt_one
  intro u v hu huv _
  simp only [A,Real.coe_toNNReal _ hu,Real.coe_toNNReal _ (hu.trans huv),one_mul]

theorem canonical_eq (W : Path) : zoom 1 0 1 W = canonical W := by
  funext t
  have ha := (atTime_mem (l := 0) (r := 1) zero_le_one t).1
  simp only [canonical,zoom,path,motion,Real.coe_toNNReal _ ha,Real.toNNReal_zero,
    NNReal.coe_zero]

variable [Finite ι]

theorem mean_eq_risk (S : ι → Pattern) (hL : 0 < L) :
    meanCost S motion wiener L = risk S (log L) := by
  unfold meanCost risk
  simp_rw [fun W => optimum_eq S (path motion W) hL]
  exact (integral_map canonical_law.measurable.aemeasurable
    (best_measurable S (log L)).aestronglyMeasurable).symm.trans
      (by rw [canonical_law.map_eq])

/-- Mean absolute convergence controls every fixed lower deviation. -/
theorem unit_lower (hp : Profile S P) : UnitLower S P := by
  intro ε he δ hd
  have small := (hp.limit.comp tendsto_log_atTop).eventually (gt_mem_nhds (mul_pos he hd))
  filter_upwards [eventually_gt_atTop (0:ℝ),small] with D hD h
  let f := fun w => |best S (log D) w - P (log D)|
  have hi : Integrable f pathLaw := ((best_int S _).sub (integrable_const _)).abs
  have sub : {W : Path | optimum S D W < P (log D)-ε} ⊆ canonical ⁻¹' {w | ε ≤ f w} := by
    intro W hw
    change optimum S D W < _ at hw
    rw [optimum_eq S W hD,canonical_eq] at hw
    change ε ≤ |best S (log D) (canonical W)-P (log D)|
    apply le_trans _ (neg_le_abs _)
    linarith
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ?_
  have hm : MeasurableSet {w | ε ≤ f w} := measurableSet_le measurable_const
    ((continuous_abs.measurable).comp ((best_measurable S (log D)).sub_const (P (log D))))
  rw [measureReal_def,← Measure.map_apply canonical_law.measurable hm,canonical_law.map_eq]
  have hk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun w => abs_nonneg _)) hi ε
  exact le_of_mul_le_mul_left (hk.trans h.le) he

theorem mean_profile (hp : Profile S P) {D : ℕ → ℝ} (hd : Tendsto D atTop atTop) :
    Tendsto (fun n => meanCost S motion wiener (D n) - P (log (D n))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ?_ (hp.limit.comp (tendsto_log_atTop.comp hd))
  filter_upwards [hd.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  have h := norm_integral_le_integral_norm (μ := pathLaw)
    (fun w => best S (log (D n)) w-P (log (D n)))
  rw [integral_sub (best_int S _) (integrable_const _),integral_const,probReal_univ,one_smul] at h
  simp only [Real.norm_eq_abs] at h
  rw [mean_eq_risk S hn]
  exact h

#print axioms unit_lower
#print axioms mean_profile

variable [Nonempty ι]

/-- The profile itself satisfies the simultaneous estimate, on any
realization of Brownian motion. -/
theorem profile_simultaneous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {η : ℝ} {D : ℕ → ℝ}
    (hp : Profile S P) (hf : Fine S η) (hη : η ≤ 1)
    (hB : IsBrownianReal B μ) (hd : Tendsto D atTop atTop) :
    Simultaneous S B μ P η D :=
  simultaneous hB hf.pos hη hf.le hp.cont hp.periods hd (unit_lower hp)

variable [Finite κ] [Nonempty κ]

/-- The equality direction of Theorem 10 for finite menus. Compare the
two mean approximations along a positive period shared by both profiles. -/
theorem profile_eq (sub : range S ⊆ range T) (h : Sees S T)
    (hp : Profile S P) (hq : Profile T Q) : P = Q := by
  obtain ⟨η,hη,hf⟩ := exists_fine S
  let i := Classical.arbitrary κ
  let j : Fin (T i).k := ⟨0,(T i).kpos⟩
  let d := -log ((T i).p j)
  have hd : 0 < d := neg_pos.mpr (log_neg ((T i).pos j) ((T i).p_lt j))
  have hd' : d ∈ AddSubgroup.closure (logSteps T) := AddSubgroup.subset_closure ⟨i,j,rfl⟩
  have hpd := h.periods hp.cont hp.periods
    ((AddSubgroup.closure (logSteps T)).le_topologicalClosure hd')
  have hqd := hq.periods _ hd'
  funext x
  let D := fun n : ℕ => exp (x + n*d)
  have hD : Tendsto D atTop atTop := tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_left _ x (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
  have p := transfer_of_unit sub h hf.pos hη hf.le
    (show IsBrownianReal motion wiener from wiener_brownian)
    hp.cont hp.periods hD (mean_profile hp hD) (unit_lower hp)
  have q := mean_profile hq hD
  have diff := q.sub p
  rw [sub_zero] at diff
  have hz : Tendsto (fun _ : ℕ => P x - Q x) atTop (𝓝 0) := by
    refine diff.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [D]
    rw [log_exp,hpd.nat_mul n x,hqd.nat_mul n x]
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz)

/-- Only inclusion and visibility need checking for two finite nonempty menus. -/
theorem common_profile (sub : range S ⊆ range T) (h : Sees S T) :
    ∃ P, Profile S P ∧ Profile T P := by
  obtain ⟨P,hp,_⟩ := exists_profile S
  obtain ⟨Q,hq,_⟩ := exists_profile T
  rw [← profile_eq sub h hp hq] at hq
  exact ⟨P,hp,hq⟩

#print axioms profile_simultaneous
#print axioms profile_eq
#print axioms common_profile

end OracleCount.Patterns.Window
