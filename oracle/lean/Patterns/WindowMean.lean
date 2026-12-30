module
public import Patterns.GroupRisk
public import Patterns.WindowTransfer
import Mathlib.Tactic

/-! # From simultaneous interval bounds to equal Brownian mean limits

See oracle/notes/split-patterns.md, section 7.1. Inclusion gives one
inequality. For the other, compare every new tree on the same event.
A coarse tree pays for its largest cell by bias alone. The simultaneous
lower bound for the old menu is a hypothesis here.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern}
    {η γ L : ℝ} {P w : ℝ → ℝ}

private theorem copy_node (j : κ) (Q : Pattern) (he : Q = T j)
    (c : Fin Q.k → PTree T) :
    ∃ u : PTree T, ∀ (d : Cost) l r, u.fold d l r =
      ∑ k, (c k).fold d (Q.knot l r k) (Q.knot l r (k+1)) := by
  subst Q
  exact ⟨.node j c,fun _ _ _ => rfl⟩

theorem copy_tree (hsub : range S ⊆ range T) (t : PTree S) :
    ∃ u : PTree T, ∀ (d : Cost) l r, u.fold d l r = t.fold d l r := by
  induction t with
  | leaf => exact ⟨.leaf,fun _ _ _ => rfl⟩
  | node i c ih =>
    choose f hf using ih
    obtain ⟨j,hj⟩ := hsub (mem_range_self i)
    obtain ⟨u,hu⟩ := copy_node j (S i) hj.symm f
    exact ⟨u,fun d l r => by simp only [hu,PTree.fold,hf]⟩

theorem nested (hsub : range S ⊆ range T) (hL : 0 < L) :
    optimum T L w ≤ optimum S L w := by
  apply le_ciInf
  intro t
  obtain ⟨u,hu⟩ := copy_tree hsub t
  exact (opt_le hL u).trans_eq (hu _ 0 1)

private theorem bill_pos (hL : 0 < L) (x y : ℝ) : 0 ≤ bill L w x y := by
  unfold bill
  positivity

private theorem zero_fold (t : PTree T) (x y : ℝ) :
    t.fold (fun _ _ => 0) x y = 0 := by
  induction t generalizing x y with
  | leaf => rfl
  | node i c ih => simp only [PTree.fold,ih,Finset.sum_const_zero]

theorem coarse (hL : 0 < L) (hγ : 0 < γ) (u : PTree T)
    {e : ℝ × ℝ} (he : e ∈ u.bins 0 1) (hw : γ/2 ≤ e.2-e.1) :
    L^2 * (γ/2)^3 / 12 ≤ u.fold (bill L w) 0 1 := by
  have h := u.fold_raise (f := fun _ _ => 0) (g := bill L w)
    (fun _ _ => bill_pos hL _ _) he
  rw [zero_fold,sub_zero,sub_zero] at h
  have hs := hw.trans (le_abs_self _)
  refine le_trans ?_ h
  unfold bill
  exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3) (sq_nonneg _))
    (by norm_num)) (by positivity)

/-- A pathwise comparison for the unrestricted infimum. -/
theorem optimum_lower (h : Sees S T) (hη : 0 < η) (hη' : η ≤ 1)
    (hf : ∀ i j, η ≤ (S i).p j) (hγ : 0 < γ) (hg : γ < 1/4)
    (hL : 0 < L) (hw : Continuous w) (hp : Continuous P)
    (hper : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z)
    (hb : Blocks S (bill L w) P η γ) :
    min ((1-4*γ) * P 0) (L^2 * (γ/2)^3 / 12) ≤ optimum T L w := by
  have hd (x y : ℝ) (hxy : x < y) :
      ContinuousAt (Function.uncurry (bill L w)) (x,y) := by
    have ne : |y-x| ≠ 0 := (abs_pos.mpr (sub_pos.mpr hxy).ne').ne'
    change ContinuousAt (fun z : ℝ × ℝ =>
      L^2 * |z.2-z.1|^3 / 12 + (w z.2 - w z.1)^2 / |z.2-z.1| / L) (x,y)
    fun_prop (disch := first | exact ne | exact hL.ne' | norm_num)
  apply le_ciInf
  intro u
  by_cases hu : ∀ e ∈ u.bins 0 1, e.2-e.1 ≤ γ/2
  · exact min_le_of_left_le (transfer h hη hη' hf hγ hg hd
      (fun x y _ => bill_pos hL x y) hp hper hb u hu)
  · push Not at hu
    obtain ⟨e,he,hwide⟩ := hu
    exact min_le_of_right_le (coarse hL hγ u he hwide.le)

#print axioms optimum_lower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ]

/-- One measurable event for all the old intervals at a fixed scale.
No joint measurability of an optimizing tree or interval is assumed. -/
def Simultaneous (S : ι → Pattern) (B : ℝ≥0 → Ω → ℝ) (μ : Measure Ω)
    (P : ℝ → ℝ) (η : ℝ) (length : ℕ → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/4 → ∀ᶠ n in atTop, ∃ E : Set Ω,
    MeasurableSet E ∧ 1-γ ≤ μ.real E ∧
    ∀ᵐ ω ∂μ, ω ∈ E → Blocks S (bill (length n) (path B ω))
      (fun x => P (log (length n) + x) - γ) η γ

theorem mean_lower [Finite κ] (h : Sees S T) (hη : 0 < η) (hη' : η ≤ 1)
    (hf : ∀ i j, η ≤ (S i).p j) (hγ : 0 < γ) (hg : γ < 1/4)
    (hL : 0 < L) (hB : IsBrownianReal B μ) (hp : Continuous P)
    (hper : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z)
    (hsize : (1-4*γ) * P 0 ≤ L^2 * (γ/2)^3 / 12)
    (E : Set Ω) (he : MeasurableSet E) (hm : 1-γ ≤ μ.real E)
    (hb : ∀ᵐ ω ∂μ, ω ∈ E → Blocks S (bill L (path B ω)) P η γ) :
    (1-γ) * ((1-4*γ) * P 0) ≤ meanCost T B μ L := by
  let k := (1-4*γ) * P 0
  have nonneg (ω : Ω) : 0 ≤ optimum T L (path B ω) :=
    le_ciInf fun t => Grouping.cost_nonneg hL t _ _
  have low : (1-γ) * k ≤ μ.real E * max k 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left k 0) (by linarith : 0 ≤ 1-γ)).trans
      (mul_le_mul_of_nonneg_right hm (le_max_right _ _))
  have hi : (∫ ω, E.indicator (fun _ => max k 0) ω ∂μ) ≤ meanCost T B μ L := by
    apply integral_mono_ae ((integrable_const _).indicator he) (opt_int hB.toIsPreBrownianReal hL)
    filter_upwards [hB.cont,hb] with ω hc hs
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      have hw : Continuous (path B ω) := hc.comp continuous_real_toNNReal
      have hlow := optimum_lower h hη hη' hf hγ hg hL hw hp hper (hs hω)
      rw [min_eq_left hsize] at hlow
      exact max_le hlow (nonneg ω)
    · rw [indicator_of_notMem hω]
      exact nonneg ω
  rw [integral_indicator_const _ he,smul_eq_mul] at hi
  exact low.trans hi

/-- Visibility transfers the old profile along any divergent sequence
of lengths, provided the old estimates hold simultaneously on blocks.
No limit for the enlarged menu is assumed. -/
theorem mean_transfer [Nonempty ι] [Finite ι] [Finite κ]
    (hsub : range S ⊆ range T) (h : Sees S T)
    (hη : 0 < η) (hη' : η ≤ 1) (hf : ∀ i j, η ≤ (S i).p j)
    (hB : IsBrownianReal B μ) (hp : Continuous P)
    (hper : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z)
    {length : ℕ → ℝ} (hl : Tendsto length atTop atTop)
    (old : Tendsto (fun n => meanCost S B μ (length n) - P (log (length n))) atTop (𝓝 0))
    (blocks : Simultaneous S B μ P η length) :
    Tendsto (fun n => meanCost T B μ (length n) - P (log (length n))) atTop (𝓝 0) := by
  have large := hl.eventually (eventually_gt_atTop (0:ℝ))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    let i := Classical.arbitrary ι
    let j : Fin (S i).k := ⟨0,(S i).kpos⟩
    have hpos := neg_pos.mpr (log_neg ((S i).pos j) ((S i).p_lt j))
    have period := hper _ (AddSubgroup.subset_closure
      (show -log ((S i).p j) ∈ logSteps S from ⟨i,j,rfl⟩))
    obtain ⟨C,hC⟩ := (period.isBounded_of_continuous hpos.ne' hp).exists_norm_le
    have bound (x : ℝ) : P x ≤ C := (le_abs_self _).trans (hC _ (mem_range_self x))
    let f := fun y : ℝ => (1-y)*((1-4*y)*(C-y)) - C
    have hc : Continuous f := by unfold f; fun_prop
    have hsmall : ∀ᶠ γ : ℝ in 𝓝[>] 0, b < f γ :=
      (hc.continuousAt.eventually (lt_mem_nhds (show b < f 0 by simpa [f] using hb))).filter_mono
        nhdsWithin_le_nhds
    have hγ : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < γ := self_mem_nhdsWithin
    have hg : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < 1/4 :=
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds
    obtain ⟨γ,hγ,hg,hbγ⟩ := (hγ.and (hg.and hsmall)).exists
    have hsize : Tendsto (fun n => length n ^ 2 * (γ/2)^3 / 12) atTop atTop := by
      simp only [div_eq_mul_inv]
      exact (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hl).atTop_mul_const
        (by positivity : 0 < (γ*2⁻¹)^3)).atTop_mul_const (by norm_num : 0 < (12:ℝ)⁻¹)
    filter_upwards [large,blocks γ hγ hg,hsize.eventually_ge_atTop ((1-4*γ)*(C-γ))]
      with n hn ev hs
    obtain ⟨E,he,hm,hevent⟩ := ev
    let Q := fun x => P (log (length n) + x) - γ
    have hQ : Continuous Q := by unfold Q; fun_prop
    have Qper : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic Q z := by
      intro z hz x
      unfold Q
      rw [← add_assoc,hper z hz]
    have hbase : Q 0 = P (log (length n)) - γ := by simp [Q]
    have hS : (1-4*γ) * Q 0 ≤ length n ^ 2 * (γ/2)^3 / 12 := by
      rw [hbase]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub (bound _) le_rfl) (by linarith)).trans hs
    have low := mean_lower h hη hη' hf hγ hg hn hB hQ Qper hS E he hm hevent
    rw [hbase] at low
    have le : (1-γ)*(1-4*γ) ≤ 1 := by nlinarith
    unfold f at hbγ
    linarith only [hbγ,low,mul_nonneg (sub_nonneg.mpr le)
      (sub_nonneg.mpr (bound (log (length n))))]
  · intro b hb
    filter_upwards [large,old.eventually (gt_mem_nhds hb)] with n hn hsmall
    have le : meanCost T B μ (length n) ≤ meanCost S B μ (length n) :=
      integral_mono (opt_int hB.toIsPreBrownianReal hn) (opt_int hB.toIsPreBrownianReal hn)
        fun _ => nested hsub hn
    exact lt_of_le_of_lt (sub_le_sub le le_rfl) hsmall

#print axioms mean_transfer

end OracleCount.Patterns.Window
