module
public import Patterns.WindowGrid
import Mathlib.Tactic

/-! # Simultaneous lower bounds for visible windows

See oracle/notes/split-patterns.md, section 7.1. A qualitative
one-interval estimate suffices. Use the exponential recursion at
the grid intervals and a fourth moment for moving endpoints.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {P : ℝ → ℝ}
    {η γ ε δ C d : ℝ} {length : ℕ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ]

private theorem fine_mesh (hd : 0 < d) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∃ N : ℕ, 0 < (N:ℝ) ∧ 2/N ≤ δ ∧
      ((N:ℝ)+1)^2 * exp (-d*L) + ((N:ℝ)+1) * (fourth * (2*L)^4 * (2/N)^2) ≤ γ := by
  have hpow : Tendsto (fun L : ℝ => L^8) atTop atTop := tendsto_pow_atTop (by decide)
  have h₁ : Tendsto (fun L : ℝ => 9*(L^16 * exp (-d*L))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (16:ℕ) d hd).const_mul 9
    simpa only [Real.rpow_natCast,mul_zero] using h
  have h₂ : Tendsto (fun L : ℝ => 192*fourth/L^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have h := h₁.add h₂
  rw [add_zero] at h
  filter_upwards [eventually_ge_atTop (1:ℝ),hpow.eventually_ge_atTop (2/δ),
    h.eventually (gt_mem_nhds hγ)] with L hL hsize hs
  let N := ⌈L^8⌉₊
  have hN : L^8 ≤ (N:ℝ) := Nat.le_ceil _
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hN
  have hsm : (N:ℝ)+1 ≤ 3*L^8 := by
    have ht : (N:ℝ) < L^8+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ (n := 8) hL]
  refine ⟨N,hn,(div_le_iff₀ hn).mpr (by linarith [(div_le_iff₀ hδ).mp (hsize.trans hN)]),?_⟩
  apply le_trans _ hs.le
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsm 2)
      (exp_pos (-d*L)).le).trans_eq ?_
    ring
  · have hf := fourth_pos
    have hh : 2/(N:ℝ) ≤ 2/L^8 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hN
    refine (mul_le_mul hsm (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) hh 2) (by positivity : 0 ≤ fourth*(2*L)^4))
      (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring

private theorem errors (C : ℝ) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 4*ε ≤ γ ∧ ((1+ε)^3-1)*C + 4*ε ≤ γ := by
  have hc : Continuous (fun x : ℝ => ((1+x)^3-1)*C + 4*x) := by fun_prop
  have h₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min 1 (γ/4) :=
    (gt_mem_nhds (lt_min zero_lt_one (by positivity))).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((1+ε)^3-1)*C + 4*ε < γ :=
    (hc.continuousAt.eventually (gt_mem_nhds (show ((1+(0:ℝ))^3-1)*C + 4*0 < γ by
      simpa using hγ))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,hs,hh⟩ := (h₀.and (h₁.and h₂)).exists
  obtain ⟨a,b⟩ := lt_min_iff.mp hs
  exact ⟨ε,he,a.le,by linarith,hh.le⟩

/-- Exponential bounds on deterministic windows give an event
simultaneous over the continuum of roots and all finite trees. -/
theorem simultaneous_of_tail {p : ℝ} (hB : IsBrownianReal B μ)
    (hη : 0 < η) (hf : ∀ i j, η ≤ (S i).p j)
    (hp : 0 < p) (per : Function.Periodic P p) (hc : Continuous P)
    (bd : ∀ x, P x ≤ C) (hl : Tendsto length atTop atTop) (tail : ExpTail S B μ P) :
    Simultaneous S B μ P η length := by
  intro γ hγ _
  obtain ⟨ε,he,he',h₁,h₂⟩ := errors C hγ
  obtain ⟨δ,hδ,control⟩ := profile_control hp per hc he
  obtain ⟨d,hd,M,hM⟩ := tail ε he
  have h₃ := fine_mesh (mul_pos hd (mul_pos hη hγ)) hγ
    (mul_pos (lt_min he hδ) (mul_pos hη hγ))
  have h₄ := hl.atTop_mul_const (mul_pos hη hγ)
  have h₅ := hl.const_mul_atTop (by positivity : 0 < ε^4*η^2)
  filter_upwards [hl.eventually (eventually_gt_atTop (0:ℝ)), hl.eventually h₃,
    h₄.eventually_ge_atTop M,h₄.eventually_ge_atTop (η*ε),
    h₅.eventually_ge_atTop (4*(ε+1))] with n hn hmesh hbig hlarge hsize
  obtain ⟨N,hN,hstep,hprob⟩ := hmesh
  let F := {ω | ¬ GridGood S P η γ ε (length n) N (path B ω)}
  let G := {ω | ¬ Calm (length n) N (path B ω)}
  let E := toMeasurable μ (F ∪ G)
  have hm : MeasurableSet E := measurableSet_toMeasurable _ _
  refine ⟨Eᶜ,hm.compl,?_,?_⟩
  · have hi : μ.real E = μ.real (F ∪ G) := by
      rw [measureReal_def,measureReal_def,measure_toMeasurable]
    have hf' := grid_prob hd hn hη hγ hbig (fun x y => hM (length n) x y hn) N
    have hfail : μ.real (F ∪ G) ≤ γ :=
      (measureReal_union_le _ _).trans ((add_le_add hf' (calm_prob hB hn hN)).trans hprob)
    rw [measureReal_compl hm,hi,probReal_univ]
    exact sub_le_sub le_rfl hfail
  · filter_upwards with ω hω
    have hnot : ω ∉ F ∪ G := fun h => hω (subset_toMeasurable _ _ h)
    have hg : GridGood S P η γ ε (length n) N (path B ω) :=
      Classical.byContradiction fun h => hnot (Or.inl h)
    have hcalm : Calm (length n) N (path B ω) := Classical.byContradiction fun h => hnot (Or.inr h)
    exact from_grid ⟨hn,he,he',hη,hsize,hcalm⟩ hN hf hg hγ h₁ h₂ bd hδ control hstep hlarge

/-- The only probability input about the old optimum is on [0,1].
It may converge arbitrarily slowly. -/
theorem simultaneous [Finite ι] [Nonempty ι] (hB : IsBrownianReal B μ)
    (hη : 0 < η) (hη' : η ≤ 1) (hf : ∀ i j, η ≤ (S i).p j)
    (hc : Continuous P)
    (per : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z)
    (hl : Tendsto length atTop atTop) (fixed : UnitLower S P) :
    Simultaneous S B μ P η length := by
  let := Fintype.ofFinite ι
  have step (i) (j : Fin (S i).k) : -log ((S i).p j) ∈ AddSubgroup.closure (logSteps S) :=
    AddSubgroup.subset_closure ⟨i,j,rfl⟩
  let i := Classical.arbitrary ι
  let j : Fin (S i).k := ⟨0,(S i).kpos⟩
  have hp := neg_pos.mpr (log_neg ((S i).pos j) ((S i).p_lt j))
  have hper := per _ (step i j)
  obtain ⟨C,hC⟩ := (hper.isBounded_of_continuous hp.ne' hc).exists_norm_le
  have bd (x : ℝ) : P x ≤ C := (le_abs_self _).trans (hC _ (mem_range_self x))
  have h₀ := (norm_nonneg _).trans (hC _ (mem_range_self 0))
  apply simultaneous_of_tail hB hη hf hp hper hc bd hl
  apply amplify hB.toIsPreBrownianReal hη hη' hf _ h₀ bd (unit_to_pointwise hB fixed)
  intro k m x
  simpa only [neg_neg] using (per _ (step k m)).neg x

theorem transfer_of_unit [Finite ι] [Nonempty ι] [Finite κ]
    (hsub : range S ⊆ range T) (h : Sees S T)
    (hη : 0 < η) (hη' : η ≤ 1) (hf : ∀ i j, η ≤ (S i).p j)
    (hB : IsBrownianReal B μ) (hp : Continuous P)
    (hper : ∀ z ∈ AddSubgroup.closure (logSteps S), Function.Periodic P z)
    (hl : Tendsto length atTop atTop)
    (old : Tendsto (fun n => meanCost S B μ (length n) - P (log (length n))) atTop (𝓝 0))
    (fixed : UnitLower S P) :
    Tendsto (fun n => meanCost T B μ (length n) - P (log (length n))) atTop (𝓝 0) :=
  mean_transfer hsub h hη hη' hf hB hp hper hl old (simultaneous hB hη hη' hf hp hper hl fixed)

#print axioms simultaneous
#print axioms transfer_of_unit

end OracleCount.Patterns.Window
