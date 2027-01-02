module
public import Penalised.ErrorBudget
public import Penalised.ErrorCompare
public import Penalised.ErrorEnvelope
import Mathlib.Tactic

/-! The total comparison error vanishes uniformly over the tilt interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem sumError_coupling (p : ℝ) {f : ℝ → ℝ} {c a ε η : ℝ} {J : ℕ}
    {w : ℕ → ℝ} {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}
    (hf : H1Density f) (hc : 0 < c) (ha : 0 < a) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, (∀ i, 0 ≤ x n i) ∧ (∀ i, x n i+w n*J ≤ 1) ∧
      (∀ i, a ≤ f (x n i)) ∧ (∀ i j, i<j → x n i+w n*J ≤ x n j))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (P : Fin (k n) → Ω → Path),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
        (∀ i, HasLaw (P i) wiener μ) ∧
        iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ ∧
        μ.real {ω | ¬CloseCosts f (x n) (w n) p J (X ω) P ω ε} ≤ η := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  have hm : 0 < M+1 := by linarith [(norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)]
  obtain ⟨K,hK,hA⟩ := envelope_tight hf hc ha hJ hw (half_pos hη)
  obtain ⟨d,hd,hbudget⟩ := sumError_small (p := p) hc hm hK hJ hw he
  filter_upwards [hx,width_window hc zero_lt_one hw,hA,hbudget,
    empirical_coupling hf hc ha hJ hw hx (half_pos hd) (half_pos hη),
    clockDrift hf hc ha hJ hw hx (half_pos hd)] with n h hn henv hcost hcpl hsig
  obtain ⟨hl,hr,hF,ho⟩ := h
  obtain ⟨Ω,m,μ,prob,X,P,hX,hP,hi,hgood⟩ := hcpl
  obtain ⟨S,hS,hs⟩ := hsig
  have hpos := hn.2.1
  have hcap (i) : 0 < f (x n i) ∧ f (x n i) ≤ M+1 := by
    have hmem : x n i ∈ Icc (0:ℝ) 1 :=
      ⟨hl i,(le_add_of_nonneg_right (by positivity : 0 ≤ w n*J)).trans (hr i)⟩
    have hv := hM _ hmem
    rw [ext_eq hmem,Real.norm_eq_abs] at hv
    exact ⟨ha.trans_le (hF i),by linarith [le_abs_self (f (x n i))]⟩
  have htail := henv hP (x n) hl hr hF ho
  refine ⟨Ω,m,μ,prob,X,P,hX,hP,hi,?_⟩
  refine le_trans ?_ ((add_le_add hgood htail).trans_eq (add_halves η))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hbad
  by_contra hno
  obtain ⟨h1,h2⟩ := not_or.mp hno
  simp only [mem_ofPred_eq,not_not] at h1 h2
  obtain ⟨A,hAs,hAp,hZ,hb⟩ := h2
  apply hbad
  refine closeCosts_of_paths hf (by have := hn.1; omega) hpos hl hr
    (fun i => (hcap i).1) h1 hS hs hAp hZ hb ?_
  intro δ hδ hδs
  exact hcost (block_count hJ hpos hl hr ho) hcap hAp hδ hAs hδs

end OracleCount.Penalised.Local
