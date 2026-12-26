module
public import Penalised.FastRareTransfer
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Two exterior comparisons on one tile. Source and shifted events
can live on different spaces. Joint failure costs are paid once per tile. -/
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CurveAudit
open MeasureTheory Set Function
variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {E X : ι → Set Ω} {Y : ι → Set Ξ} {p r : ℝ}

/-- Upper comparison. The revealed near-winners can overlap, but their
shifted images Y are disjoint and force a cut outside the failure event. -/
theorem tile_upper {M F : Set Ω} {N G : Set Ξ}
    (hr : 0 < r) (hp : 0 ≤ p)
    (cover : M ⊆ (⋃ i, X i) ∪ F)
    (scan : ∀ i, μ.real (X i) ≤ p * μ.real (E i))
    (shift : ∀ i, r * μ.real (E i) ≤ ν.real (Y i))
    (disj : Pairwise (Disjoint on Y)) (meas : ∀ i, MeasurableSet (Y i))
    (force : (⋃ i, Y i) ⊆ N ∪ G) :
    μ.real M ≤ p * ((ν.real N + ν.real G) / r) + μ.real F := by
  have h : ∑ i, μ.real (E i) ≤ (ν.real N + ν.real G) / r := by
    rw [le_div_iff₀ hr, mul_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => shift i)).trans ?_
    rw [← measureReal_iUnion_fintype disj meas]
    exact (measureReal_mono force).trans (measureReal_union_le _ _)
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ le_rfl))
  refine (measureReal_iUnion_fintype_le X).trans
    ((Finset.sum_le_sum (fun i _ => scan i)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hp

/-- Lower comparison. Y covers the trimmed cuts before the second shift.
The shifted tests E force a mark on scan success X outside F. -/
theorem tile_lower {M F : Set Ω} {N G : Set Ξ}
    (hr : 0 ≤ r) (hp : 0 ≤ p)
    (cover : N ⊆ (⋃ i, Y i) ∪ G)
    (shift : ∀ i, r * ν.real (Y i) ≤ μ.real (E i))
    (scan : ∀ i, p * μ.real (E i) ≤ μ.real (X i))
    (sub : ∀ i, X i ⊆ E i) (disj : Pairwise (Disjoint on E))
    (meas : ∀ i, MeasurableSet (X i))
    (force : (⋃ i, X i) ⊆ M ∪ F) :
    p * (r * (ν.real N - ν.real G)) - μ.real F ≤ μ.real M := by
  have h : ν.real N - ν.real G ≤ ∑ i, ν.real (Y i) :=
    sub_le_iff_le_add.mpr ((measureReal_mono cover).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_iUnion_fintype_le Y) le_rfl)))
  have hd : Pairwise (Disjoint on X) :=
    fun i j hij => (disj hij).mono (sub i) (sub j)
  rw [sub_le_iff_le_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr) hp).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ =>
    (mul_le_mul_of_nonneg_left (shift i) hp).trans (scan i))).trans ?_
  rw [← measureReal_iUnion_fintype hd meas]
  exact (measureReal_mono force).trans (measureReal_union_le _ _)


/-- A one-unit global score allowance cannot be spent separately on each
tile. Rank the offending cuts along the skeleton. Any subfamily separated
by at least two ranks admits simultaneous replacements. -/
theorem violation_budget [IsProbabilityMeasure μ] {F : ι → Set Ω}
    (meas : ∀ i, MeasurableSet (F i)) {gain : ℝ} (hg : 0 < gain)
    (rank : Ω → ι → ℕ)
    (distinct : ∀ ω i j, ω ∈ F i → ω ∈ F j → i ≠ j → rank ω i ≠ rank ω j)
    (budget : ∀ ω (S : Finset ι), (∀ i ∈ S, ω ∈ F i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        rank ω i + 1 < rank ω j ∨ rank ω j + 1 < rank ω i) →
      gain * S.card ≤ 1) :
    ∑ i, μ.real (F i) ≤ 2 / gain := by
  classical
  obtain ⟨hi, he⟩ := candidate_integral (μ := μ) (X := fun _ _ => (1 : ℝ)) meas
    (fun _ => integrableOn_const (by finiteness))
  have h := integral_mono hi (integrable_const (μ := μ) (2 / gain)) (by
    intro ω
    let S := Finset.univ.filter (fun i => ω ∈ F i)
    let evenRank := fun i => rank ω i % 2 = 0
    have bound (P : ι → Prop) [DecidablePred P]
        (hp : ∀ i j, P i → P j → rank ω i % 2 = rank ω j % 2) :
        gain * (S.filter P).card ≤ 1 := by
      have mem (i : ι) (h : i ∈ S.filter P) : ω ∈ F i :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      refine budget ω _ mem ?_
      intro i hi j hj hij
      have hn := distinct ω i j (mem i hi) (mem j hj) hij
      have hm := hp i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      omega
    have h₀ := bound evenRank (fun _ _ a b => a.trans b.symm)
    have h₁ := bound (fun i => ¬ evenRank i) (by unfold evenRank; intros; omega)
    have hc : (∑ i, (F i).indicator (fun _ => (1 : ℝ)) ω) = (S.card : ℝ) := by
      simp [S, Set.indicator]
    dsimp only
    rw [hc, le_div_iff₀ hg, mul_comm, ← Finset.card_filter_add_card_filter_not (s := S) evenRank]
    push_cast
    linarith)
  rw [he] at h
  simpa using h

/-- Average the actual selected marks over an independent grid phase.
Only the retention measure for each individual cut is needed, even for
perfectly correlated marks. Pad a variable-length list with zero weights. -/
theorem phase_average (weight : ι → Ω → ℝ) (keep : ι → Ω → Set Ξ) (θ : ℝ)
    (meas : ∀ i ω, MeasurableSet (keep i ω))
    (retain : ∀ i ω, ν.real (keep i ω) = θ)
    (hi : Integrable (fun z : Ω × Ξ =>
      ∑ i, (keep i z.1).indicator (fun _ => weight i z.1) z.2) (μ.prod ν)) :
    (∫ t, ∫ ω, ∑ i, (keep i ω).indicator (fun _ => weight i ω) t ∂μ ∂ν) =
      θ * ∫ ω, ∑ i, weight i ω ∂μ := by
  rw [← integral_integral_swap (f := fun ω t =>
    ∑ i, (keep i ω).indicator (fun _ => weight i ω) t) hi, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have h := (candidate_integral (μ := ν) (X := fun i _ => weight i ω)
    (fun i => meas i ω) (fun _ => integrableOn_const (by finiteness))).2
  simpa only [setIntegral_const, retain, smul_eq_mul, Finset.mul_sum] using h

end OracleCount.Penalised.Extreme.Fast.CurveAudit
