module

public import MeshExcess.LowerSwap

/-! # Partitions that avoid some mesh points cost more in the mean

Corollary 10 of `oracle/notes/wip/mesh-lower.md`. The mesh has small gaps of any widths, and E is a
set of centres: mesh points with equal gaps on both sides that are not close to the ends. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk SharpCount.Mesh

variable {p W : ℕ → ℝ} {μ K : ℝ} {M e : ℕ} {S : Set ℕ} {π : Finset ℕ}

/-- Least cost of a partition of the cells 0, …, M-1 without knots in S. -/
def leastCost (p W : ℕ → ℝ) (S : Set ℕ) (M : ℕ) : ℝ :=
  ⨅ π : {π : Finset ℕ // Avoids S M π}, total p W π.1 0 M

instance (S : Set ℕ) (M : ℕ) : Finite {π : Finset ℕ // Avoids S M π} := by
  have h : {π | Avoids S M π} ⊆ ((Finset.range (M+1)).powerset : Set (Finset ℕ)) := fun π h =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 fun k hk =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (h.le k hk)))
  exact ((Finset.finite_toSet _).subset h).to_subtype

theorem leastCost_le (h : Avoids S M π) : leastCost p W S M ≤ total p W π 0 M :=
  ciInf_le (Set.finite_range _).bddBelow (⟨π, h⟩ : {π : Finset ℕ // Avoids S M π})

/-- A lower bound for all partitions is a lower bound for the least cost. -/
theorem le_leastCost (h0 : Avoids S M π) (h : ∀ σ, Avoids S M σ → K ≤ total p W σ 0 M) :
    K ≤ leastCost p W S M :=
  haveI : Nonempty {π : Finset ℕ // Avoids S M π} := ⟨⟨π, h0⟩⟩
  le_ciInf fun σ => h σ.1 σ.2

/-- A single bin. -/
theorem avoids_one (h0 : 0 ∉ S) (hM : M ∉ S) : Avoids S M {0, M} := by
  refine ⟨by simp, by simp, fun k hk => ?_, fun k hk => ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk <;> rcases hk with rfl | rfl
  exacts [Nat.zero_le _, le_rfl, h0, hM]

theorem path_meas (p : ℕ → ℝ) (l : ℕ) : Measurable fun g => path p g l := by
  unfold path; fun_prop

theorem total_meas (p : ℕ → ℝ) (π : Finset ℕ) (a b : ℕ) :
    Measurable fun g => total p (path p g) π a b := by
  refine Finset.measurable_sum _ fun x _ => ?_
  unfold onCell
  split_ifs
  · have := path_meas p
    unfold binCost
    fun_prop
  · exact measurable_const

theorem path_sq_int (p : ℕ → ℝ) (l : ℕ) : Integrable (fun g => path p g l ^ 2) gaussLaw := by
  have h : MemLp (fun g => path p g l) 2 gaussLaw := by
    unfold path
    refine memLp_finsetSum _ fun k _ => MemLp.const_mul ?_ _
    have h1 := gaussLaw_sum_sq_integrable {k}
    simp only [Finset.sum_singleton] at h1
    exact (memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable).2 h1
  exact h.integrable_sq

theorem leastCost_meas (p : ℕ → ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => leastCost p (path p g) S M := by
  unfold leastCost
  exact Measurable.iInf fun π => total_meas p π.1 0 M

theorem leastCost_int (h : IsMesh p μ) (hM : 0 < M) (h0 : 0 ∉ S) (hMS : M ∉ S) :
    Integrable (fun g => leastCost p (path p g) S M) gaussLaw := by
  have hA := avoids_one h0 hMS
  have hi : Integrable (fun g => binCost p (path p g) 0 M) gaussLaw := by
    have h1 : ∀ g, path p g 0 = 0 := fun g => by simp [path]
    simp only [binCost, h1, sub_zero]
    exact (integrable_const _).add ((path_sq_int p M).div_const _)
  refine hi.mono' (leastCost_meas p S M).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (le_leastCost hA fun σ hσ =>
    total_nonneg h hσ.zero hσ.last (Nat.zero_le _))]
  refine (leastCost_le hA).trans_eq (total_bin hA.zero hA.last hM fun k hk hk' => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  omega

/-- **Corollary 10.** Partitions without knots at the centres in E cost more in the mean. The gaps
may have any widths up to μ. -/
theorem mean_excess : ∃ μ > 0, ∃ c > 0, ∀ {p : ℕ → ℝ} {M : ℕ} {E : Finset ℕ}, IsMesh p μ → 0 < M →
    (∀ e ∈ E, IsCentre p M e) →
    ∫ g, leastCost p (path p g) ∅ M ∂gaussLaw +
        c * ∑ e ∈ E, (p (e+1) - p e) * √(p (e+1) - p e) ≤
      ∫ g, leastCost p (path p g) E M ∂gaussLaw := by
  classical
  obtain ⟨μ, hμ, hμ', c, hc, H⟩ := peak_prob
  refine ⟨μ, hμ, c/25, by positivity, fun {p M E} h hM hE => ?_⟩
  have h0 : 0 ∉ (E : Set ℕ) := fun h => (hE 0 h).pos.false
  have hME : M ∉ (E : Set ℕ) := fun h => (hE M h).lt.false
  let r (e : ℕ) : ℝ := p (e+1) - p e
  let J (e : ℕ) (g : ℕ → ℝ) : ℝ := (peakEv p M e).indicator (fun _ => √(r e)/25) g
  have hJ (e : ℕ) : Integrable (J e) gaussLaw :=
    (integrable_const _).indicator (peakEv_meas p M e)
  have key (g : ℕ → ℝ) : leastCost p (path p g) ∅ M + ∑ e ∈ E, J e g ≤
      leastCost p (path p g) E M := by
    refine le_leastCost (avoids_one h0 hME) fun π hπ => ?_
    have hS : Avoids ((E.filter fun e => g ∈ peakEv p M e : Finset ℕ) : Set ℕ) M π :=
      ⟨hπ.zero, hπ.last, hπ.le, fun k hk h => hπ.avoid k hk (Finset.mem_filter.1 h).1⟩
    obtain ⟨σ, h1, h2⟩ := swap_all (W := path p g) h hμ' (fun e he =>
      ⟨hE e (Finset.mem_filter.1 he).1, peak_good h (hE e (Finset.mem_filter.1 he).1)
        (Finset.mem_filter.1 he).2⟩) hS
    refine le_trans (add_le_add (leastCost_le h1) (le_of_eq ?_)) h2
    rw [Finset.sum_div, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by simp only [J, indicator, r]
  have i0 := leastCost_int (S := ∅) h hM (notMem_empty _) (notMem_empty _)
  have i1 := leastCost_int h hM h0 hME
  have hs : Integrable (fun g => ∑ e ∈ E, J e g) gaussLaw := integrable_finsetSum _ fun e _ => hJ e
  refine le_trans ?_ (integral_mono (i0.add hs) i1 key)
  simp only [Pi.add_apply]
  rw [integral_add i0 hs, integral_finsetSum _ fun e _ => hJ e]
  refine add_le_add_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have h3 := H h (hE e he)
  have h4 : 0 ≤ √(r e) := Real.sqrt_nonneg _
  simp only [J]
  rw [integral_indicator_const _ (peakEv_meas p M e), smul_eq_mul]
  calc _ = c * r e * (√(r e)/25) := by simp only [r]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

end OracleCount.MeshExcess
