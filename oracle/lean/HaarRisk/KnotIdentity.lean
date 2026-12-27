module

public import HaarRisk.KnotJoin
public import HaarRisk.KnotResponse
import Mathlib.Tactic

/-! # Risk under selection of a finite set of Gaussian contrasts

See oracle/notes/knot-stein.md, "Selection from a fixed tree".
The base risk is the cost after averaging over the coordinates common to
all fits. The menu can already include such coordinates. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory Set
variable {ι : Type} [DecidableEq ι] [Fintype ι] (M : Menu ι)

omit [DecidableEq ι] [Fintype ι] in
theorem has_winner : ∃ pick : (ι → ℝ) → Finset ι, ∀ z, M.Wins z (pick z) := by
  refine Classical.axiomOfChoice fun z => ?_
  obtain ⟨S,hS,he⟩ := M.top z
  exact ⟨S,hS,fun _ h => (M.score_le h z).trans_eq he⟩

theorem avg_int (base : ℝ) : Integrable (M.avg base) (law ι) :=
  (integrable_const base).add
    (integrable_finsetSum _ fun i _ => (M.weight_int i).const_mul (1 - M.μ i ^ 2))

/-- The integrability of the selected sum also holds for arbitrary tie choices. -/
theorem selected_int (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z))
    (f : ι → (ι → ℝ) → ℝ) (hf : ∀ i, Integrable (f i) (law ι)) :
    Integrable (fun z => ∑ i ∈ pick z, f i z) (law ι) := by
  refine (integrable_finsetSum Finset.univ
    (fun i _ => (hf i).indicator (M.event i))).congr ?_
  filter_upwards [M.ae_mem pick hp] with z hz
  conv_rhs => rw [← Finset.univ_inter (pick z), ← Finset.sum_ite_mem]
  exact Finset.sum_congr rfl fun i _ => by simp only [indicator, mem_ofPred_eq, hz]

theorem loss_int (base : ℝ) (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z)) :
    Integrable (fun z => M.loss base z (pick z)) (law ι) :=
  (integrable_const base).add (M.selected_int pick hp (fun i z => z i^2 - M.μ i^2)
    fun i => (coordinate_int i).sub (integrable_const _))

theorem fixed_int (base : ℝ) (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z)) :
    Integrable (fun z => M.fixed base (pick z)) (law ι) :=
  (integrable_const base).add (M.selected_int pick hp (fun i _ => 1 - M.μ i^2)
    fun _ => integrable_const _)

theorem count_int (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z)) :
    Integrable (fun z => ((pick z).card : ℝ)) (law ι) := by
  simpa using M.selected_int pick hp (fun _ _ => (1:ℝ)) (fun _ => integrable_const _)

theorem loss_credit (base : ℝ) (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z)) :
    (∫ z, M.loss base z (pick z) ∂law ι) = ∫ z, base + ∑ i, M.credit i z ∂law ι := by
  have h : (fun z => M.loss base z (pick z)) =ᵐ[law ι] (fun z => base + ∑ i, M.pay i z) := by
    filter_upwards [M.ae_mem pick hp] with z hz
    unfold loss
    conv_lhs => rw [← Finset.univ_inter (pick z), ← Finset.sum_ite_mem]
    simp only [hz, pay]
  rw [integral_congr_ae h, integral_add (integrable_const _)
    (integrable_finsetSum _ (fun i _ => M.pay_int i)),
    integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => M.credit_int i)),
    integral_finsetSum _ (fun i _ => M.pay_int i),
    integral_finsetSum _ (fun i _ => M.credit_int i)]
  simp_rw [M.pay_eq_credit]

theorem loss_avg (base : ℝ) (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z)) :
    (∫ z, M.loss base z (pick z) ∂law ι) =
      (∫ z, M.avg base z ∂law ι) + ∑ i, ∫ z, M.correction i z ∂law ι := by
  rw [M.loss_credit base pick hp, ← integral_finsetSum _ (fun i _ => M.correction_int i),
    ← integral_add (M.avg_int base) (integrable_finsetSum _ fun i _ => M.correction_int i)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [credit, avg, correction, add_mul, Finset.sum_add_distrib, add_assoc]

/-- Equation (2). The inner integral is over one common uniform draw. -/
theorem refinement_identity (base : ℝ) (pick : (ι → ℝ) → Finset ι)
    (hp : ∀ z, M.Wins z (pick z)) :
    (∫ z, M.loss base z (pick z) ∂law ι) =
      (∫ z, ∫ u in Ioc (0:ℝ) 1, M.fixed base (M.refine z u) ∂volume ∂law ι) +
        ∑ i, ∫ z, M.μ i ^ 2 * M.deficit z i * Real.exp (-(M.deficit z i)) ∂law ι := by
  simp_rw [← M.avg_eq]
  exact M.loss_avg base pick hp

/-- Equation (1), for any lower bound on the risk of nonempty joins. -/
theorem oracle {base target : ℝ} (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z))
    (h : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets → target ≤ M.fixed base (A.biUnion id)) :
    target ≤ ∫ z, M.loss base z (pick z) ∂law ι := by
  rw [M.loss_avg base pick hp]
  apply le_add_of_le_of_nonneg
  · simpa using integral_mono (integrable_const target) (M.avg_int base) (M.avg_lower h)
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun z =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (M.deficit_nonneg z i)) (Real.exp_pos _).le

/-- A refinement-closed menu cannot beat its best independently refitted member. -/
theorem closed_oracle (base : ℝ) (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z))
    (h : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets → A.biUnion id ∈ M.sets) :
    M.sets.inf' M.ne (M.fixed base) ≤ ∫ z, M.loss base z (pick z) ∂law ι :=
  M.oracle pick hp fun A hn hs => Finset.inf'_le _ (h A hn hs)

end OracleCount.Knot.Menu
