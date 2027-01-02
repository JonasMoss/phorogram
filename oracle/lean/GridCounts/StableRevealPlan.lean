module
public import GridCounts.StableTollChoice
import Mathlib.Tactic

/-! # Endpoints stable under cell deletion

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Plans can use path heights and grid costs as long as deleting sites
outside a witness leaves the chosen endpoint unchanged.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

/-- A uniquely specified endpoint test that remains valid on subgrids
retaining the reference and an optimal signed prefix. -/
structure RevealPlan (v : ℝ) where
  test : Set ℝ → (ℝ → ℝ) → ℝ → ℝ → (ℕ → ℝ) → ℕ → Prop
  measurable : ∀ {T : Set ℝ} {L b e : ℝ} {x : ℕ → ℝ} {j : ℕ},
    (T ∩ Icc 0 L).Finite → Route T 0 L x j →
    MeasurableSet {W | test T W b e x j}
  congr : ∀ {T : Set ℝ} {W : ℝ → ℝ} {b e : ℝ} {x y : ℕ → ℝ} {j : ℕ},
    (∀ i ≤ j, x i = y i) → (test T W b e x j ↔ test T W b e y j)
  unique : ∀ {T : Set ℝ} {L b e f : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ},
    Route T 0 L x j → test T W b e x j → test T W b f x j → e = f
  restrict : ∀ {S T : Set ℝ} {L b e c : ℝ} {W V : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ},
    T ⊆ S → (S ∩ Icc 0 L).Finite → Route T 0 L x j →
    (∀ z ∈ T ∩ Icc 0 L, V z = W z + c) → Route T 0 e y m →
    BestPath S (fee W id v) y m → test S W b e x j → test T V b e x j

/-- Any deterministic rule on the reference knot times is stable. -/
def RevealPlan.times (v : ℝ) (rule : ℝ → Finset ℝ → ℝ) : RevealPlan v where
  test := fun _ _ b e x j => tollEndpoint rule b x j = e
  measurable := fun _ _ => MeasurableSet.const _
  congr := by
    intro T W b e x y j he
    have h : (range (j+1)).image x = (range (j+1)).image y :=
      image_congr (fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi)))
    simp only [tollEndpoint,h]
  unique := fun _ he hf => he.symm.trans hf
  restrict := fun _ _ _ _ _ _ h => h

/-- All optimal exterior routes give the same answer, with at least one witness. -/
def RevealPlan.selected (rule : RevealPlan v) (T : Set ℝ) (L b e : ℝ)
    (W : ℝ → ℝ) : Prop :=
  (∃ x j, Route T 0 L x j ∧ BestPath T (fee W id 0) x j ∧ rule.test T W b e x j) ∧
  ¬ ∃ x j, Route T 0 L x j ∧ BestPath T (fee W id 0) x j ∧ ¬ rule.test T W b e x j

theorem RevealPlan.selected.eq {rule : RevealPlan v} {f : ℝ}
    (h : rule.selected T L b e W) (h' : rule.selected T L b f W) : e = f := by
  obtain ⟨x,j,hx,ox,he⟩ := h.1
  exact rule.unique hx he (by_contra fun hf => h'.2 ⟨x,j,hx,ox,hf⟩)

theorem RevealPlan.measurable_selected (rule : RevealPlan v)
    (ht : (T ∩ Icc 0 L).Finite) (b e : ℝ) :
    MeasurableSet {W | rule.selected T L b e W} := by
  have hm := measurableSet_optimal_route (W:=id) ht (fun a _ => measurable_pi_apply a)
  exact (hm (fun W x j => rule.test T W b e x j)
    (fun _ _ hx => rule.measurable ht hx)
    (fun _ _ _ _ _ h _ => (rule.congr h).mp)).inter
    (hm (fun W x j => ¬ rule.test T W b e x j)
      (fun _ _ hx => (rule.measurable ht hx).compl)
      (fun _ _ _ _ _ h _ => (rule.congr h).not.mp)).compl

end OracleCount.GridCone
