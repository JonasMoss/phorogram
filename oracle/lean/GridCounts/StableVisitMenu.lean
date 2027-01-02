module
public import GridCounts.StableVisitBias
public import GridCounts.StableVisitMenuBound
import Mathlib.Tactic

/-! # Choosing the strip comparison from an exterior list

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The paths may select a different member of the list on each sample.
All comparisons leave the data used to form the list unchanged. Only
the length of that list at the source is charged.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} {D u K J H κ M : ℝ}

theorem visit_exchange_menu (T : α → VisitScheme k) (U : α → ι → Set (Fin k))
    (hd : ∀ a, Pairwise (fun l r => Disjoint (U a l) (U a r)))
    (g : α → ι → (Fin k → ℝ) → (Fin k → Option ℝ) → ℝ)
    (L : (Fin k → ℝ) → Finset α)
    (hL : ∀ a v w, (∀ i ∉ (T a).sites, visitHeights v i = visitHeights w i) → L v = L w)
    {E : α → Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a, a ∈ L v ∧ ((L v).card:ℝ) ≤ M)
    (h : ∀ a, ∀ v ∈ E a, (T a).fits u D K J H κ v)
    (hp : ∀ a, ∀ v ∈ E a, ∀ l, 0 < (T a).scoreGap D (U a l) (g a l) v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    let F := fun a => ⋃ f : ι → Bool, ((T a).restrict (visitMask (U a) f)).swap D '' E a
    2^(Fintype.card ι)*μ.real (⋃ a, E a) ≤ exp (4*J*κ*(H+κ)) * M * μ.real (⋃ a, F a) := by
  intro μ F
  let N := (2:ℝ)^Fintype.card ι
  have hN : 0 < N := by unfold N; positivity
  let A := exp (4*J*κ*(H+κ))
  have hA := div_pos (show 0 < A from Real.exp_pos _) hN
  have he (a) : μ.real (E a) ≤ (A/N)*μ.real (F a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hN]
    exact visit_exchange_bias (T a) (hd a) (g a) hu hκ hH (hE a) (h a) (hp a)
  have hh : μ.real (⋃ a, E a) ≤ (A/N)*M*μ.real (⋃ a, F a) :=
    visit_menu_bound T U L hL hA.le hE hm he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' hN] at hh
  exact hh

end OracleCount.GridCone
