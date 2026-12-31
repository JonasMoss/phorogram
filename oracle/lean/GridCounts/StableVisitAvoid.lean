module
public import GridCounts.StableVisitChordOrder
import Mathlib.Tactic

/-! # Avoiding one site at a fixed signed price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Restrict the minimum to routes missing the site. We test the
cost gap against the price-specific minimum on the whole window.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r z v γ c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {j m : ℕ}

/-- An avoiding route is within γ of the minimum at fee v. -/
def visitAvoid (S : Set ℝ) (l r z v γ : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ y m, Route S l r y m ∧ ¬ UsesSite y m z ∧
    pathCost (fee W id v) y 0 m ≤ sInf (routeCosts S l r (fun _ _ => True) (fee W id v)) + γ

theorem visitAvoid.iff_costs (hs : (S ∩ Icc l r).Finite) :
    visitAvoid S l r z v γ W ↔
      ∃ y m, Route S l r y m ∧ ¬ UsesSite y m z ∧ ∀ ⦃x j⦄, Route S l r x j →
        pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) x 0 j + γ := by
  constructor
  · rintro ⟨y,m,hy,hn,he⟩
    refine ⟨y,m,hy,hn,?_⟩
    intro x j hx
    exact he.trans (add_le_add_left ((hx.minimum (P:=fun _ _ => True) trivial hs _).2
      (mem_routeCosts.mpr ⟨x,j,hx,trivial,rfl⟩)) _)
  rintro ⟨y,m,hy,hn,he⟩
  obtain ⟨x,j,hx,_,hc⟩ := mem_routeCosts.mp
    (hy.minimum (P:=fun _ _ => True) trivial hs (fee W id v)).1
  exact ⟨y,m,hy,hn,(he hx).trans_eq (congrArg (fun w => w+γ) hc)⟩

theorem visitAvoid.congr (hs : (S ∩ Icc l r).Finite)
    (he : ∀ a ∈ S ∩ Icc l r, V a = W a + c) :
    visitAvoid S l r z v γ W ↔ visitAvoid S l r z v γ V := by
  have hf (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      fee V id v a b = fee W id v a b := by
    simp only [fee,energy,he _ ha,he _ hb,add_sub_add_right_eq_sub]
  rw [iff_costs hs,iff_costs hs]
  constructor <;> rintro ⟨y,m,hy,hn,he⟩ <;> refine ⟨y,m,hy,hn,?_⟩ <;> intro x j hx
  · rw [hy.cost_eq hf,hx.cost_eq hf]
    exact he hx
  rw [← hy.cost_eq hf,← hx.cost_eq hf]
  exact he hx

theorem visitAvoid.used (hs : (S ∩ Icc l r).Finite)
    (h : ¬ visitAvoid S l r z v γ W) (hg : 0 ≤ γ)
    (hx : Route S l r x j) (ox : BestPath S (fee W id v) x j) : UsesSite x j z := by
  by_contra hn
  refine h ((iff_costs hs).mpr ⟨x,j,hx,hn,?_⟩)
  intro y m hy
  exact (ox.best _ _ (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm)
    hy.mem hy.inc).trans (le_add_of_nonneg_right hg)

theorem measurableSet_visitAvoid {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ}
    (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => Y ω a)) (z v γ : ℝ) :
    MeasurableSet {ω | visitAvoid S l r z v γ (Y ω)} := by
  let P (x : ℕ → ℝ) (j : ℕ) := ¬ UsesSite x j z
  let F (ω) := fee (Y ω) id v
  let M (ω) := sInf (routeCosts S l r (fun _ _ => True) (F ω))
  have hf (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      Measurable (fun ω => F ω a b) := by
    have := hw a ha
    have := hw b hb
    unfold F fee energy
    fun_prop
  have he (ω : Ω) : visitAvoid S l r z v γ (Y ω) ↔
      (∃ x j, Route S l r x j ∧ P x j) ∧ sInf (routeCosts S l r P (F ω)) ≤ M ω + γ := by
    constructor
    · rintro ⟨x,j,hx,hp,hc⟩
      exact ⟨⟨x,j,hx,hp⟩,((hx.minimum hp hs (F ω)).2
        (mem_routeCosts.mpr ⟨x,j,hx,hp,rfl⟩)).trans hc⟩
    rintro ⟨⟨x,j,hx,hp⟩,hc⟩
    obtain ⟨y,m,hy,hq,eq⟩ := mem_routeCosts.mp (hx.minimum hp hs (F ω)).1
    exact ⟨y,m,hy,hq,eq.trans_le hc⟩
  simp_rw [he]
  exact (MeasurableSet.const _).inter (measurableSet_le (measurable_routeMinimum hs hf P)
    ((measurable_routeMinimum hs hf _).add_const γ))

end OracleCount.GridCone
