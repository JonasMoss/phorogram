module
public import GridCounts.StableVisitExteriorCodes
public import GridCounts.StableVisitExteriorRare
import Mathlib.Tactic

/-! # The rival chord translated into the opposite strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The paired lists predict the translation at each lattice site.
Both guard lists must avoid all open bins tested together.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u t A B K D M ε ρ : ℝ} {k l r j n : ℕ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {P : Finset ℕ} {a : VisitFlag k l r} {T : Set ℝ}


/-- The translation from the right record to the left at a tested site. -/
def VisitLayout.displacement (L : VisitLayout k) (u : ℝ) (W : ℝ → ℝ) (z : ℝ) :=
  let i := visitBlock L.b L.N L.r z
  if i ∈ L.blocks then
    splitChord W z (visitTime u (L.a i)) (visitTime u (L.c i)) -
    splitChord W z (visitTime u (L.d i)) (visitTime u (L.e i))
  else 0

theorem VisitLayout.displacement_site {L : VisitLayout k} {m : Fin k}
    (h : m ∈ L.sites u) (p : Path × Path) :
    L.displacement u (visitOrigin p) (visitTime u m) =
      (L.scheme u).left (visitHeights (lineSteps k 0 u p)) m -
        (L.scheme u).right (visitHeights (lineSteps k 0 u p)) m := by
  have hi : visitBlock L.b L.N L.r (visitTime u m) ∈ L.blocks := h.1
  simp only [displacement,hi,ite_true,scheme,center,h,visitAnchorChord,visitHeights_steps]
  rfl

theorem VisitLayout.displacement_congr {L : VisitLayout k} (h : Set.EqOn W V T)
    (hg : ∀ m ∈ L.guard, visitTime u m ∈ T) :
    L.displacement u W = L.displacement u V := by
  funext z
  unfold displacement
  dsimp only
  split
  · rename_i hi
    obtain ⟨ha,hc,hd,he⟩ := L.anchors _ hi
    unfold splitChord
    rw [h (hg _ ha),h (hg _ hc),h (hg _ hd),h (hg _ he)]
  rfl

variable [NeZero k]

def visitOpposite (u D : ℝ) (x : ℕ → ℝ) (a : VisitFlag k l r)
    (i : ℕ) (W : ℝ → ℝ) (z : ℝ) :=
  splitChord W z (x (i+1)) (x (i+2)) + (visitFlagLayout u D a).displacement u W z

def visitExteriorEligible (t u K M : ℝ) (T : Set ℝ) (a : VisitFlag k l r) : Set (ℝ → ℝ) :=
  {W | (∀ m ∈ visitGuard u a, visitTime u m ∈ T) ∧
    a ∈ visitExteriorFlags t u K k l r T W ∧
    ((visitExteriorFlags t u K k l r T W).card:ℝ) ≤ M}

theorem visit_opposite_menu (t u K D : ℝ) (hM : 0 ≤ M) (hx : StrictMonoOn x (Set.Iic j))
    (hx₀ : x 0 = 0) (hp : P ⊆ range (j-1)) (l r : ℕ) :
    VisitExteriorMenu x P M
      (visitExteriorEligible (k:=k) (l:=l) (r:=r) t u K M (visitExteriorDomain x P))
      (visitOpposite u D x) := by
  let T := visitExteriorDomain x P
  constructor
  · intro a
    exact (MeasurableSet.const _).inter
      ((measurableSet_visitExteriorFlags _ _ _ _ _ _ _ _).inter
        (measurableSet_visitExteriorFlags_card _ _ _ _ _ _ _ _))
  · rintro a W V h ⟨hg,he⟩
    exact ⟨hg,by rwa [← visitExteriorFlags_congr h]⟩
  · intro W
    by_cases h : ((visitExteriorFlags t u K k l r T W).card:ℝ) ≤ M
    · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
      exact fun a ha => (mem_filter.mp ha).2.2.1
    rw [show (univ.filter fun a : VisitFlag k l r => W ∈ visitExteriorEligible t u K M T a) =
      ∅ by exact eq_empty_iff_forall_notMem.mpr (fun a ha => h (mem_filter.mp ha).2.2.2)]
    simpa using hM
  · intro a i _
    refine Measurable.of_eval fun z => ?_
    unfold visitOpposite VisitLayout.displacement splitChord
    dsimp only
    split <;> fun_prop
  · rintro a W V h ⟨hg,_⟩ i hi
    have hguard : (visitFlagLayout u D a).guard = visitGuard u a := by
      unfold visitFlagLayout
      split <;> rfl
    have h' := VisitLayout.displacement_congr (L:=visitFlagLayout u D a) h
      (u:=u) (by rwa [hguard])
    have hi' := mem_range.mp (hp hi)
    funext z
    unfold visitOpposite splitChord
    rw [h',h (visitExteriorDomain.knot hx hx₀ hp (l:=i+1) (by omega)),
      h (visitExteriorDomain.knot hx hx₀ hp (l:=i+2) (by omega))]

end OracleCount.GridCone
