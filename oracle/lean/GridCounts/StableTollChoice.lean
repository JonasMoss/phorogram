module
public import GridCounts.StableTollSuccessor
public import GridCounts.StableBlockMeas
import Mathlib.Tactic

/-! # Reading a prefix endpoint from the optimal suffix

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Changing the height at z leaves the suffix starting with its next
knot unchanged. Arbitrary rules on that suffix are allowed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

/-- Only the tested site and later knot times enter this rule. -/
def tollEndpoint (rule : ℝ → Finset ℝ → ℝ) (z : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  rule z ((range (j+1)).image x)

def tollTailChoice (S : Set ℝ) (e r z b : ℝ) (rule : ℝ → Finset ℝ → ℝ) (W : ℝ → ℝ) : Prop :=
  (∃ x j, turnNear S e r 0 W x j ∧ tollEndpoint rule z x j = b) ∧
    ¬ ∃ x j, turnNear S e r 0 W x j ∧ tollEndpoint rule z x j ≠ b

variable {rule : ℝ → Finset ℝ → ℝ}

theorem tollTailChoice.congr (hv : ∀ a ∈ S ∩ Icc e r, V a = W a + c) :
    tollTailChoice S e r z b rule W ↔ tollTailChoice S e r z b rule V := by
  have hh (x j) : turnNear S e r 0 W x j ↔ turnNear S e r 0 V x j :=
    ⟨turnNear_shift hv,turnNear_shift (c:=-c) (fun a ha => by rw [hv a ha]; ring)⟩
  simp only [tollTailChoice,hh]

theorem tollTailChoice.eq (h : tollTailChoice S e r z a rule W)
    (h' : tollTailChoice S e r z b rule W) : a = b := by
  obtain ⟨x,j,hx,rfl⟩ := h.1
  exact by_contra fun hn => h'.2 ⟨x,j,hx,hn⟩

theorem measurableSet_tollTailChoice {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ}
    (hs : (S ∩ Icc e r).Finite)
    (hw : ∀ a ∈ S ∩ Icc e r, Measurable (fun ω => Y ω a)) (z b : ℝ) (rule : ℝ → Finset ℝ → ℝ) :
    MeasurableSet {ω | tollTailChoice S e r z b rule (Y ω)} :=
  (measurableSet_near_pred hs hw (fun x j => tollEndpoint rule z x j = b) 0).inter
    (measurableSet_near_pred hs hw (fun x j => tollEndpoint rule z x j ≠ b) 0).compl

theorem Route.toll_tail_choice (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hf : uniqueFirst S (fee W id 0))
    (hi : i ≤ j) (z : ℝ) (rule : ℝ → Finset ℝ → ℝ) :
    tollTailChoice S (x i) r z (rule z ((Finset.Icc i j).image x)) rule W := by
  let y := fun n => x (i+n)
  have oy : BestPath S (fee W id 0) y (j-i) := ox.restrict hi le_rfl
  have hy : Route S (x i) r y (j-i) := oy.route rfl (by unfold y; rw [Nat.add_sub_of_le hi,hx.right])
  have hs' := hs.subset (Set.inter_subset_inter_right S
    (Set.Icc_subset_Icc (hx.site hi).2.1 (le_refl r)))
  have he : (range (j-i+1)).image y = (Finset.Icc i j).image x := by
    ext t
    simp only [mem_image,mem_range,mem_Icc,y]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨i+a,by omega,rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨a-i,by omega,by rw [Nat.add_sub_of_le ha.1]⟩
  refine ⟨⟨y,j-i,hy.turnNear_of_best hs' oy le_rfl,congrArg (rule z) he⟩,?_⟩
  rintro ⟨w,m,hw,hn⟩
  obtain ⟨hm,heq⟩ := hf.route_eq hw.1 hy (hw.toll_best hs') oy
  subst m
  apply hn
  unfold tollEndpoint
  rw [← he]
  exact congrArg (rule z) (image_congr (fun n hn => heq n (Nat.le_of_lt_succ (mem_range.mp hn))))

end OracleCount.GridCone
