module
public import GridCounts.StablePinNext
public import GridCounts.StablePinSplit
import Mathlib.Tactic

/-! # Exact decomposition of the cost of the endpoint constraints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Insert the prescribed sites in decreasing order. At each step
the constrained minimum splits into the preceding minimum on the
shorter interval plus an unrestricted suffix. All terms in the
resulting sum use only unrestricted segment minima.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r : ℝ} {A : Finset ℝ}

theorem viaSites_min (hl : l ∈ S) (hr : r ∈ S) (hlr : l ≤ r)
    (hs : (S ∩ Icc l r).Finite) (ha : ∀ z ∈ A, z ∈ S ∩ Icc l r) (F : ℝ → ℝ → ℝ) :
    IsLeast (routeCosts S l r (viaSites A) F)
      (segmentValue S l r F + ∑ a ∈ A, pinToll S l a (pinNext A r a) F) := by
  induction A using Finset.induction_on_max generalizing r with
  | empty =>
    have he : viaSites ∅ = fun _ _ => True := by funext x j; simp [viaSites]
    rw [he,sum_empty,add_zero]
    exact segment_min hs hl hr hlr F
  | insert b A hb ih =>
    have hnb : b ∉ A := fun h => (hb b h).false
    obtain ⟨hbs,hbl,hbr⟩ := ha b (mem_insert_self _ _)
    have h₁ : S ∩ Icc l b ⊆ S ∩ Icc l r :=
      Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl hbr)
    have h₂ : S ∩ Icc b r ⊆ S ∩ Icc l r :=
      Set.inter_subset_inter_right _ (Set.Icc_subset_Icc hbl le_rfl)
    have hleft := ih hbs hbl (hs.subset h₁) (fun z hz =>
      ⟨(ha z (mem_insert_of_mem hz)).1,(ha z (mem_insert_of_mem hz)).2.1,(hb z hz).le⟩)
    have hright := segment_min (hs.subset h₂) hbs hr hbr F
    have he : (∑ a ∈ A, pinToll S l a (pinNext (insert b A) r a) F) =
        ∑ a ∈ A, pinToll S l a (pinNext A b a) F := by
      exact sum_congr rfl fun a h => by rw [pinNext_insert hb hbr h]
    rw [sum_insert hnb,he,pinNext_last hb]
    have hadd (z : ℝ) : segmentValue S l r F + (pinToll S l b r F + z) =
        (segmentValue S l b F + z) + segmentValue S b r F := by unfold pinToll; ring
    rw [hadd]
    constructor
    · obtain ⟨x,j,hx,hpx,ex⟩ := mem_routeCosts.mp hleft.1
      obtain ⟨y,k,hy,_,ey⟩ := mem_routeCosts.mp hright.1
      rw [← ex,← ey]
      exact hx.join_pins hy hpx F
    · intro v hv
      obtain ⟨z,k,hz,hpz,rfl⟩ := mem_routeCosts.mp hv
      obtain ⟨a,ha,b,hb,he⟩ := hz.split_pins hb hpz F
      exact (add_le_add (hleft.2 ha) (hright.2 hb)).trans_eq he.symm

variable {x : ℕ → ℝ} {j : ℕ}

theorem Route.pin_value_sum (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) :
    let A := widePins D x j
    let F := fee W id v
    pinValue S l r W D x j v =
      segmentValue S l r F + ∑ a ∈ A, pinToll S l a (pinNext A r a) F := by
  have hm := hx.pin_min hs W D v
  have he : pinsWide D x j = viaSites (widePins D x j) := by
    funext y m
    exact propext pinsWide_iff
  rw [he] at hm
  have hl : l ∈ S := hx.left ▸ hx.mem _ (Nat.zero_le _)
  have hr : r ∈ S := hx.right ▸ hx.mem _ le_rfl
  have hlr : l ≤ r := (hx.site le_rfl).2.1.trans_eq hx.right
  exact hm.unique (viaSites_min hl hr hlr hs (hx.pin_sites D) _)

def pinCharge (S : Set ℝ) (l a b : ℝ) (W : ℝ → ℝ) (v : ℝ) :=
  pinToll S l a b (fee W id (-v)) + pinToll S l a b (fee W id v)

theorem Route.pin_cost_sum (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) :
    let A := widePins D x j
    pinCost S l r W D x j v = ∑ a ∈ A, pinCharge S l a (pinNext A r a) W v := by
  intro A
  unfold pinCost pinCharge A
  rw [sum_add_distrib,hx.pin_value_sum hs W D (-v),hx.pin_value_sum hs W D v]
  ring

end OracleCount.GridCone
