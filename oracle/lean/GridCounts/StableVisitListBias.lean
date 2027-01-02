module
public import GridCounts.StableVisitMenu
public import GridCounts.StableVisitSkeletonWindow
import Mathlib.Tactic

/-! # The price of choosing both anchor paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Pay for the two short lists and any additional finite labels. The
exterior times are common to every label. The events can depend on
all sampled coordinates, including those whose heights are exchanged.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


abbrev VisitChoice (k j m : ℕ) (α : Type*) :=
  (Fin j → Fin k) × (Fin m → Fin k) × α

variable {ι α : Type*} [Fintype ι] [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}

theorem visit_list_transfer {z : ℝ} (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (U : VisitChoice k j m α → ι → Set (Fin k))
    (hS : ∀ a, (T a).sites ⊆ S)
    {E : VisitChoice k j m α → Set (Fin k → ℝ)} (hu : 0 < u)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a,
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (h : ∀ a, let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
      μ.real (E a) ≤ exp z * μ.real
        (⋃ f : ι → Bool, ((T a).restrict (visitMask (U a) f)).swap D '' E a)) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ a, E a) ≤ (Fintype.card α:ℝ) * exp (z + 2*ε*t) := by
  intro μ
  let L := fun v => (visitAnchorList u t (ε/21) S j v) ×ˢ
    ((visitAnchorList u t (ε/21) S m v) ×ˢ (univ : Finset α))
  have hl (a) (v w : Fin k → ℝ) (he : ∀ i ∉ (T a).sites, visitHeights v i = visitHeights w i) :
      L v = L w := by
    have he' (i) (hi : i ∉ S) := he i (fun hx => hi (hS a hx))
    unfold L
    rw [visitAnchorList_fixed hu he',visitAnchorList_fixed hu he']
  let M := exp (ε*t)*(exp (ε*t)*(Fintype.card α:ℝ))
  have hm' (a) (v) (hv : v ∈ E a) : a ∈ L v ∧ ((L v).card:ℝ) ≤ M := by
    obtain ⟨ha,hb,hx,hy⟩ := hm a v hv
    refine ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_univ _⟩⟩,?_⟩
    unfold L M
    rw [card_product,card_product,card_univ,Nat.cast_mul,Nat.cast_mul]
    gcongr
  have hh := visit_menu_bound (μ:=μ) (D:=D) T U L hl (exp_pos z).le hE hm' h
  refine hh.trans ?_
  refine (mul_le_of_le_one_right (by unfold M; positivity) measureReal_le_one).trans_eq ?_
  rw [exp_add,show 2*ε*t = ε*t+ε*t by ring,exp_add]
  unfold M
  ring

theorem visit_list_bias (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (U : VisitChoice k j m α → ι → Set (Fin k))
    (hS : ∀ a, (T a).sites ⊆ S) (hd : ∀ a, Pairwise (fun l r => Disjoint (U a l) (U a r)))
    (g : VisitChoice k j m α → ι → (Fin k → ℝ) → (Fin k → Option ℝ) → ℝ)
    {E : VisitChoice k j m α → Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a,
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (h : ∀ a, ∀ v ∈ E a, (T a).fits u D K J H κ v)
    (hp : ∀ a, ∀ v ∈ E a, ∀ l, 0 < (T a).scoreGap D (U a l) (g a l) v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ a, E a) ≤ (Fintype.card α:ℝ) *
      exp (4*J*κ*(H+κ) + 2*ε*t - (Fintype.card ι:ℝ)*log 2) := by
  intro μ
  let z := 4*J*κ*(H+κ) - (Fintype.card ι:ℝ)*log 2
  rw [show 4*J*κ*(H+κ) + 2*ε*t - (Fintype.card ι:ℝ)*log 2 = z + 2*ε*t by unfold z; ring]
  refine visit_list_transfer (D:=D) S T U hS hu hE hm ?_
  intro a
  dsimp only [z]
  rw [exp_sub,Real.exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2),
    div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact visit_exchange_bias (T a) (hd a) (g a) hu hκ hH (hE a) (h a) (hp a)

end OracleCount.GridCone
