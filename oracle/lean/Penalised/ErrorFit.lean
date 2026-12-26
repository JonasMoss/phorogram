module
public import Penalised.ErrorSecant
public import Penalised.ErrorInf
public import Penalised.ErrorLoss
import Mathlib.Tactic

/-! Secants control all sufficiently accurate fits on a family of blocks.
The deficit is measured after multiplying by the physical minimum width. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n k J : ℕ} {x : Fin k → ℝ} {X : Fin n → ℝ} {f : ℝ → ℝ}
  {w c p r s d ε L : ℝ} {l : Fin k → List Bin}

def BlockNear (f : ℝ → ℝ) (X : Fin n → ℝ) (x : Fin k → ℝ) (w p : ℝ)
    (J : ℕ) (d : ℝ) (l : Fin k → List Bin) : Prop :=
  (∀ i, Tiles 0 J (l i)) ∧
  fittedSum f X x w p 0 l ≤ empiricalBlockSum f X x (f ∘ x) w p 0 J + d

theorem blockNear_exists (X : Fin n → ℝ) (p : ℝ)
    (hw : 0 < w) (hd : 0 < d) :
    ∃ l, BlockNear f X x w p J d l := by
  obtain ⟨l,ht,_⟩ := attained 0 0 0 J 0
  let T := {l // Tiles 0 J l}
  let _ : Nonempty T := ⟨⟨l,ht⟩⟩
  let e := d/w/((k:ℝ)+1)
  have he : 0 < e := by unfold e; positivity
  let u := fun i (t : T) => total (empiricalBlockCost f X (x i) w (f (x i)) p 0) t.val
  have h (i) : ∃ t : T, u i t < empiricalBlockValue f X (x i) w (f (x i)) p 0 J + e := by
    apply exists_lt_of_ciInf_lt
    exact lt_add_of_pos_right _ he
  choose t hcost using h
  refine ⟨fun i => (t i).val,fun i => (t i).property,?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hcost i).le
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hke : (k:ℝ)*e ≤ d/w := by
    have h1 : e*((k:ℝ)+1) = d/w := div_mul_cancel₀ _ (by positivity)
    linarith
  unfold fittedSum empiricalBlockSum
  refine (mul_le_mul_of_nonneg_left hsum hw.le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (by rw [mul_comm]; exact (le_div_iff₀ hw).mp hke)

theorem BlockNear.cost (hf : H1Density f) (hw : 0 < w)
    (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i+w*J ≤ 1)
    (h : BlockNear f X x w p J d l) (q : ℝ) :
    empiricalBlockSum f X x (f ∘ x) w p q J ≤
      empiricalBlockSum f X x (f ∘ x) w p 0 J + d + q*n*w*blockISE f X x w l := by
  refine le_trans (b := fittedSum f X x w p q l) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      empiricalBlockValue_le hf (hl i) hw (hr i) (h.1 i)) hw.le
  rw [fittedSum_tilt]
  exact add_le_add h.2 le_rfl

theorem BlockNear.sandwich (hf : H1Density f) (hw : 0 < w)
    (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i+w*J ≤ 1)
    (h : BlockNear f X x w p J d l) (hc : 0<c) (hpos : 0<r) (hneg : s<0)
    (hd₁ : d ≤ ε/2*(r*c)) (hd₂ : d ≤ ε/2*(-s*c))
    (h₁ : |empiricalSecant f x w c p r J X - L| ≤ ε/2)
    (h₂ : |empiricalSecant f x w c p s J X - L| ≤ ε/2) :
    |n*w*blockISE f X x w l / c - L| ≤ ε := by
  have hp : L - ε/2 ≤ empiricalSecant f x w c p r J X := by linarith [(abs_le.mp h₁).1]
  have hn : empiricalSecant f x w c p s J X ≤ L + ε/2 := by linarith [(abs_le.mp h₂).2]
  unfold empiricalSecant at hp hn
  dsimp only at hp hn
  have h1 := (le_div_iff₀ (mul_pos hpos hc)).mp hp
  have h2 := (div_le_iff_of_neg (mul_neg_of_neg_of_pos hneg hc)).mp hn
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hc]
    apply le_of_mul_le_mul_left _ hpos
    linarith only [h1,hd₁,h.cost hf hw hl hr r]
  · rw [sub_le_iff_le_add,div_le_iff₀ hc]
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hneg)
    linarith only [h2,hd₂,h.cost hf hw hl hr s]

end OracleCount.Penalised.Local
