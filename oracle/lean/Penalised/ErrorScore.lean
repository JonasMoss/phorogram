module
public import Penalised.ErrorLimit
import Mathlib.Tactic

/-! The untilted block fit can be specified by a data-only score, with
the same total-score convention as lsScore. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n k J : ℕ} {x : Fin k → ℝ} {X : Fin n → ℝ} {f : ℝ → ℝ}
  {w p d : ℝ} {l : Fin k → List Bin}

def cellScore (X : Fin n → ℝ) (s w p : ℝ) (e : Bin) :=
  let a := s+w*e.1
  let b := s+w*e.2
  let g := sampleHeight X a b
  n*(b-a)*g^2 - p*g*(1-sampleMass X a b)

def blockScore (X : Fin n → ℝ) (x : Fin k → ℝ) (w p : ℝ) (l : Fin k → List Bin) :=
  ∑ i, total (cellScore X (x i) w p) (l i)

def BlockMax (X : Fin n → ℝ) (x : Fin k → ℝ) (w p : ℝ) (J : ℕ) (d : ℝ)
    (l : Fin k → List Bin) : Prop :=
  (∀ i, Tiles 0 J (l i)) ∧ ∀ m : Fin k → List Bin, (∀ i, Tiles 0 J (m i)) →
    blockScore X x w p m ≤ blockScore X x w p l + d

theorem Tiles.score_identity {a b : ℝ} {t : List Bin} (ht : Tiles a b t)
    (f : ℝ → ℝ) (X : Fin n → ℝ) (s F p : ℝ) (hw : 0<w) :
    total (empiricalBlockCost f X s w F p 0) t + total (cellScore X s w p) t =
      n*(2*F*sampleMass X (s+w*a) (s+w*b) - w*(b-a)*F^2) := by
  induction ht with
  | nil => simp [total,sampleMass_eq X le_rfl]
  | @cons a u b t hau h ih =>
    have hl : s+w*a < s+w*u := by
      have : a<u := by linarith
      gcongr
    have hr : s+w*u ≤ s+w*b := by have := h.ordered; gcongr
    rw [← sampleMass_split X hl.le hr,← height_mass X hl]
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    simp only [empiricalBlockCost,cellScore]
    linear_combination ih

theorem fittedSum_diff (f : ℝ → ℝ) (X : Fin n → ℝ) (p : ℝ) (hw : 0<w)
    {m : Fin k → List Bin} (hl : ∀ i, Tiles 0 J (l i)) (hm : ∀ i, Tiles 0 J (m i)) :
    fittedSum f X x w p 0 l - fittedSum f X x w p 0 m =
      w*(blockScore X x w p m - blockScore X x w p l) := by
  unfold fittedSum blockScore
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  linarith only [(hl i).score_identity f X (x i) (f (x i)) p hw,
    (hm i).score_identity f X (x i) (f (x i)) p hw]

theorem blockMax_iff (hf : H1Density f) (hw : 0<w) (hl : ∀ i, 0 ≤ x i)
    (hr : ∀ i, x i+w*J ≤ 1) :
    BlockMax X x w p J d l ↔ BlockNear f X x w p J (w*d) l := by
  constructor
  · intro h
    refine ⟨h.1,le_of_forall_pos_le_add fun ε he => ?_⟩
    obtain ⟨m,hm⟩ := blockNear_exists (f := f) (x := x) (J := J) X p hw he
    linarith only [hm.2, fittedSum_diff (x := x) f X p hw h.1 hm.1,
      mul_le_mul_of_nonneg_left (h.2 m hm.1) hw.le]
  · intro h
    refine ⟨h.1,fun m hm => ?_⟩
    have hle : empiricalBlockSum f X x (f ∘ x) w p 0 J ≤ fittedSum f X x w p 0 m :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        empiricalBlockValue_le hf (hl i) hw (hr i) (hm i)) hw.le
    apply le_of_mul_le_mul_left _ hw
    linarith only [hle,h.2,fittedSum_diff (x := x) f X p hw h.1 hm]

end OracleCount.Penalised.Local
