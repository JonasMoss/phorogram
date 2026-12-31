module
public import GridCounts.StableVisitSourceExists
public import GridCounts.StableVisitLengthUnion
public import GridCounts.StableVisitFlexibleLaw
import Mathlib.Tactic

/-! # Partners for every accepted pair of short traces

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the partner theorem at each pair of lengths, then take one
exceptional set for all lengths. Mark sets cost no further union bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r j m P i : ℕ} {u D K L : ℝ} {x y : ℕ → ℝ} {I : Finset ℕ}
    {f : Fin l → Fin k} {g : Fin r → Fin k}
variable {J H κ n e v T β : ℝ} {p : Path × Path} {a : VisitFlag k l r}
variable {t d ρ C σ N B c : ℝ} {U : Finset (Fin k)}

/-- In one of the two pairings, the signed difference survives every
refinement and trimming allowed by the component comparison. -/
def visitCompared (k : ℕ) [NeZero k] (u D K J H κ v T M b σ B β : ℝ)
    (p w : Path × Path) : Prop :=
  ∃ (l r : ℕ) (a : VisitFlag k l r) (U V : Finset (Fin k)),
    let A := visitFlagLayout u D a
    let z := lineSteps k 0 u p
    let z' := lineSteps k 0 u w
    (A.blocks.card:ℝ) ≤ b ∧ (U.card:ℝ) ≤ M ∧ (V.card:ℝ) ≤ M ∧
    (A.scheme u).fits u D K J H κ z ∧ (A.scheme u).fits u D K J H κ z' ∧
    (A.scheme u).partners D b z z' U V ∧
    ∃ (X : VisitWitness (A.scheme u) (A.group u) u D D K v T z U)
      (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T z' V),
      X.completeAt (linePrice u β) ∧ Y.completeAt (linePrice u β) ∧
      B ≤ σ*(X.left.total-X.right.total) ∧ B ≤ σ*(Y.left.total-Y.right.total) ∧
      (X.largeRemainder Y b σ (B-(T+b)) ∨ Y.largeRemainder X b σ (B-(T+b)))

theorem visitCertified.compare [NeZero k] {b : ℝ} {V : Finset (Fin k)} {w : Path × Path}
    (hx : visitCertified u t D K J H κ v T ρ C σ B β a p U)
    (hy : visitCertified u t D K J H κ v T ρ C σ B β a w V)
    (hp : ((visitFlagLayout u D a).scheme u).partners D b
      (lineSteps k 0 u p) (lineSteps k 0 u w) U V)
    (hK : 0 ≤ K) (hσ : |σ| ≤ 1) (hl : (l:ℝ) ≤ b) :
    visitCompared k u D K J H κ v T (C*t) b σ B β p w := by
  obtain ⟨hu,_,hf,X,hx',hx⟩ := hx
  obtain ⟨hv,_,hg,Y,hy',hy⟩ := hy
  have hn : (visitFlagLayout u D a).blocks.card ≤ l := by
    unfold visitFlagLayout
    split
    · change (visitFlagSet u D a).card ≤ l
      exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin l))
    exact Nat.zero_le _
  exact ⟨l,r,a,U,V,(Nat.cast_le.mpr hn).trans hl,hu,hv,hf,hg,hp,X,Y,hx',hy',hx,hy,
    X.component_direction Y hp hf hg hK hσ hx hy⟩

theorem stable_visit_compared {c C q : ℝ} (hc : 0 < c) (hC : 0 < C) (hq : 0 < q) :
    ∃ ρ > (0:ℝ), ∃ d > (0:ℝ), ∀ d' > (0:ℝ), d' ≤ d → ∀ᶠ u in 𝓝[>] (0:ℝ),
    let t := (1/u)^((1:ℝ)/5)
    ∀ {k : ℕ} [NeZero k] {D K J H κ v T σ B β : ℝ}
      (A : ∀ l r, VisitFlag k l r → (Path × Path) → Finset (Fin k) → Prop)
      (_ : 0 < κ) (_ : 0 < H) (_ : 0 ≤ K) (_ : |σ| ≤ 1)
      (_ : 4*J*κ*(H+κ) ≤ ρ*t)
      (_ : ∀ l r a U, MeasurableSet {p | A l r a p U})
      (_ : ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → (l:ℝ) ≤ d'*t → (r:ℝ) ≤ d'*t →
        ∀ a p U, A l r a p U → visitCertified u t D K J H κ v T ρ C σ B β a p U),
    ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
      ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → (l:ℝ) ≤ d'*t → (r:ℝ) ≤ d'*t →
        ∀ a U, A l r a p U → ∃ w V, A l r a w V ∧
          visitCompared k u D K J H κ v T (C*t) (c*t) σ B β p w := by
  obtain ⟨ρ,hρ,δ,hδ,h⟩ := stable_visit_flexible_law hc hC
  obtain ⟨d,hd,hb⟩ := visit_flag_budget hρ hδ
  refine ⟨ρ,hρ,min d c,lt_min hd hc,?_⟩
  intro d' hd' hle
  filter_upwards [stable_visit_length_union hρ hd' hq,self_mem_nhdsWithin] with
    u hl hu t k hk D K J H κ v T σ B β A hκ hH hK hσ hf hm hs
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  refine hl (fun l r p => ∀ a U, A l r a p U → ∃ w V, A l r a w V ∧
    visitCompared k u D K J H κ v T (C*t) (c*t) σ B β p w) ?_
  intro l r hl hr hl' hr'
  have he := mul_le_mul_of_nonneg_right (le_min_iff.mp hle).1 ht.le
  obtain ⟨h₁,h₂⟩ := hb ht (hl'.trans he) (hr'.trans he)
  have ha := hs l r hl hr hl' hr'
  obtain ⟨E,_,hE,hp⟩ := h (K:=K) (D:=D) (fun a => (visitFlagLayout u D a).scheme u)
    (A:=A l r) hu hκ hH ht h₁ le_rfl h₂ hf (hm l r)
    (fun a w U hh => (ha a w U hh).1)
    (fun a w U hh => ⟨visit_flag_protected u D a,(ha a w U hh).2.1⟩)
    (fun a w U hh => (ha a w U hh).2.2.1)
  refine ⟨E,hE,?_⟩
  intro p hn a U hU
  obtain ⟨w,V,hw,hv⟩ := hp p hn a U hU
  exact ⟨w,V,hw,(ha a p U hU).compare (ha a w V hw) hv hK hσ
    (hl'.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hle).2 ht.le))⟩

end OracleCount.GridCone
