module
public import GridCounts.StableVisitExtraCertified
public import GridCounts.StableVisitCompared
public import GridCounts.StableVisitExtraTransfer
import Mathlib.Tactic

/-! # One partial exchange carrying the extra marks on both samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Bound the list exponent and the relative lengths by one so the
contact cap can precede both. Both witnesses retain their extra marks.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r j m P i n₀ : ℕ} {u D K L : ℝ} {x y : ℕ → ℝ}
    {J H κ n e v T β : ℝ} {p : Path × Path} {a : VisitFlag k l r}
    {t d ρ C σ N B c K₀ ε s b τ : ℝ} {U V : Finset (Fin k)}

def visitExtraCompared (k : ℕ) [NeZero k] (hu : 0 < u) (D K J H κ v T M b σ B β s b₀ τ : ℝ)
    (n₀ : ℕ)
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
      X.extra hu a s b₀ τ n₀ ∧ Y.extra hu a s b₀ τ n₀ ∧
      (X.largeRemainder Y b σ (B-(T+b)) ∨ Y.largeRemainder X b σ (B-(T+b)))

theorem visitExtraCertified.compare [NeZero k] {hu : 0 < u} {b b₀ : ℝ} {V : Finset (Fin k)} {w : Path × Path}
    (hx : visitExtraCertified hu t D K J H κ v T ρ C σ B β s b₀ τ n₀ a p U)
    (hy : visitExtraCertified hu t D K J H κ v T ρ C σ B β s b₀ τ n₀ a w V)
    (hp : ((visitFlagLayout u D a).scheme u).partners D b
      (lineSteps k 0 u p) (lineSteps k 0 u w) U V)
    (hK : 0 ≤ K) (hσ : |σ| ≤ 1) (hl : (l:ℝ) ≤ b) :
    visitExtraCompared k hu D K J H κ v T (C*t) b σ B β s b₀ τ n₀ p w := by
  obtain ⟨hu,_,hf,X,hx',hx,hex⟩ := hx
  obtain ⟨hv,_,hg,Y,hy',hy,hey⟩ := hy
  have hn : (visitFlagLayout u D a).blocks.card ≤ l := by
    unfold visitFlagLayout
    split
    · change (visitFlagSet u D a).card ≤ l
      exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin l))
    exact Nat.zero_le _
  exact ⟨l,r,a,U,V,(Nat.cast_le.mpr hn).trans hl,hu,hv,hf,hg,hp,X,Y,hx',hy',hx,hy,hex,hey,
    X.component_direction Y hp hf hg hK hσ hx hy⟩

theorem stable_visit_extra_compared {c C q : ℝ} (hc : 0 < c) (hC : 0 < C) (hq : 0 < q) :
    ∃ ρ > (0:ℝ), ρ ≤ 1 ∧ ∃ d > (0:ℝ), d ≤ 1 ∧ ∀ d' > (0:ℝ), d' ≤ d → ∀ᶠ u in 𝓝[>] (0:ℝ),
    let t := (1/u)^((1:ℝ)/5)
    ∀ (hu : 0 < u) {k : ℕ} [NeZero k] {D K J H κ v T σ B β s b₀ τ : ℝ} {n₀ : ℕ}
      (A : ∀ l r, VisitFlag k l r → (Path × Path) → Finset (Fin k) → Prop)
      (_ : 0 < κ) (_ : 0 < H) (_ : 0 ≤ K) (_ : |σ| ≤ 1)
      (_ : 4*J*κ*(H+κ) ≤ ρ*t)
      (_ : ∀ l r a U, MeasurableSet {p | A l r a p U})
      (_ : ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → (l:ℝ) ≤ d'*t → (r:ℝ) ≤ d'*t →
        (Fintype.card (Finset (Fin l)):ℝ) ≤ exp (1*t) →
        ∀ a p U, A l r a p U → visitExtraCertified hu t D K J H κ v T ρ C σ B β s b₀ τ n₀ a p U),
    ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
      ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → (l:ℝ) ≤ d'*t → (r:ℝ) ≤ d'*t →
        ∀ a U, A l r a p U → ∃ w V, A l r a w V ∧
          visitExtraCompared k hu D K J H κ v T (C*t) (c*t) σ B β s b₀ τ n₀ p w := by
  obtain ⟨ρ₀,hρ₀,δ,hδ,h⟩ := stable_visit_flexible_law hc hC
  let ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  obtain ⟨d,hd,hb⟩ := visit_flag_budget hρ hδ
  refine ⟨ρ,hρ,min_le_right _ _,min (min d c) 1,lt_min (lt_min hd hc) one_pos,min_le_right _ _,?_⟩
  intro d' hd' hle'
  have hle := (le_min_iff.mp hle').1
  filter_upwards [stable_visit_length_union hρ₀ hd' hq] with
    u hl t hu k hk D K J H κ v T σ B β s b₀ τ n₀ A hκ hH hK hσ hf hm hs
  have ht : 0 < t := by unfold t; positivity
  refine hl (fun l r p => ∀ a U, A l r a p U → ∃ w V, A l r a w V ∧
    visitExtraCompared k hu D K J H κ v T (C*t) (c*t) σ B β s b₀ τ n₀ p w) ?_
  intro l r hl hr hl' hr'
  have he := mul_le_mul_of_nonneg_right (le_min_iff.mp hle).1 ht.le
  obtain ⟨h₁,h₂⟩ := hb ht (hl'.trans he) (hr'.trans he)
  have ha := hs l r hl hr hl' hr' (h₂.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)))
  have hρ' : ρ*t ≤ ρ₀*t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
  obtain ⟨E,_,hE,hp⟩ := h (K:=K) (D:=D) (fun a => (visitFlagLayout u D a).scheme u)
    (A:=A l r) hu hκ hH ht h₁ (show ρ ≤ ρ₀ from min_le_left _ _)
    (h₂.trans (exp_le_exp.mpr hρ')) (hf.trans hρ') (hm l r)
    (fun a w U hh => (ha a w U hh).1)
    (fun a w U hh => ⟨visit_flag_protected u D a,(ha a w U hh).2.1⟩)
    (fun a w U hh => (ha a w U hh).2.2.1)
  refine ⟨E,hE,?_⟩
  intro p hn a U hU
  obtain ⟨w,V,hw,hv⟩ := hp p hn a U hU
  exact ⟨w,V,hw,(ha a p U hU).compare (ha a w V hw) hv hK hσ
    (hl'.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hle).2 ht.le))⟩



end OracleCount.GridCone
