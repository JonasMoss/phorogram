module

public import HaarRisk.KnotChoose
public import HaarRisk.KnotBins
public import HaarRisk.KnotHaar

/-! # Brownian observations on a forest of interval trees

See oracle/notes/knot-stein.md, "Choosing a tree on the same data".
The input to every tree is the same path. All scores use actual increments
of t²/2 + W(t), and all losses use the noise on the selected bins. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Many
open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal Topology

/-- A deterministic menu. Label just the splits used by some candidate. -/
structure Design (L : ℝ) where
  ι : Type
  [de : DecidableEq ι]
  [ft : Fintype ι]
  T : SplitTree ι
  c : ι → Cut
  layout : T.Layout c 0
  width : T.width = L
  sets : Finset (Finset ι)
  ne : sets.Nonempty
  cover : ∀ i : ι, ∃ S ∈ sets, i ∈ S
  allows : ∀ S ∈ sets, T.Allows S
  price : Finset ι → ℝ

attribute [instance] Design.de Design.ft

def noise {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) := W t.toNNReal ω

namespace Design
variable {L : ℝ} (D : Design L)

def menu : Menu D.ι := ⟨D.sets,D.ne,D.cover,fun i => (D.c i).contrast (fun x => x^2/2),D.price⟩

def score (X : ℝ → ℝ) (S : Finset D.ι) :=
  D.T.fromPath (fun _ y => y^2) (fun t => t^2/2 + X t) S 0 - D.price S

def deficit (X : ℝ → ℝ) (S : Finset D.ι) :=
  (D.sets.sup' D.ne (D.score X) - D.score X S) / L

def risk (X : ℝ → ℝ) (S : Finset D.ι) :=
  D.T.fromPath (fun l y => l^3/12 + y^2) X S 0 / L

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

def realize (hw : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t)) : Tree P L where
  ι := D.ι
  T := D.T
  M := D.menu
  width := D.width
  valid := D.layout.valid
  allows := D.allows
  z ω i := (D.c i).contrast (noise W ω)
  root ω := (noise W ω L - noise W ω 0) / √L
  marginal := Cut.haar_law D.c (D.layout.compatible fun i => by
    obtain ⟨S,hS,hi⟩ := D.cover i
    exact (D.allows S hS).subset hi) hw hm

variable (hw : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t))

theorem root_int : Integrable (fun ω => ((D.realize hw hm).root ω)^2) P :=
  (gaussianReal_div_const (hw.hasLaw_sub L.toNNReal (0:ℝ).toNNReal) (√L)).hasGaussianLaw.memLp_two.integrable_sq

theorem risk_eq (ω : Ω) (S : Finset D.ι) :
    D.risk (noise W ω) S = (D.realize hw hm).risk ω S := by
  rw [risk, D.layout.fromPath_eq, D.width, zero_add]
  rfl

theorem deficit_eq (ω : Ω) (S : Finset D.ι) (hS : S ∈ D.sets) :
    D.deficit (noise W ω) S = (D.realize hw hm).deficit ω S := by
  let X := noise W ω
  let Y := fun t => t^2/2 + X t
  let z := fun i => (D.c i).contrast X
  let m := (Y (0+D.T.width)-Y 0)/√D.T.width
  have he (U : Finset D.ι) (hU : U ∈ D.sets) :
      D.score X U = m^2 + D.menu.score z U := by
    rw [score, D.layout.fromPath_eq]
    simp_rw [Cut.contrast_add]
    exact SplitTree.score D.layout.valid (D.allows U hU) m z D.price
  change (D.sets.sup' D.ne (D.score X) - D.score X S) / L =
    (D.sets.sup' D.ne (D.menu.score z) - D.menu.score z S) / L
  rw [sup'_congr D.ne rfl he, ← add_sup', he _ hS, add_sub_add_left_eq_sub]

end Design

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L d : ℝ} {k : ℕ} {W : ℝ≥0 → Ω → ℝ}

abbrev Candidate (D : Fin k → Design L) :=
  (j : Fin k) × {S : Finset (D j).ι // S ∈ (D j).sets}

structure Search (Ω : Type) [MeasurableSpace Ω] (L : ℝ) where
  size : ℕ
  design : Fin size → Design L
  pick : Ω → Candidate design
  measurable : ∀ i, MeasurableSet {ω | pick ω = i}

namespace Search
variable (A : Search Ω L)

def cost (d : ℝ) (ω : Ω) :=
  (A.design (A.pick ω).1).T.widthCost d (A.pick ω).2.val / L

def loss (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  (A.design (A.pick ω).1).risk (noise W ω) (A.pick ω).2.val

def short (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  (A.design (A.pick ω).1).deficit (noise W ω) (A.pick ω).2.val

/-- Construct the selection with the original, binwise random variables. -/
def observed (d : ℝ) (hw : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    Selection P L d := by
  let G := fun j => (A.design j).realize hw hm
  let B := choose d G (fun j => (A.design j).root_int hw hm) A.pick A.measurable
  have he (ω) : A.short W ω = B.e ω :=
    (A.design (A.pick ω).1).deficit_eq hw hm ω _ (A.pick ω).2.property
  have hr (ω) : A.loss W ω = B.R ω :=
    (A.design (A.pick ω).1).risk_eq hw hm ω _
  exact {
    size := A.size
    trees := G
    W := A.cost d
    R := A.loss W
    e := A.short W
    hw := B.hw
    hx := (funext hr).symm ▸ B.hx
    hm := (funext he).symm ▸ B.hm
    chosen := fun ω => ⟨(A.pick ω).1, (A.pick ω).2.val, (A.pick ω).2.property,
      rfl, hr ω, he ω⟩
  }
end Search

/-- Equation (7) on a common Brownian path. The choice may use the full
data. Only the selected menu's relative score deficit has to tend to zero.
All three quantities (cost, loss and deficit) are per unit length. -/
theorem brownian_many {length : ℕ → ℝ} (A : ∀ n, Search Ω (length n))
    (hw : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (hd : 0 < d) (hd3 : d^3 = 6) (hL : Filter.Tendsto length Filter.atTop Filter.atTop)
    (hsize : ∀ c : ℝ, 0 < c → ∀ᶠ n in Filter.atTop, ((A n).size : ℝ) ≤ exp (c*length n))
    (hdef : ∀ a : ℝ, 0 < a → Filter.Tendsto
      (fun n => P.real {ω | a < (A n).short W ω}) Filter.atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n => P.real {ω | (A n).loss W ω + ε < bound (rate d) ((A n).cost d ω)})
      Filter.atTop (𝓝 0) ∧
    ∀ᶠ n in Filter.atTop, bound (rate d) (∫ ω, (A n).cost d ω ∂P) ≤
      (∫ ω, (A n).loss W ω ∂P) + ε :=
  many_trees (P := fun _ => P) (fun n => (A n).observed d hw hm) hd hd3 hL hsize hdef ε hε

end OracleCount.Knot.Many
