module
public import GridCounts.WindowChainGrid
public import GridCounts.WindowWeightSample
import Mathlib.Tactic

/-! # Transitions between bins labelled by their counts

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). At a fixed
next length all candidate second bins occupy the same interval.
Their distinct count labels give disjoint events within (3.1).
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- A family of bin states. Natural length is cells / L. For a
given left end and length there is at most one state per count. -/
structure ChainBins (α : Type) (μ : Measure ℝ) (n : ℕ) (L T m S : ℝ) where
  left : α → ℝ
  right : α → ℝ
  cells : α → ℕ
  hits : α → ℕ
  ordered : ∀ a, left a ≤ right a
  pos : ∀ a, 0 < cells a
  bounded : ∀ a, (cells a:ℝ)/L ≤ S
  mass : ∀ a, m*T^2*((cells a:ℝ)/L) ≤ (n:ℝ)*μ.real (Ioc (left a) (right a))
  same : ∀ a b, left a = left b → cells a = cells b →
    right a = right b ∧ (hits a = hits b → a = b)

namespace ChainBins

variable {α : Type} {μ : Measure ℝ} {n : ℕ} {L T m S : ℝ} (g : ChainBins α μ n L T m S)

def region (a : α) := Ioc (g.left a) (g.right a)

def rate (a : α) := (n : ℝ≥0)*(μ (g.region a)).toNNReal

def slope (a : α) := (((g.hits a:ℝ)-g.rate a)/T)/((g.cells a:ℝ)/L)

def allowed (c M β : ℝ) (k : ℕ) (a b : α) : Prop :=
  let x := c*(2:ℝ)^k*L^(-(2:ℝ)/5)
  g.right a = g.left b ∧ (g.cells a:ℝ)/L ≤ x ∧ (g.cells b:ℝ)/L ≤ x ∧
    slopePass M β L T ((g.cells a:ℝ)/L) ((g.cells b:ℝ)/L) (g.slope a) (g.rate b) (g.hits b)

def hitEvent (a : α) : Set Batch := {w | countIn (g.region a) w = g.hits a}

/-- For one length, sum the probabilities over all allowed counts. -/
theorem group_hits [IsProbabilityMeasure μ] {c M β : ℝ} {k : ℕ} {a b : α}
    {s : Finset α} (hs : ∀ d ∈ s, g.allowed c M β k a d ∧ g.cells d = g.cells b)
    (hb : b ∈ s) :
    ∑ d ∈ s, (poissonSample μ n).real (g.hitEvent d) ≤
      (poissonSample μ n).real {w |
        slopePass M β L T ((g.cells a:ℝ)/L) ((g.cells b:ℝ)/L)
          (g.slope a) (g.rate b) (countIn (g.region b) w)} := by
  have he {d e} (hd : d ∈ s) (he : e ∈ s) :
      g.region d = g.region e ∧ (g.hits d = g.hits e → d = e) := by
    have hl := (hs d hd).1.1.symm.trans (hs e he).1.1
    obtain ⟨hr,hde⟩ := g.same d e hl ((hs d hd).2.trans (hs e he).2.symm)
    exact ⟨by rw [region,region,hl,hr],hde⟩
  have hd : PairwiseDisjoint (s : Set α) g.hitEvent := by
    intro d hd e he' hne
    obtain ⟨hr,hin⟩ := he hd he'
    refine disjoint_left.mpr fun w hw hw' => hne (hin ?_)
    exact Eq.trans (Eq.symm hw) ((congrArg (fun I => countIn I w) hr).trans hw')
  rw [← measureReal_biUnion_finset hd (fun _ _ =>
    measurable_countIn measurableSet_Ioc (measurableSet_singleton _))]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  obtain ⟨d,hd,hw⟩ := mem_iUnion₂.mp hw
  have hr := (he hd hb).1
  have hp := (hs d hd).1.2.2.2
  unfold rate at hp
  rw [(hs d hd).2,hr] at hp
  change countIn (g.region d) w = g.hits d at hw
  rw [hr] at hw
  rw [mem_ofPred_eq,hw]
  exact hp

end ChainBins
end OracleCount.GridCone
