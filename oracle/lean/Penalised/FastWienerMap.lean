module
public import Penalised.FastWienerPool
import Mathlib.Tactic

/-! Move the knots of a patch by a nondecreasing function, retaining all bins provided no width vanishes. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerMap
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool
open scoped Classical

variable {D E : Bins} {l c r : ℝ} {φ : ℝ → ℝ} {U : ℝ → Prop}

def pair (φ : ℝ → ℝ) (e : Bin) : Bin := (φ e.1,φ e.2)
def image (φ : ℝ → ℝ) (D : Bins) := D.image (pair φ)

theorem inj (h : Fits l r D) (hm : Monotone φ)
    (hw : ∀ e ∈ D, φ e.2-φ e.1 ∈ Icc (1/2:ℝ) 2) : InjOn (pair φ) ↑D := by
  intro e he f hf heq
  have ha : φ e.1 = φ f.1 := congrArg Prod.fst heq
  exact (h.1.sep _ he _ hf).resolve_right (fun h' =>
    h'.elim (fun h₁ => by linarith [(hw _ he).1,hm h₁])
      (fun h₂ => by linarith [(hw _ hf).1,hm h₂]))

theorem move (h : Fits l r D) (hm : Monotone φ)
    (hw : ∀ e ∈ D, φ e.2-φ e.1 ∈ Icc (1/2:ℝ) 2)
    (hu : ∀ e ∈ D, U (φ e.1) ∧ U (φ e.2)) (hlr : l ≤ r) :
    Patch U (φ l) (φ r) (image φ D) ∧
    ∀ e ∈ image φ D, e.2-e.1 ∈ Icc (1/2:ℝ) 2 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro _ hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨hm (h.1.proper e he).1,show φ e.1 < φ e.2 by linarith [(hw _ he).1],
      hm (h.1.proper _ he).2.2⟩
  · intro _ hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact hu e he
  · intro _ hi _ hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hj
    exact (h.1.sep _ he _ hf).imp (congrArg _) (Or.imp (@hm _ _) (@hm _ _))
  · intro x hx
    have hc (a : ℝ) (E : Bins) (ha : a ≤ r) (he : Patch (fun _ => True) a r E)
        (hl : φ a ≤ x) : ∃ e ∈ E, x ∈ Ico (φ e.1) (φ e.2) := by
      induction E using Finset.strongInductionOn generalizing a with
      | _ E ih =>
        have har : a < r := ha.lt_of_ne (fun eq => hx.2.not_ge (eq ▸ hl))
        obtain ⟨b,hb,_,hbr,ht⟩ := ShapePatch.peel he har
        rcases lt_or_ge x (φ b) with hh|hh
        · exact ⟨_,hb,hl,hh⟩
        obtain ⟨f,hf,ht'⟩ := ih _ (Finset.erase_ssubset hb) b hbr ht hh
        exact ⟨f,Finset.mem_of_mem_erase hf,ht'⟩
    obtain ⟨e,he,he'⟩ := hc l D hlr h.1 hx.1
    exact ⟨_,Finset.mem_image_of_mem _ he,he'⟩
  intro _ hi
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  exact hw e he

theorem mapFits (h : Fits l r D) (hm : Monotone φ)
    (hw : ∀ e ∈ D, φ e.2-φ e.1 ∈ Icc (1/2:ℝ) 2) (hlr : l ≤ r) :
    Fits (φ l) (φ r) (image φ D) :=
  move h hm hw (fun _ _ => ⟨trivial,trivial⟩) hlr

theorem append (hd : Fits l c D) (he : Fits c r E) (hl : l ≤ c) (hr : c ≤ r) :
    Fits l r (D ∪ E) :=
  ⟨hd.1.append he.1 hl hr,fun e h => (Finset.mem_union.mp h).elim (hd.2 e) (he.2 e)⟩

theorem add (hd : Fits l c D) (he : Fits c r E) (W : Path) (t : ℝ) :
    sumCost W t (D ∪ E) = sumCost W t D + sumCost W t E := by
  apply Finset.sum_union
  exact Finset.disjoint_left.mpr fun e h h' =>
    (hd.1.proper _ h).2.1.not_ge ((hd.1.proper _ h).2.2.trans (he.1.proper _ h').1)

end OracleCount.Penalised.Extreme.Fast.WienerMap
