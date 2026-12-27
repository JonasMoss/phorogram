module
public import Penalised.FastWienerWide
import Mathlib.Tactic

/-! Splitting a bounded-width partition at a prescribed point, with all changes confined to a window of length six. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerCut
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope
open scoped Classical

variable {l r x T H : ℝ} {D : Bins}

theorem split (h : Fits l r D) (hl : l ≤ x) (hr : x ≤ r) (hk : IsKnot D x) :
    ∃ A B, D = A ∪ B ∧ Fits l x A ∧ Fits x r B := by
  let A := D.filter fun e => e.2 ≤ x
  let B := D.filter fun e => x ≤ e.1
  have a {e} (he : e ∈ A) := Finset.mem_filter.mp he
  have b {e} (he : e ∈ B) := Finset.mem_filter.mp he
  refine ⟨A,B,?_,⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩,
    ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩⟩
  · ext e
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun he => (lt_or_ge e.1 x).imp (fun h' => ⟨he,hk _ he h'⟩) (fun h' => ⟨he,h'⟩),
      fun hh => hh.elim And.left And.left⟩
  · exact fun e he => ⟨(h.1.proper _ (a he).1).1,(h.1.proper _ (a he).1).2.1,(a he).2⟩
  · exact fun _ he _ hf => h.1.sep _ (a he).1 _ (a hf).1
  · intro t ht
    obtain ⟨e,he,he'⟩ := h.1.covers t ⟨ht.1,ht.2.trans_le hr⟩
    exact ⟨e,Finset.mem_filter.mpr ⟨he,hk e he (he'.1.trans_lt ht.2)⟩,he'⟩
  · exact fun _ he => h.2 _ (a he).1
  · exact fun e he => ⟨(b he).2,(h.1.proper _ (b he).1).2⟩
  · exact fun _ he _ hf => h.1.sep _ (b he).1 _ (b hf).1
  · intro t ht
    obtain ⟨e,he,he'⟩ := h.1.covers t ⟨hl.trans ht.1,ht.2⟩
    exact ⟨e,Finset.mem_filter.mpr ⟨he,le_of_not_gt fun hh =>
      he'.2.not_ge ((hk e he hh).trans ht.1)⟩,he'⟩
  exact fun _ he => h.2 _ (b he).1

theorem knot (h : Fits l r D) {e : Bin} (he : e ∈ D) :
    IsKnot D e.1 ∧ IsKnot D e.2 := by
  constructor
  · intro f hf hf'
    rcases h.1.sep _ hf _ he with rfl|ha|ha
    · exact (lt_irrefl _ hf').elim
    · exact ha
    exact (hf'.not_ge ((h.1.proper _ he).2.1.le.trans ha)).elim
  intro f hf hf'
  rcases h.1.sep _ hf _ he with rfl|ha|ha
  · exact le_rfl
  · exact ha.trans (h.1.proper _ he).2.1.le
  exact (hf'.not_ge ha).elim

theorem fill (h : r-l ∈ Icc (1:ℝ) 3) : ∃ A, Fits l r A := by
  have single {a b : ℝ} (hh : b-a ∈ Icc (1/2:ℝ) 2) : Fits a b {(a,b)} := by
    exact ⟨Patch.singleton (by linarith [hh.1]) trivial trivial,by simpa using hh⟩
  have hl : (l+r)/2-l ∈ Icc (1/2:ℝ) 2 := by constructor <;> linarith [h.1,h.2]
  have hr : r-(l+r)/2 ∈ Icc (1/2:ℝ) 2 := by constructor <;> linarith [h.1,h.2]
  exact ⟨_,WienerMap.append (single hl) (single hr) (by linarith [h.1]) (by linarith [h.1])⟩

theorem middle (h : Fits 0 (T+H) D) (ht : 4 ≤ T) (hh : 4 ≤ H) :
    ∃ a b A B C, D = A ∪ (B ∪ C) ∧ T-a ∈ Icc (1:ℝ) 3 ∧ b-T ∈ Icc (1:ℝ) 3 ∧
      Fits 0 a A ∧ Fits a b B ∧ Fits b (T+H) C := by
  obtain ⟨e,he,he'⟩ := h.1.covers (T-1) ⟨by linarith,by linarith⟩
  have ha : T-e.1 ∈ Icc (1:ℝ) 3 := by constructor <;> linarith [he'.1,he'.2,(h.2 _ he).2]
  obtain ⟨A,R,hd,hl,hr⟩ := split h (h.1.proper _ he).1 (by linarith [ha.1]) (knot h he).1
  obtain ⟨f,hf,hf'⟩ := hr.1.covers (T+1) ⟨by linarith [ha.1],by linarith⟩
  have hb : f.2-T ∈ Icc (1:ℝ) 3 := by constructor <;> linarith [hf'.1,hf'.2,(hr.2 _ hf).2]
  obtain ⟨B,C,hbc,hb',hc⟩ := split hr (by linarith [ha.1,hb.1]) (hr.1.proper _ hf).2.2 (knot hr hf).2
  exact ⟨e.1,f.2,A,B,C,by rw [hd,hbc],ha,hb,hl,hb',hc⟩

end OracleCount.Penalised.Extreme.Fast.WienerCut
