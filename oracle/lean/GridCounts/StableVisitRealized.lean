module
public import GridCounts.StableVisitCapture
import Mathlib.Tactic

/-! # A fitted exchange carrying the whole signed count up to tolerance

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Read the scheme from the two sets of extreme times, with one common
candidate budget for every family of at most n blocks.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

/-- Exterior data realizing a signed count to within e. The two guard
sets have no entries outside the selected blocks. -/
def visitRealized {k : ℕ} [NeZero k] (u D K J H κ v T n e : ℝ) (p : Path × Path)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  let P := visitRouteMarks (k:=k) u x j ∪ visitRouteMarks u y m
  let z := lineSteps k 0 u p
  P.card ≤ j+m ∧ ∃ (I : Finset ℕ) (X Y : Finset (Fin k)), (I.card:ℝ) ≤ n ∧
    (∀ i ∈ I, visitBlock D 1 0 0 ≠ i ∧ visitBlock D 1 0 (u*k) ≠ i) ∧
    X.card ≤ 2*I.card ∧ Y.card ≤ 2*I.card ∧
    (∀ l ∈ X ∪ Y, visitBlock D 1 0 (visitTime u l) ∈ I) ∧
    ∃ (hX : ∀ i ∈ I, (visitBlockGuard u D 1 0 X i).Nonempty)
      (hY : ∀ i ∈ I, (visitBlockGuard u D 1 0 Y i).Nonempty),
      let A := VisitLayout.of_guards u D 1 0 I X Y hX hY
      A.clear u ∧ A.extreme u x j y m ∧ (A.scheme u).fits u D K (n*J) H κ z ∧
      ∃ W : VisitWitness (A.scheme u) (A.group u) u D D K v T z P,
        |((j:ℝ)-m) - (W.left.total - W.right.total)| ≤ e

theorem visitCapture.realize {k : ℕ} [NeZero k] {u K J H κ v T n e β : ℝ} {p : Path × Path}
    (h : visitCapture u (u*k) D K J H κ n e (linePath p) x j y m I)
    (hu : 0 < u) (hD : 0 < D) (hJ : 0 < J)
    (hx : BridgeOpt k u 0 p x j) (hy : BridgeOpt k u β p y m)
    (hg : visitMeetBound u D v K T (linePath p) x j)
    (hv : |linePrice u β| ≤ v) (hk : K*|linePrice u β| ≤ D^3) :
    visitRealized (k:=k) u D K J H κ v T n e p x j y m := by
  obtain ⟨hn,hr,hc,he⟩ := h
  have ox := bestPath_bridgeField.mp hx.2.2
  have oy := bestPath_bridgeField.mp hy.2.2
  rw [show linePrice u 0 = 0 by simp [linePrice]] at ox
  obtain ⟨hp,X,Y,hX,hY,hb,ha,hd,hcl,hex,hf,W,hw⟩ :=
    visit_core_witness hu hD (ox.route hx.1 hx.2.1) (oy.route hy.1 hy.2.1) ox oy hg hv hk hc
      (fun i hi => (hr i hi).1) (fun i hi => (hr i hi).2.2)
  refine ⟨hp,I,X,Y,hn,fun i hi => ⟨(hr i hi).1,(hr i hi).2.1⟩,hX,hY,hb,ha,hd,
    hcl,hex,?_,W,by rwa [hw]⟩
  obtain ⟨p',b,P,r,x',y',j',m',L,C,hs,hl,hr',hz⟩ := hf
  exact ⟨p',b,P,r,x',y',j',m',L,C,hs,hl.trans (mul_le_mul_of_nonneg_right hn hJ.le),hr',hz⟩

end OracleCount.GridCone
