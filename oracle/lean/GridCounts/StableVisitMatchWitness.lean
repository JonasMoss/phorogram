module
public import GridCounts.StableVisitMatch
import Mathlib.Tactic

/-! # A shared label recovers the witness on every accepted sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Decode both pairs of guards. All groups are fixed by the label, while
the paths, the sections and the signed count can vary with the sample.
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

variable [NeZero k]

theorem visitMatch.layout (h : visitMatch u D P x j y m a) :
    let A := visitFlagLayout u D a
    A.clear u ∧ A.extreme u x j y m := by
  have hX := fun i hi => (h.1.1 i hi).nonempty
  have hY := fun i hi => (h.2.1 i hi).nonempty
  rw [visit_flag_layout (a:=a) rfl hX hY]
  constructor
  · refine VisitLayout.of_guards_clear hX hY ?_
    intro i hi
    obtain ⟨a,c,ha,ha',_⟩ := h.1.1 i hi
    obtain ⟨d,e,hd,hd',_⟩ := h.2.1 i hi
    exact ⟨a,c,d,e,ha,hd,ha',hd'⟩
  intro i hi
  obtain ⟨a,c,ha,ha',hl,hr⟩ := h.1.1 i hi
  obtain ⟨d,e,hd,hd',hl',hr'⟩ := h.2.1 i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := VisitLayout.of_guards_pair hX hY hi ha hd ha' hd'
  rw [h₁,h₂,h₃,h₄]
  exact ⟨hl,hr,hl',hr'⟩

theorem visitMatch.witness_exact
    (h : visitMatch u D P x j y m a)
    (hc : visitCapture u (u*k) D K J H κ n e (linePath p) x j y m (visitFlagSet u D a))
    (hu : 0 < u) (hD : 0 < D) (hJ : 0 < J)
    (hx : BridgeOpt k u 0 p x j) (hy : BridgeOpt k u β p y m)
    (hg : visitMeetBound u D v K T (linePath p) x j)
    (hv : |linePrice u β| ≤ v) (hk : K*|linePrice u β| ≤ D^3) :
    let U := visitRouteMarks (k:=k) u x j ∪ visitRouteMarks u y m
    let z := lineSteps k 0 u p
    let A := visitFlagLayout u D a
    U.card ≤ j+m ∧ (A.scheme u).fits u D K (n*J) H κ z ∧
      ∃ W : VisitWitness (A.scheme u) (A.group u) u D D K v T z U,
        W.completeAt (linePrice u β) ∧ W.right.x = y ∧ W.right.j = m ∧
        |((j:ℝ)-m) - (W.left.total - W.right.total)| ≤ e := by
  obtain ⟨hn,hr,hc,he⟩ := hc
  have ox := bestPath_bridgeField.mp hx.2.2
  have oy := bestPath_bridgeField.mp hy.2.2
  rw [show linePrice u 0 = 0 by simp [linePrice]] at ox
  have hl := h.layout
  rw [visit_flag_layout (a:=a) rfl (fun i hi => (h.1.1 i hi).nonempty)
    (fun i hi => (h.2.1 i hi).nonempty)] at hl ⊢
  obtain ⟨hp,hf,W,hw',hy₁,hy₂,hw⟩ := visit_guards_witness_exact hu hD (ox.route hx.1 hx.2.1)
    (oy.route hy.1 hy.2.1) ox oy hg hv hk hc (fun i hi => (hr i hi).2.2) hl.1 hl.2
  refine ⟨hp,?_,W,hw',hy₁,hy₂,by rwa [hw]⟩
  obtain ⟨p',b,N,r,x',y',j',m',L,C,hs,hl,hr',hz⟩ := hf
  exact ⟨p',b,N,r,x',y',j',m',L,C,hs,hl.trans (mul_le_mul_of_nonneg_right hn hJ.le),hr',hz⟩

theorem visitMatch.witness
    (h : visitMatch u D P x j y m a)
    (hc : visitCapture u (u*k) D K J H κ n e (linePath p) x j y m (visitFlagSet u D a))
    (hu : 0 < u) (hD : 0 < D) (hJ : 0 < J)
    (hx : BridgeOpt k u 0 p x j) (hy : BridgeOpt k u β p y m)
    (hg : visitMeetBound u D v K T (linePath p) x j)
    (hv : |linePrice u β| ≤ v) (hk : K*|linePrice u β| ≤ D^3) :
    let U := visitRouteMarks (k:=k) u x j ∪ visitRouteMarks u y m
    let z := lineSteps k 0 u p
    let A := visitFlagLayout u D a
    U.card ≤ j+m ∧ (A.scheme u).fits u D K (n*J) H κ z ∧
      ∃ W : VisitWitness (A.scheme u) (A.group u) u D D K v T z U,
        W.completeAt (linePrice u β) ∧ |((j:ℝ)-m) - (W.left.total - W.right.total)| ≤ e := by
  obtain ⟨hp,hf,W,hw,_,_,heq⟩ := visitMatch.witness_exact
    h hc hu hD hJ hx hy hg hv hk
  exact ⟨hp,hf,W,hw,heq⟩

end OracleCount.GridCone
