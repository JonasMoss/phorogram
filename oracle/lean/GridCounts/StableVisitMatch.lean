module
public import GridCounts.StableVisitTrace
import Mathlib.Tactic

/-! # Coding every captured family

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each trace is short when the block budget is small and the skip
bound is large. The flags recover the entire family.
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

def visitMatch (u D : ℝ) (P : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    (a : VisitFlag k l r) : Prop :=
  visitTrace u D P (visitFlagSet u D a) x j a.1 ∧
  visitTrace u D P (visitFlagSet u D a) y m a.2.1

theorem visitCapture.traces
    (hc : visitCapture u (u*k) D K J H κ n e (linePath p) x j y m I)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (hu : 0 < u) (hL : 0 < u*k) (hD : 0 < D) (hP : 0 < P) (hk : K ≤ (P:ℝ)) :
    ∃ l r : ℕ, 1 ≤ l ∧ 1 ≤ r ∧ l ≤ 2*I.card + j/P + 1 ∧ r ≤ 2*I.card + m/P + 1 ∧
      ∃ a : VisitFlag k l r, visitFlagSet u D a = I ∧ visitMatch u D P x j y m a := by
  obtain ⟨_,hr,hb,_⟩ := hc
  have hj : 0 < j := Nat.pos_of_ne_zero fun h =>
    hL.ne ((hx.left.symm.trans (congrArg x h.symm)).trans hx.right)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h =>
    hL.ne ((hy.left.symm.trans (congrArg y h.symm)).trans hy.right)
  have hw (i) (hi : i ∈ I) :
      visitLoad D 1 0 x j i + visitLoad D 1 0 y m i ≤ K := (hr i hi).2.2.1.1
  have he (i) (hi : i ∈ I) := And.intro (hr i hi).1 (hr i hi).2.1
  obtain ⟨l,hl,hl',f,hf⟩ := hx.visit_trace (y:=y) (m:=m) hu hj hD hP hk
    (fun i hi => ⟨(hb i hi).1,
      (le_add_of_nonneg_right (by unfold visitLoad; positivity)).trans (hw i hi)⟩) he
  obtain ⟨r,hr,hr',g,hg⟩ := hy.visit_trace (y:=x) (m:=j) hu hm hD hP hk
    (fun i hi => ⟨(hb i hi).2,
      (le_add_of_nonneg_left (by unfold visitLoad; positivity)).trans (hw i hi)⟩) he
  obtain ⟨F,hF⟩ := visit_flag_set (I:=I) (f:=f) g (fun i hi => (hf.1 i hi).nonempty)
  refine ⟨l,r,hl,hr,hl',hr',⟨f,g,F⟩,hF,?_⟩
  rw [visitMatch,hF]
  exact ⟨hf,hg⟩

end OracleCount.GridCone
