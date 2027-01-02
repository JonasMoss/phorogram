module
public import GridCounts.StableVisitCertified
public import GridCounts.StableVisitTraceBudget
import Mathlib.Tactic

/-! # Every surplus on a regular sample produces an accepted label

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Encode the optimizers by their full width sequences before selecting
the blocks. This leaves their counts unchanged, including in ties.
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

theorem visitRegular.source
    (h : visitRegular k u D K J H κ v T n e β (C*t) p)
    (hu : 0 < u) (hL : 0 < u*k) (hD : 0 < D) (hP : 0 < P) (hk : K ≤ (P:ℝ))
    (hd : ∀ {I : Finset ℕ} {j l : ℕ}, (I.card:ℝ) ≤ n → (j:ℝ) ≤ C*t →
      l ≤ 2*I.card + j/P + 1 → (l:ℝ) ≤ d*t)
    (hx : BridgeOpt k u 0 p x j) (hy : BridgeOpt k u β p y m)
    (hn : N ≤ σ*((j:ℝ)-m)) :
    ∃ l r : ℕ, 1 ≤ l ∧ 1 ≤ r ∧ (l:ℝ) ≤ d*t ∧ (r:ℝ) ≤ d*t ∧
      ∃ (a : VisitFlag k l r) (U : Finset (Fin k)), visitSource u D K J H κ n e β σ N P a p U := by
  obtain ⟨f,hf,_⟩ := visitBridgeOpt_decode hu hx
  obtain ⟨g,hg,_⟩ := visitBridgeOpt_decode hu hy
  obtain ⟨hm,_,I,hc⟩ := h hf hg
  obtain ⟨l,r,hl,hr,hl',hr',a,ha,hb⟩ := hc.traces (hf.2.2.route hf.1 hf.2.1)
    (hg.2.2.route hg.1 hg.2.1) hu hL hD hP hk
  have hj : (j:ℝ) ≤ C*t := (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hm
  have hm' : (m:ℝ) ≤ C*t := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hm
  have hi := hc.1
  rw [← ha] at hc
  exact ⟨l,r,hl,hr,hd hi hj hl',hd hi hm' hr',a,_,
    j,m,f,g,hf,hg,hc,hb,hn,rfl⟩

end OracleCount.GridCone
