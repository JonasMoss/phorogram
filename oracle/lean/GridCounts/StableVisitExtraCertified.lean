module
public import GridCounts.StableVisitExtraWitness
public import GridCounts.StableVisitExtraSource
import Mathlib.Tactic

/-! # Certification with a linear budget of translated contacts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the same label and normalized price. Only the bound for the
number of marked sites is multiplied by one plus the contact cap.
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


theorem visitExtraSource.certify [NeZero k] {hu : 0 < u} {A : ℝ}
    (h : visitExtraSource hu (A/t^4) n₀ D K J H κ n e β σ N P a p U)
    (ht : 0 < t) (hD : 0 < D) (hJ : 0 < J) (hσ : |σ| ≤ 1)
    (hv : |linePrice u β| ≤ v) (hk : K*|linePrice u β| ≤ D^3)
    (hl : 1 ≤ l) (hr : 1 ≤ r) (hl' : (l:ℝ) ≤ d*t) (hr' : (r:ℝ) ≤ d*t)
    (hs : visitListed k u t ρ d β P p)
    (hg : visitRegular k u D K J H κ v T n e β (C*t) p)
    (hρ : ρ ≤ 1) (hflag : (Fintype.card (Finset (Fin l)):ℝ) ≤ exp (1*t))
    (hβ : |β| ≤ 1)
    (hbudget : ∀ ⦃x j⦄, Route (latticeSites 0 u) 0 (u*k) x j →
      BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
      markBudget t x j ≤ K₀*t)
    (hop : visitOppositeBound hu t A B 1 K₀ (ρ/21) D ε n₀ k l r p) :
    visitExtraCertified hu t D K (n*J) H κ v T ρ ((1+n₀)*C) σ (N-e) β
      (A/t^4) (B/t^2) (ε*t) n₀ a p U := by
  obtain ⟨j,m,f,g,hx,hy,hc,hm,hgap,rfl⟩ := h
  obtain ⟨hh,hb,_⟩ := hg hx hy
  obtain ⟨hp,hf,W,hw',hy₁,hy₂,hw⟩ := hm.witness_exact hc hu hD hJ hx hy hb hv hk
  obtain ⟨h₁,h₂⟩ := hs l hl hl'
  obtain ⟨h₃,h₄⟩ := hs r hr hr'
  have hl₀ := h₂ (γ:=0) (by simp) hx hm.1
  have hr₀ := h₄ le_rfl hy hm.2
  let X := W.enlarge (V:=_ ∪ visitOppositeMarks hu D (A/t^4) n₀ a
    (decodeWidth u g) m (visitOrigin p)) subset_union_left
  refine ⟨?_,⟨hl₀,hr₀,h₁,h₃⟩,hf,X,hw'.enlarge _,?_,hm.layout.1,?_,?_⟩
  · have hc' : ((j+m:ℕ):ℝ) ≤ C*t := hh
    refine le_trans (Nat.cast_le.mpr ((card_union_le _ _).trans
      (Nat.add_le_add hp (visitOppositeMarks.card hu)))) ?_
    rw [Nat.cast_add (j+m),Nat.cast_mul, mul_assoc]
    have hle : (m:ℝ) ≤ C*t := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hc'
    linarith only [hc',mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n₀)]
  · change N-e ≤ σ*(W.left.total-W.right.total)
    have hg' (z : ℝ) : σ*z ≤ |z| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ)
    linarith only [hgap,(hg' _).trans hw]
  · dsimp only [X,VisitWitness.enlarge]
    rw [hy₁,hy₂]
    exact subset_union_right
  have hρ' := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ ht.le)
  exact hop a hl₀ hr₀ (h₁.trans hρ') (h₃.trans hρ') hflag hβ hw'.routeRight hw'.bestRight
    (hbudget hw'.routeRight hw'.bestRight)

end OracleCount.GridCone
