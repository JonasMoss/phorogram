module
public import GridCounts.StableVisitSource
import Mathlib.Tactic

/-! # Every accepted record on the good event gives a witness

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use a common event for all code lengths and all optimal paths. It gives
the list bounds, the exchange hypotheses and the signed surplus.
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

def visitListed (k : ℕ) (u t ρ d β : ℝ) (P : ℕ) (p : Path × Path) : Prop :=
  ∀ l : ℕ, 1 ≤ l → (l:ℝ) ≤ d*t →
    let F := visitAnchorList u t (ρ/21) ∅ l (lineSteps k 0 u p)
    (F.card:ℝ) ≤ exp (ρ*t) ∧
    ∀ ⦃γ : ℝ⦄, |γ| ≤ |β| → ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, BridgeOpt k u γ p x j →
    ∀ ⦃D : ℝ⦄ ⦃I : Finset ℕ⦄ ⦃f : Fin l → Fin k⦄, visitTrace u D P I x j f → f ∈ F

def visitRegular (k : ℕ) (u D K J H κ v T n e β M : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
    ((j+m:ℕ):ℝ) ≤ M ∧ visitMeetBound u D v K T (linePath p) x j ∧
    ∃ I, visitCapture u (u*k) D K J H κ n e (linePath p) x j y m I

def visitCertified [NeZero k] (u t D K J H κ v T ρ C σ B : ℝ)
    (a : VisitFlag k l r) (p : Path × Path) (U : Finset (Fin k)) : Prop :=
  let A := visitFlagLayout u D a
  let z := lineSteps k 0 u p
  let F := visitAnchorList u t (ρ/21) ∅ l z
  let G := visitAnchorList u t (ρ/21) ∅ r z
  (U.card:ℝ) ≤ C*t ∧ (a.1 ∈ F ∧ a.2.1 ∈ G ∧ (F.card:ℝ) ≤ exp (ρ*t) ∧
    (G.card:ℝ) ≤ exp (ρ*t)) ∧ (A.scheme u).fits u D K J H κ z ∧
    ∃ X : VisitWitness (A.scheme u) (A.group u) u D D K v T z U,
      B ≤ σ*(X.left.total-X.right.total)

theorem visitSource.certify [NeZero k]
    (h : visitSource u D K J H κ n e β σ N P a p U)
    (hu : 0 < u) (hD : 0 < D) (hJ : 0 < J) (hσ : |σ| ≤ 1)
    (hv : |linePrice u β| ≤ v) (hk : K*|linePrice u β| ≤ D^3)
    (hl : 1 ≤ l) (hr : 1 ≤ r) (hl' : (l:ℝ) ≤ d*t) (hr' : (r:ℝ) ≤ d*t)
    (hs : visitListed k u t ρ d β P p)
    (hg : visitRegular k u D K J H κ v T n e β (C*t) p) :
    visitCertified u t D K (n*J) H κ v T ρ C σ (N-e) a p U := by
  obtain ⟨j,m,f,g,hx,hy,hc,hm,hgap,rfl⟩ := h
  obtain ⟨hh,hb,_⟩ := hg hx hy
  obtain ⟨hp,hf,W,hw⟩ := hm.witness hc hu hD hJ hx hy hb hv hk
  obtain ⟨h₁,h₂⟩ := hs l hl hl'
  obtain ⟨h₃,h₄⟩ := hs r hr hr'
  refine ⟨(Nat.cast_le.mpr hp).trans hh,⟨h₂ (γ:=0) (by simp) hx hm.1,
    h₄ le_rfl hy hm.2,h₁,h₃⟩,hf,W,?_⟩
  have hg' (z : ℝ) : σ*z ≤ |z| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ)
  linarith only [hgap,(hg' _).trans hw]

end OracleCount.GridCone
