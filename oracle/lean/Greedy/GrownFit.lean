import Greedy.GrownCore

/-!
# Fitted trees, and the rate under any rule for the cuts

`RiskLe f n R Q`: the expected loss of all trees with the property Q, at once, is at most R. There
is one integrable random variable with mean at most R that bounds the loss of every such tree. So no
tree has to be chosen in a measurable way, and ties may be broken in any way. `RiskLe.fit` gives the
usual statement for one measurable choice.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f : ℝ → ℝ} {n : ℕ}

/-- One bound with mean at most R for the loss of all trees on [0,1] with property Q. -/
def RiskLe (f : ℝ → ℝ) (n : ℕ) (R : ℝ) (Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop) : Prop :=
  ∃ B : (Fin n → ℝ) → ℝ, Integrable B (iidLaw (densLaw f) n) ∧
    ∫ Y, B Y ∂iidLaw (densLaw f) n ≤ R ∧
    ∀ᵐ Y ∂iidLaw (densLaw f) n, ∀ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)),
      Root l r → Q _ l T r → treeLoss f l T r ≤ B Y

theorem treeLoss_nonneg {X : List ℝ} {l r : Cut X} (hR : Root l r) (T : Tree X) :
    0 ≤ treeLoss f l T r :=
  intervalIntegral.integral_nonneg_of_forall (by rw [hR.left, hR.right]; exact zero_le_one)
    fun _ => sq_nonneg _

/-- A choice of one tree per sample has expected loss at most R, if its loss is measurable. -/
theorem RiskLe.fit {R : ℝ} {Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop}
    (h : RiskLe f n R Q) (l r : ∀ Y : Fin n → ℝ, Cut (List.ofFn Y))
    (T : ∀ Y : Fin n → ℝ, Tree (List.ofFn Y))
    (hm : AEStronglyMeasurable (fun Y => treeLoss f (l Y) (T Y) (r Y)) (iidLaw (densLaw f) n))
    (hT : ∀ᵐ Y ∂iidLaw (densLaw f) n, Root (l Y) (r Y) ∧ Q _ (l Y) (T Y) (r Y)) :
    Integrable (fun Y => treeLoss f (l Y) (T Y) (r Y)) (iidLaw (densLaw f) n) ∧
      ∫ Y, treeLoss f (l Y) (T Y) (r Y) ∂iidLaw (densLaw f) n ≤ R := by
  obtain ⟨B, hB, hR, h⟩ := h
  have h1 : ∀ᵐ Y ∂iidLaw (densLaw f) n, ‖treeLoss f (l Y) (T Y) (r Y)‖ ≤ B Y := by
    filter_upwards [h, hT] with Y h1 h2
    rw [Real.norm_of_nonneg (treeLoss_nonneg h2.1 _)]
    exact h1 _ _ _ h2.1 h2.2
  have hi := hB.mono' hm h1
  exact ⟨hi, (integral_mono_ae hi hB (h1.mono fun _ h => (le_abs_self _).trans h)).trans hR⟩

theorem RiskLe.mono {R R' : ℝ} {Q Q' : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop}
    (h : RiskLe f n R Q) (hR : R ≤ R') (hQ : ∀ X l T r, Q' X l T r → Q X l T r) :
    RiskLe f n R' Q' := by
  obtain ⟨B, h1, h2, h3⟩ := h
  exact ⟨B, h1, h2.trans hR, h3.mono fun Y h l r T hR hT => h l r T hR (hQ _ _ _ _ hT)⟩

/-- P has the least loss among the prunings of T. -/
def BestPruning {X : List ℝ} (f : ℝ → ℝ) (l : Cut X) (P T : Tree X) (r : Cut X) : Prop :=
  Prunes P T ∧ ∀ P', Prunes P' T → treeLoss f l P r ≤ treeLoss f l P' r

/-- P comes from a tree T that is grown with the score s among the cuts allowed by A. It is T itself,
or a pruning with the best score minus lam per bin, or the pruning with the least true loss. -/
def CartFit (f : ℝ → ℝ) (lam : ℝ) {X : List ℝ} (A : Rule X) (l : Cut X) (P : Tree X) (r : Cut X) :
    Prop :=
  ∃ s, (s = lsScore ∨ s = logScore) ∧ ∃ T, Grown A (scoreGain s) l T r ∧
    (P = T ∨ MaxPriced s lam (fun P => Prunes P T) l P r ∨ BestPruning f l P T r)

theorem MaxPriced.near {X : List ℝ} {l r : Cut X} {s : Cut X → Cut X → ℝ} {lam : ℝ} {P T : Tree X}
    (h : MaxPriced s lam (fun P => Prunes P T) l P r) : Near s lam l P T r :=
  ⟨h.1, h.2 T (.refl T)⟩

theorem treeLoss_ext {X : List ℝ} {l r : Cut X} (hR : Root l r) (T : Tree X) :
    treeLoss (ext f) l T r = treeLoss f l T r := by
  unfold treeLoss loss
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [hR.left, hR.right, uIcc_of_le zero_le_one] at hx
  simp only [ext_eq hx]

/-- **Theorem 1** of oracle/entries/fitted-trees.md, the rate under any rule A. The trees need not
be grown greedily: G is any full tree of allowed cuts, and P is a pruning of G with at least the
priced score of G. -/
theorem rule_rate (hf : H1Density f) {c a C ε lam : ℝ} (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (hlam : 0 ≤ lam) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ h : ℝ,
      c ≤ h * (n:ℝ)^(1/3:ℝ) → h ≤ 1 → ∀ A : ∀ X : List ℝ, Rule X,
        (∀ X l c r, A X l c r → Inside l c r) →
        (∀ (X : List ℝ) (l r : Cut X) (G : Tree X), X.length = n → Root l r → Legal (A X) l G r →
          Leaves (fun l r => h ≤ r.x - l.x ∨ l.k + 4 ≤ r.k) l G r) →
        (∀ (X : List ℝ) (l r : Cut X) (G : Tree X), X.length = n → Root l r → Legal (A X) l G r →
          Leaves (fun l r => ∀ c, ¬ A X l c r) l G r → Good (ext f) X (ε*h) →
          Leaves (fun l r => a*h ≤ r.x - l.x ∧ r.x - l.x ≤ C*h) l G r) →
        RiskLe f n (K * h^2) fun X l P r => ∃ G s, (s = lsScore ∨ s = logScore) ∧
          Legal (A X) l G r ∧ Leaves (fun l r => ∀ c, ¬ A X l c r) l G r ∧ Near s lam l P G r := by
  obtain ⟨K, N, hK, H⟩ := core hf.dens (C := C) hc ha hε hlam
  refine ⟨K, N, hK, fun n hn h hch h1 A hA hsafe hgeo => ?_⟩
  obtain ⟨B, b1, b2, b3⟩ := H n hn h hch h1
  rw [hf.law_ext] at b1 b2 b3
  refine ⟨B, b1, b2, b3.mono fun Y hY l r P hR hP => ?_⟩
  obtain ⟨G, s, hs, hG, hfull, hN⟩ := hP
  have hlen : (List.ofFn Y).length = n := by simp
  have hlr : l.x < r.x := by rw [hR.left, hR.right]; exact zero_lt_one
  have hP := hG.prune hN.1
  have hi (a b : ℝ) : IntervalIntegrable (ext f) volume a b := hf.dens.cont.intervalIntegrable _ _
  have hi2 (a b : ℝ) : IntervalIntegrable (fun x => ext f x ^ 2) volume a b :=
    (hf.dens.cont.pow 2).intervalIntegrable _ _
  rw [← treeLoss_ext hR, treeLoss_eq hP (hA _) hlr (hi _ _) (hi2 _ _)]
  exact hY l r P G s hR hs hN (hG.inside (hA _) hlr) (hsafe _ l r P hlen hR hP)
    (hgeo _ l r G hlen hR hG hfull)

/-- The same for the trees that CART can fit. -/
theorem RiskLe.cart {R lam : ℝ} {A : ∀ X : List ℝ, Rule X}
    (h : RiskLe f n R fun X l P r => ∃ G s, (s = lsScore ∨ s = logScore) ∧
      Legal (A X) l G r ∧ Leaves (fun l r => ∀ c, ¬ A X l c r) l G r ∧ Near s lam l P G r) :
    RiskLe f n R fun X l P r => CartFit f lam (A X) l P r := by
  obtain ⟨B, h1, h2, h3⟩ := h
  refine ⟨B, h1, h2, h3.mono fun Y h l r P hR hP => ?_⟩
  obtain ⟨s, hs, T, hT, hP⟩ := hP
  have self : treeLoss f l T r ≤ B Y :=
    h l r T hR ⟨T, s, hs, hT.legal, hT.full, .refl T, le_rfl⟩
  rcases hP with rfl | hP | hP
  · exact self
  · exact h l r P hR ⟨T, s, hs, hT.legal, hT.full, hP.near⟩
  · exact (hP.2 T (.refl T)).trans self

end GrownTree
