import Greedy.GrownFloor

/-!
# A finite menu of fractions, least width of order n^(-1/3)

Theorem 4, first case, of oracle/entries/fitted-trees.md. The place of a cut, as a share of the
width of its bin, comes from a finite set S. The tree is grown by CART and pruned, or it is the best
tree of all by score minus price.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f : ℝ → ℝ} {X : List ℝ} {l r : Cut X} {A : Rule X} {w : ℝ}

/-- A rule with a least width has a full tree on every bin. -/
theorem exists_full (hw : 0 < w) (hA : ∀ l c r, A l c r → WideParts w l c r) (m : ℕ) (l r : Cut X)
    (h : r.x - l.x ≤ m*w) : ∃ G, Legal A l G r ∧ Leaves (fun l r => ∀ c, ¬ A l c r) l G r := by
  induction m generalizing l r with
  | zero =>
    refine ⟨.leaf, trivial, fun c hc => ?_⟩
    have := hA _ _ _ hc
    rw [Nat.cast_zero, zero_mul] at h
    linarith [this.1, this.2]
  | succ m ih =>
    by_cases hc : ∃ c, A l c r
    · obtain ⟨c, hc⟩ := hc
      have := hA _ _ _ hc
      push_cast at h
      obtain ⟨L, h1, h2⟩ := ih l c (by linarith [this.2])
      obtain ⟨R, h3, h4⟩ := ih c r (by linarith [this.1])
      exact ⟨.node c L R, ⟨hc, h1, h3⟩, h2, h4⟩
    · exact ⟨.leaf, trivial, fun c h => hc ⟨c, h⟩⟩

/-- Every tree of allowed cuts is a pruning of a full one. -/
theorem Legal.refine (hw : 0 < w) (hA : ∀ l c r, A l c r → WideParts w l c r) {P : Tree X}
    (h : Legal A l P r) :
    ∃ G, Prunes P G ∧ Legal A l G r ∧ Leaves (fun l r => ∀ c, ¬ A l c r) l G r := by
  induction P generalizing l r with
  | leaf =>
    obtain ⟨m, hm⟩ := exists_nat_ge ((r.x - l.x)/w)
    obtain ⟨G, h1, h2⟩ := exists_full hw hA m l r ((div_le_iff₀ hw).mp hm)
    exact ⟨G, .stop G, h1, h2⟩
  | node c L R hL hR =>
    obtain ⟨L', a1, a2, a3⟩ := hL h.2.1
    obtain ⟨R', b1, b2, b3⟩ := hR h.2.2
    exact ⟨.node c L' R', .keep c a1 b1, ⟨h.1, a2, b2⟩, a3, b3⟩

/-- The global fit: the best score minus lam per bin among all trees of allowed cuts. -/
def GlobalFit (lam : ℝ) (A : Rule X) (l : Cut X) (P : Tree X) (r : Cut X) : Prop :=
  ∃ s, (s = lsScore ∨ s = logScore) ∧ MaxPriced s lam (fun P => Legal A l P r) l P r

/-- **Theorem 4, first case, with constants.** For a density in H^1[0,1] and a finite set S that has
a fraction in (0,1), CART with pruning at a fixed price and the global fit at that price have
expected loss at most K w^2 if the least width w is between c n^(-1/3) and 1. -/
theorem menu_rate (hf : H1Density f) {S : Finset ℝ} (hS : ∃ p ∈ S, 0 < p ∧ p < 1) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ w : ℝ,
      c ≤ (n:ℝ)^(1/3:ℝ) * w → w ≤ 1 → RiskLe f n (K * w^2) fun _ l P r =>
        CartFit f lam (menuRule S w) l P r ∨ GlobalFit lam (menuRule S w) l P r := by
  obtain ⟨p, hp, hp0, hp1⟩ := hS
  have hq : 0 < min p (1-p) := lt_min hp0 (by linarith)
  obtain ⟨K, N, hK, H⟩ := rule_rate hf (C := 1/min p (1-p)) hc zero_lt_one zero_lt_one hlam
  refine ⟨K, N, hK, fun n hn w hch h1 => ?_⟩
  rw [mul_comm] at hch
  have hw : 0 < w := by
    by_contra hneg
    nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hneg))
      (Real.rpow_nonneg n.cast_nonneg (1/3:ℝ) : 0 ≤ (n:ℝ)^(1/3:ℝ))]
  have hsize : ∀ (X : List ℝ) (l r : Cut X) (G : Tree X), Root l r →
      Legal (menuRule S w) l G r → Leaves (fun l r => w ≤ r.x - l.x) l G r := by
    intro X l r G hR hG
    refine hG.leaves (S := fun l r => w ≤ r.x - l.x) (fun l c r h _ => h.2.1) ?_
    rw [hR.left, hR.right, sub_zero]; exact h1
  have h := H n hn w hch h1 (fun _ => menuRule S w) (fun _ _ _ _ h => h.1)
    (fun X l r G _ hR hG => (hsize X l r G hR hG).mono fun _ _ h => .inl h) (by
      intro X l r G _ hR hG hfull _
      refine ((hsize X l r G hR hG).and hfull).mono fun l r h => ⟨by linarith [h.1], ?_⟩
      by_contra hwide
      have hwid : 0 < r.x - l.x := hw.trans_le h.1
      have hb : w < min p (1-p) * (r.x - l.x) := by
        rw [not_le, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hq] at hwide
        linarith
      have a1 := mul_le_mul_of_nonneg_right (min_le_left p (1-p)) hwid.le
      have a2 := mul_le_mul_of_nonneg_right (min_le_right p (1-p)) hwid.le
      have e : (cutAt X (l.x + p*(r.x-l.x))).x = l.x + p*(r.x-l.x) := rfl
      exact h.2 (cutAt X (l.x + p*(r.x-l.x)))
        ⟨⟨by rw [e]; linarith, by rw [e]; linarith⟩, ⟨by rw [e]; linarith, by rw [e]; linarith⟩,
          p, hp, rfl⟩)
  obtain ⟨B, b1, b2, b3⟩ := h
  have hcart := RiskLe.cart (A := fun _ => menuRule S w) ⟨B, b1, b2, b3⟩
  refine ⟨B, b1, b2, b3.mono fun Y h l r P hR hP => ?_⟩
  rcases hP with ⟨s, hs, T, hT, hP⟩ | ⟨s, hs, hP⟩
  · have self : treeLoss f l T r ≤ B Y :=
      h l r T hR ⟨T, s, hs, hT.legal, hT.full, .refl T, le_rfl⟩
    rcases hP with rfl | hP | hP
    · exact self
    · exact h l r P hR ⟨T, s, hs, hT.legal, hT.full, hP.near⟩
    · exact (hP.2 T (.refl T)).trans self
  · obtain ⟨G, g1, g2, g3⟩ := hP.1.refine hw fun _ _ _ h => h.2.1
    exact h l r P hR ⟨G, s, hs, g2, g3, g1, hP.2 G g2⟩

end GrownTree
