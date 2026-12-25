module

public import TameBins.SparseDetAlign
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: matching

Lemmas D7 and D8 of `oracle/notes/sparse-lean.md`. Every bin is found by its last point. At a point
of a calm block the near fit and the greedy rule have the same bin (`Ctx.agree`), and
`sum_abs_sub_le` counts the other points.
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Det
open OracleCount (Bins LineFit IsKnot)
open TameBins.Greedy (IsBin count)

/-! ### Counting -/

/-- Two rules give each point at most one number, and the same one outside of `S`. Then the numbers
of points with the number `k` differ by at most twice the number of points in `S`, summed over
`k`. -/
theorem sum_abs_sub_le {Ξ S : Set ℝ} (hΞ : Ξ.Finite) {A G : ℕ → ℝ → Prop} {N : ℕ}
    (hA : ∀ k ξ, A k ξ → ξ ∈ Ξ ∧ k ≤ N) (hG : ∀ k ξ, G k ξ → ξ ∈ Ξ ∧ k ≤ N)
    (hA' : ∀ k m ξ, A k ξ → A m ξ → k = m) (hG' : ∀ k m ξ, G k ξ → G m ξ → k = m)
    (hAG : ∀ ξ ∈ Ξ, ξ ∉ S → ∀ k, A k ξ ↔ G k ξ) :
    ∑' k, |({ξ | A (k + 1) ξ}.ncard : ℝ) - {ξ | G (k + 1) ξ}.ncard| ≤ 2 * num Ξ S := by
  classical
  have cnt : ∀ Q : ℝ → Prop, (∀ ξ, Q ξ → ξ ∈ Ξ) →
      ({ξ | Q ξ}.ncard : ℝ) = ∑ ξ ∈ hΞ.toFinset, if Q ξ then 1 else 0 := fun Q hQ => by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    congr 2; ext ξ
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun h => ⟨hQ ξ h, h⟩, fun h => h.2⟩
  have one : ∀ Q : ℕ → ℝ → Prop, (∀ k m ξ, Q k ξ → Q m ξ → k = m) → ∀ ξ,
      ∑ k ∈ Finset.range N, (if Q (k + 1) ξ then (1 : ℝ) else 0) ≤ 1 := fun Q hQ ξ => by
    rw [Finset.sum_boole]
    have : (Finset.filter (fun k => Q (k + 1) ξ) (Finset.range N)).card ≤ 1 :=
      Finset.card_le_one.2 fun k hk m hm => by
        have := hQ _ _ ξ (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hm).2
        omega
    exact_mod_cast this
  rw [tsum_eq_sum (s := Finset.range N)]
  · calc ∑ k ∈ Finset.range N, |({ξ | A (k + 1) ξ}.ncard : ℝ) - {ξ | G (k + 1) ξ}.ncard|
        ≤ ∑ k ∈ Finset.range N, ∑ ξ ∈ hΞ.toFinset,
          |(if A (k + 1) ξ then (1 : ℝ) else 0) - if G (k + 1) ξ then 1 else 0| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [cnt _ fun ξ h => (hA _ ξ h).1, cnt _ fun ξ h => (hG _ ξ h).1,
            ← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ξ ∈ hΞ.toFinset, ∑ k ∈ Finset.range N,
          |(if A (k + 1) ξ then (1 : ℝ) else 0) - if G (k + 1) ξ then 1 else 0| :=
          Finset.sum_comm
      _ ≤ ∑ ξ ∈ hΞ.toFinset, 2 * (if ξ ∈ S then 1 else 0) := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          by_cases hS : ξ ∈ S
          · rw [ite_eq_left hS]
            refine (Finset.sum_le_sum fun k _ => abs_sub _ _).trans ?_
            rw [Finset.sum_add_distrib]
            have h1 : ∀ Q : Prop, |if Q then (1 : ℝ) else 0| = if Q then 1 else 0 := fun Q => by
              split_ifs <;> simp
            simp only [h1]
            linarith [one A hA' ξ, one G hG' ξ]
          · rw [ite_eq_right hS, mul_zero]
            refine (Finset.sum_eq_zero fun k _ => ?_).le
            simp [hAG ξ ((Finite.mem_toFinset _).1 hξ) hS]
      _ = 2 * num Ξ S := by
          rw [← Finset.mul_sum, Finset.sum_boole, num, ← ncard_coe_finset]
          congr 3; ext ξ; simp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have h1 : {ξ | A (k + 1) ξ} = ∅ := by
      ext ξ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; have := (hA _ ξ h).2; omega
    have h2 : {ξ | G (k + 1) ξ} = ∅ := by
      ext ξ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; have := (hG _ ξ h).2; omega
    simp [h1, h2]

/-! ### Bins and their last points -/

variable {n : ℕ} {V : ℝ → ℝ} {D : Set ℝ} {X : Fin n → ℝ} {P : Bins} {Ξ : Set ℝ}
  {δ z r₀ Y ε : ℝ} {B M T K j c k m : ℕ} {μ₀ ν μ q : ℝ} {a s t θ x τ τ' ξ : ℝ}

/-- `ξ` is the place of the last observation in a bin of `P` with `k` observations. -/
def FitAt (V : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (Ξ : Set ℝ) (k : ℕ) (ξ : ℝ) : Prop :=
  ξ ∈ Ξ ∧ ∃ e ∈ P, obs X e.1 e.2 = k ∧
    ∃ i, X i ∈ Ico e.1 e.2 ∧ V (X i) = ξ ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i

theorem same_bin (h : LineFit X P) {e d : ℝ × ℝ} (he : e ∈ P) (hd : d ∈ P) (h1 : x ∈ Ico e.1 e.2)
    (h2 : x ∈ Ico d.1 d.2) : e = d := by
  rcases h.sep e he d hd with h3 | h3 | h3
  · exact h3
  · exact absurd (h1.2.trans_le h3) h2.1.not_gt
  · exact absurd (h2.2.trans_le h3) h1.1.not_gt

theorem GreedyAt.unique {u : ℝ} (h : GreedyAt Ξ 0 u k ξ) (hs : Reach Ξ s) (hb : IsBin Ξ s t c)
    (h1 : s < ξ) (h2 : ξ ≤ t) : k = c ∧ LastPt Ξ s t ξ := by
  obtain ⟨p, t', hp, g1, -, g2⟩ := h
  rcases lt_trichotomy p s with h3 | h3 | h3
  · linarith [Reach.next hp hs h3 g1, g2.2.2.1]
  · subst h3
    obtain ⟨rfl, rfl⟩ := g1.unique hb
    exact ⟨rfl, g2⟩
  · linarith [hs.next hp h3 hb, g2.2.1]

theorem GreedyAt.functional {u v : ℝ} (h : GreedyAt Ξ 0 u k ξ) (h' : GreedyAt Ξ 0 v m ξ) :
    k = m := by
  obtain ⟨p, t', hp, g1, -, g2⟩ := h'
  exact (h.unique hp g1 g2.2.1 g2.2.2.1).1

namespace Ctx

variable (h : Ctx V D X P Ξ δ z r₀ Y ε B M T K μ₀ ν μ q)
include h

theorem fitAt_functional (h1 : FitAt V X P Ξ k ξ) (h2 : FitAt V X P Ξ m ξ) : k = m := by
  obtain ⟨hξ, e, he, rfl, i, hi, hi2, -⟩ := h1
  obtain ⟨-, d, hd, rfl, i', hi', hi2', -⟩ := h2
  obtain ⟨-, -, h3, h4⟩ := h.mem_iff.1 hξ
  have h5 : X i = X i' := h.chart.inj (hi2 ▸ h3) (hi2 ▸ h4) (hi2.trans hi2'.symm)
  rw [← h5] at hi'
  rw [same_bin h.near.fit he hd hi hi']

/-- **Lemma D7.** Between the common knots of two good blocks each point is in a greedy bin that has
the observations of a bin of the near fit. -/
theorem walk (hG : Good Ξ B M T K μ₀ j) (hG' : Good Ξ B M T K μ₀ (j + 1)) (hτΞ : τ ∈ Ξ)
    (hτj : (j * T : ℝ) + 4 ≤ τ) (hτ' : τ' < (j + 1 : ℕ) * T + T / 2) (hr : Reach Ξ τ)
    (hr' : Reach Ξ τ') (hj : ε * Y ≤ j * T) (hjT : (j * T : ℝ) + 2 * T ≤ (1 - ε) * Y)
    (hA : Aligned V D X P r₀ Y τ (2 * ν) a) (hξ : ξ ∈ Ξ) (h1 : τ < ξ) (h2 : ξ ≤ τ') :
    ∃ s t c l r, Reach Ξ s ∧ IsBin Ξ s t c ∧ s < ξ ∧ ξ ≤ t ∧ t ≤ τ' ∧ (l, r) ∈ P ∧
      ∀ i, X i ∈ Ico l r ↔ V (X i) ∈ Ioc s t := by
  have hν := h.nu_pos
  have hΞ := h.finite
  push_cast at hτ'
  have key : ∀ (N : ℕ) (s θ a : ℝ), Reach Ξ s → τ ≤ s → s < ξ → 0 ≤ θ →
      Aligned V D X P r₀ Y s θ a → num Ξ (Ioc s ξ) ≤ N → θ + 2 * ν * N + ν ≤ μ₀ →
      ∃ s t c l r, Reach Ξ s ∧ IsBin Ξ s t c ∧ s < ξ ∧ ξ ≤ t ∧ t ≤ τ' ∧ (l, r) ∈ P ∧
        ∀ i, X i ∈ Ico l r ↔ V (X i) ∈ Ioc s t := by
    intro N
    induction N with
    | zero =>
      intro s θ a _ _ hsξ _ _ hN _
      have := (num_pos hΞ).2 ⟨ξ, hξ, show ξ ∈ Ioc s ξ from ⟨hsξ, le_rfl⟩⟩
      omega
    | succ N ih =>
      intro s θ a hs hτs hsξ hθ hA hN hθN
      push_cast at hθN
      have h3 : 0 ≤ ν * N := by positivity
      obtain ⟨t, c, hb⟩ := Greedy.exists_isBin hΞ ⟨ξ, hξ, hsξ⟩
      obtain ⟨l, r, hF, hA'⟩ := h.align_step hG hG' hτΞ hτj (by push_cast; exact hτ') hr hr' hj hjT hs
        hτs (hsξ.trans_le h2) hb hθ (by linarith) hA
      rcases le_or_gt ξ t with h4 | h4
      · refine ⟨s, t, c, l, r, hs, hb, hsξ, h4, hs.next hr' (hsξ.trans_le h2) hb, hF.mem,
          fun i => ⟨fun hi => ⟨?_, (hA'.iff i).1 hi.2⟩, fun hi => ⟨?_, (hA'.iff i).2 hi.2⟩⟩⟩
        · exact not_le.1 fun h5 => ((hA.iff i).2 h5).not_ge (hF.le.trans hi.1)
        · exact hF.empty i (not_lt.1 fun h5 => ((hA.iff i).1 h5).not_gt hi.1)
      · obtain ⟨η, h5, h6, h7⟩ := (count_pos hΞ).1 hb.fits.1
        have h8 : num Ξ (Ioc t ξ) < num Ξ (Ioc s ξ) := num_lt hΞ
          (fun y _ hy => ⟨hb.lt.trans hy.1, hy.2⟩) h5 (fun h => h.1.not_ge h7) ⟨h6, h7.trans h4.le⟩
        exact ih t (θ + 2 * ν) r (hs.step hb) (hτs.trans hb.lt.le) h4 (by linarith) hA' (by omega)
          (by linarith)
  have hT : (0 : ℝ) ≤ T := T.cast_nonneg
  have h3 : num Ξ (Ioc τ ξ) ≤ num Ξ (Icc (j * T) (j * T + 2 * T)) :=
    num_mono hΞ fun y _ hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h4 := hG.few (2 * T) (by positivity)
  have h5 : num Ξ (Ioc τ ξ) ≤ K + 4 * T := by
    have : (num Ξ (Ioc τ ξ) : ℝ) ≤ (K + 4 * T : ℕ) := by
      push_cast; linarith [(Nat.cast_le (α := ℝ)).2 h3]
    exact_mod_cast this
  refine key (K + 4 * T) τ (2 * ν) a hr le_rfl h1 (by linarith) hA h5 ?_
  have := h.nu
  push_cast; linarith

/-- At such a point both rules have the same bin. -/
theorem agree_of {l r u : ℝ} (hs : Reach Ξ s) (hb : IsBin Ξ s t c) (h1 : s < ξ) (h2 : ξ ≤ t)
    (htu : t ≤ u) (huY : u < Y) (hlr : (l, r) ∈ P) (hξ : ξ ∈ Ξ)
    (hi : ∀ i, X i ∈ Ico l r ↔ V (X i) ∈ Ioc s t) :
    FitAt V X P Ξ k ξ ↔ GreedyAt Ξ 0 u k ξ := by
  have hs0 : 0 ≤ s := hs.elim fun _ h => h.le
  have hc : obs X l r = c := (h.obs_count hs0 (htu.trans_lt huY) hi).trans hb.count_eq
  constructor
  · rintro ⟨-, e, he, h3, i, h4, h5, h6⟩
    have h7 : X i ∈ Ico l r := (hi i).2 (h5 ▸ ⟨h1, h2⟩)
    obtain rfl := same_bin h.near.fit he hlr h4 h7
    refine ⟨s, t, hs, (hc.symm.trans h3) ▸ hb, htu, hξ, h1, h2, fun η h8 h9 => ?_⟩
    rcases le_or_gt η s with h10 | h10
    · exact h10.trans h1.le
    · obtain ⟨m, rfl, -⟩ := h.mem_iff.1 h8
      exact h5 ▸ h.chart.mono (h6 m ((hi m).2 ⟨h10, h9⟩))
  · intro hg
    obtain ⟨rfl, h3⟩ := hg.unique hs hb h1 h2
    obtain ⟨i, h4, h5, h6⟩ := h.mem_iff.1 hξ
    refine ⟨hξ, _, hlr, hc, i, (hi i).2 (h4 ▸ ⟨h1, h2⟩), h4, fun m hm => ?_⟩
    have h7 := (hi m).1 hm
    by_contra! h8
    have h9 := h.chart.lt (by linarith [h7.1]) (by linarith [h7.2]) h8
    have h10 := h3.2.2.2 _ (h.mem (by linarith [h7.1]) (by linarith [h7.2])) h7.2
    linarith

/-- **Lemma D8**, the main part: at a point of a calm block the near fit and the greedy rule have
the same bin. -/
theorem agree (hj : Calm Ξ ε Y B M T K μ₀ j) (hξ : ξ ∈ Ξ)
    (h1 : ξ ∈ Ico ((j + 1) * T : ℝ) ((j + 2) * T)) (k : ℕ) :
    FitAt V X P Ξ k ξ ↔ GreedyAt Ξ 0 ((1 - ε) * Y) k ξ := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hG₀, hG₁, hG₂⟩ := hj
  have hΞ := h.finite
  have hY := h.start
  have hT : (0 : ℝ) ≤ T := T.cast_nonneg
  have hB : (3 : ℝ) ≤ B := by exact_mod_cast h.guard
  have hj0 : (0 : ℝ) ≤ j * T := by positivity
  obtain ⟨x₀, τ₀, s0, x01, x02, t0⟩ := exists_site hΞ h.block hG₀
  obtain ⟨x₁, τ₁, s1, x11, x12, t1⟩ := exists_site hΞ h.block hG₁
  obtain ⟨x₂, τ₂, s2, x21, x22, t2⟩ := exists_site hΞ h.block hG₂
  have r0 := s0.reach hΞ (by linarith)
  have r1 := s1.reach hΞ (by push_cast at x11; linarith)
  have r2 := s2.reach hΞ (by push_cast at x21; linarith)
  have f0 := s0.far
  have f1 := s1.far
  have f2 := s2.far
  have hfin : ∀ τ', τ' ≤ (1 - ε) * Y → (∃ s t c l r, Reach Ξ s ∧ IsBin Ξ s t c ∧ s < ξ ∧ ξ ≤ t ∧
      t ≤ τ' ∧ (l, r) ∈ P ∧ ∀ i, X i ∈ Ico l r ↔ V (X i) ∈ Ioc s t) →
      (FitAt V X P Ξ k ξ ↔ GreedyAt Ξ 0 ((1 - ε) * Y) k ξ) := by
    rintro τ' h2 ⟨s, t, c, l, r, h3, h4, h5, h6, h7, h8, h9⟩
    exact h.agree_of h3 h4 h5 h6 (h7.trans h2) (by linarith) h8 hξ h9
  rcases le_or_gt ξ τ₁ with h2 | h2
  · obtain ⟨a, hA⟩ := h.align_start hG₀ s0 x01 x02 t0 a1 (by linarith)
    refine hfin τ₁ ?_ (h.walk hG₀ hG₁ s0.mem (by linarith) t1 r0 r1 a1 (by linarith) hA hξ
      (by linarith [h1.1]) h2)
    push_cast at t1; linarith
  · obtain ⟨a, hA⟩ := h.align_start hG₁ s1 x11 x12 t1 b1 (by push_cast at b2 ⊢; linarith)
    refine hfin τ₂ ?_ (h.walk hG₁ hG₂ s1.mem (by linarith) t2 r1 r2 b1
      (by push_cast at b2 ⊢; linarith) hA hξ h2 ?_)
    · push_cast at t2 b2; linarith
    · push_cast at x21; linarith [h1.2]

end Ctx

end TameBins.Sparse.Det
