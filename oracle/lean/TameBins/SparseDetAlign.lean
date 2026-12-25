module

public import TameBins.SparseDetRules
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: common knots

Lemmas D5 and D6 of `oracle/notes/sparse-lean.md`. In a good block a near fit has a knot at the end
of the gap (`Ctx.align_start`), and from there each bin of the near fit has the observations of the
greedy bin (`Ctx.align_step`).
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Det
open OracleCount (Bins LineFit IsKnot insideBins)
open TameBins.Greedy (IsBin count)

variable {n : ℕ} {V : ℝ → ℝ} {D : Set ℝ} {X : Fin n → ℝ} {P : Bins} {Ξ : Set ℝ}
  {δ z r₀ Y ε : ℝ} {B M T K j c : ℕ} {μ₀ ν μ q : ℝ} {a s t θ x τ τ' : ℝ}

/-- `P` has the knot `a` within `θ` of the place `s`, and the observations before `a` are those up
to `s`. -/
structure Aligned (V : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (P : Bins) (r₀ Y s θ a : ℝ) : Prop where
  knot : IsKnot P a
  dom : a ∈ D
  gt : r₀ < a
  lt : V a < Y
  close : |V a - s| ≤ θ
  iff : ∀ i, X i < a ↔ V (X i) ≤ s

/-- A good block has a long gap in its first half. -/
theorem exists_site (hΞ : Ξ.Finite) (hT : 4 * ((B + 3) * M) ≤ T) (h : Good Ξ B M T K μ₀ j) :
    ∃ x τ, Site Ξ B x τ ∧ (j * T : ℝ) ≤ x ∧ x + (B + 3) ≤ j * T + T / 4 ∧ τ < j * T + T / 2 := by
  obtain ⟨i, hi, h1, h2⟩ := h.gap
  set x : ℝ := j * T + i * (B + 3) with hx
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  have h3 : ((i + 1 : ℕ) : ℝ) * (B + 3) ≤ T / 4 := by
    have k1 : 4 * ((i + 1) * (B + 3)) ≤ T := by
      refine le_trans ?_ hT
      rw [mul_comm (i + 1)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)
    have k2 : (4 * ((i + 1 : ℕ) * (B + 3)) : ℝ) ≤ T := by exact_mod_cast k1
    linarith
  push_cast at h3
  have h4 : x + (B + 3) ≤ j * T + T / 4 := by rw [hx]; linarith
  obtain ⟨ξ₀, h5, h6⟩ := (num_pos hΞ).1 h.some₁
  obtain ⟨τ, hτ, hmin⟩ := exists_min_image (Ξ ∩ Ioi x) id (hΞ.subset inter_subset_left)
    ⟨ξ₀, h5, by have := h6.1; exact mem_Ioi.2 (by linarith)⟩
  refine ⟨x, τ, ⟨hτ.1, not_lt.1 fun h7 => ?_, fun ξ hξ h7 => hmin ξ ⟨hξ, h7⟩, h2⟩, ?_, h4,
    (hmin ξ₀ ⟨h5, mem_Ioi.2 (by linarith [h6.1])⟩).trans_lt h6.2⟩
  · have := (num_pos hΞ).2 ⟨τ, hτ.1, show τ ∈ Ioo x (x + (B + 3)) from ⟨hτ.2, h7⟩⟩
    omega
  · rw [hx]; have : (0 : ℝ) ≤ i * (B + 3) := by positivity
    linarith

namespace Ctx

variable (h : Ctx V D X P Ξ δ z r₀ Y ε B M T K μ₀ ν μ q)
include h

theorem pos_of_gt {x : ℝ} (hx : r₀ < x) : 0 < V x := by
  have h1 := h.chart.strict r₀ x le_rfl hx (by rw [h.chart.zero]; exact h.Y_pos)
  rwa [h.chart.zero] at h1

/-- **Lemma D5(1).** A near fit has a knot at the end of the gap of a good block. -/
theorem align_start (hG : Good Ξ B M T K μ₀ j) (hS : Site Ξ B x τ) (hx : (j * T : ℝ) ≤ x)
    (hxT : x + (B + 3) ≤ j * T + T / 4) (hτ : τ < j * T + T / 2) (hj : ε * Y ≤ j * T)
    (hjT : (j * T : ℝ) + 2 * T ≤ (1 - ε) * Y) : ∃ a, Aligned V D X P r₀ Y τ (2 * ν) a := by
  have hY := h.start
  have hν := h.nu_pos
  have hμ := h.mu_pos
  obtain ⟨s1, s2, s3, s4⟩ := h.small
  have hμ₀ := h.apart
  have hB : (3 : ℝ) ≤ B := by exact_mod_cast h.guard
  have hV := h.chart.mono
  have hf := hS.far
  have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have hn := h.chart.left
  -- the knot before the gap
  obtain ⟨p, hp⟩ := h.chart.onto x (by linarith) (by linarith)
  have hrp : r₀ < p := h.chart.lt_place (by linarith)
  have hpD : p ∈ D := h.chart.dom p hrp (by linarith)
  have stepA : ∃ a, IsKnot P a ∧ a ∈ D ∧ r₀ ≤ a ∧ a ≤ p ∧
      ∀ l r, (l, r) ∈ P → a ≤ l → p < r := by
    by_cases hk : IsKnot P p
    · exact ⟨p, hk, hpD, hrp.le, le_rfl, fun l r hlr hl => hl.trans_lt (h.near.fit.proper _ hlr)⟩
    · unfold IsKnot at hk
      push Not at hk
      obtain ⟨e, he, h1, h2⟩ := hk
      refine ⟨e.1, (h.near.fit.isKnot he).1, (h.near.dom e he).1, not_lt.1 fun h3 => ?_, h1.le,
        fun l r hlr hl => ?_⟩
      · have h4 := h.cross e.1 e.2 he h3
        linarith [hV h2.le]
      · have h3 := h.near.fit.proper _ hlr
        dsimp only at h3
        rcases h.near.fit.sep e he _ hlr with h4 | h4 | h4
        · rw [h4] at h2; exact h2
        · dsimp only at h4; linarith
        · dsimp only at h4; linarith
  obtain ⟨a, hka, haD, hra, hap, hbin⟩ := stepA
  have hVa : V a ≤ x := hp ▸ hV hap
  have hVa0 : 0 ≤ V a := h.chart.nonneg hra
  obtain ⟨w, hw⟩ := h.chart.onto (x + B) (by linarith) (by linarith)
  have hpw : p < w := h.chart.lt_of_lt (by linarith)
  -- a knot in the gap
  have stepB : ∃ a', IsKnot P a' ∧ a' ∈ D ∧ r₀ ≤ a' ∧ V a' ≤ x + B + ν ∧
      ∀ i, a' ≤ X i → τ ≤ V (X i) ∨ Y ≤ V (X i) := by
    rcases Nat.eq_zero_or_pos (obs X a w) with h0 | h0
    · refine ⟨a, hka, haD, hra, by linarith, fun i hi => ?_⟩
      by_contra! h1
      have h2 : ¬X i < w := fun h2 => by
        have := obs_pos.2 ⟨i, hi, h2⟩
        omega
      have h3 := hV (not_lt.1 h2)
      exact (hS.empty _ (h.mem (by linarith) h1.2) (by linarith)).not_gt h1.1
    · obtain ⟨i, hi⟩ := obs_pos.1 h0
      obtain ⟨l, r, hF⟩ := exists_first h.near.fit hka hi.1
      have hc : obs X a w ≤ num Ξ (Icc (V a) x ∩ Ioi 0) + 1 := by
        refine h.obs_le_succ (fun y hy => ⟨hy.2, hy.1.2.trans_lt (by linarith)⟩) fun i hi => ?_
        rcases (hra.trans hi.1).eq_or_lt with h1 | h1
        · exact .inl h1.symm
        · right
          have h2 := h.place_Ico (by linarith) (by linarith) hi
          have h3 := h.pos_of_gt h1
          refine ⟨⟨h2.1, not_lt.1 fun h4 => ?_⟩, h3⟩
          linarith [hS.empty _ (h.mem h3 (by linarith [h2.2])) h4, h2.2]
      have hc2 : num Ξ (Icc (V a) x ∩ Ioi 0) ≤ num Ξ (Icc (V a) x) :=
        num_mono h.finite fun _ _ h => h.1
      have hc3 := hS.guard (V a) hVa0 hVa
      have hc4 : (obs X a w : ℝ) ≤ num Ξ (Icc (V a) x) + 1 := by exact_mod_cast hc.trans (by omega)
      have h5 : V r < V w + ν := h.end_late hG.few hj hjT hka haD hra (hap.trans_lt hpw)
        (by linarith) (by linarith) hF h0 (by
          have : μ * (1 + (V w - V a)) ≤ 1 / 4 * (1 + (V w - V a)) :=
            mul_le_mul_of_nonneg_right s3 (by linarith)
          linarith)
      have hpr := hbin l r hF.mem hF.le
      refine ⟨r, (h.near.fit.isKnot hF.mem).2, (h.near.dom _ hF.mem).2, hrp.le.trans hpr.le,
        by linarith, fun i hi => ?_⟩
      by_contra! h1
      have h2 := h.chart.strict p (X i) hrp.le (hpr.trans_le hi) (by linarith)
      exact (hS.empty _ (h.mem (by linarith) h1.2) (by linarith)).not_gt h1.1
  obtain ⟨a', hka', haD', hra', hVa', hafter⟩ := stepB
  -- the bin with the observation at `τ`
  obtain ⟨k, hk, -, hτY⟩ := h.mem_iff.1 hS.mem
  have hgap : ∀ ξ ∈ Ξ, τ < ξ → τ + μ₀ < ξ := fun ξ hξ h1 => by
    by_contra! h2
    have h3 := hG.apart ξ ⟨hξ, by linarith, by linarith⟩ τ ⟨hS.mem, by linarith, by linarith⟩
      h1.ne' 0
    rw [Int.cast_zero, zero_div, sub_zero, abs_of_pos (by linarith)] at h3
    linarith
  obtain ⟨w', hw'⟩ := h.chart.onto (τ + ν) (by linarith) (by linarith)
  have haw' : a' < w' := h.chart.lt_of_lt (by linarith)
  have hak : a' ≤ X k := by
    by_contra! h1
    linarith [hV h1.le]
  have hkw : X k < w' := h.chart.lt_of_lt (by linarith)
  have hone : obs X a' w' = 1 := by
    rw [← num_single hS.mem]
    refine h.obs_num (by rintro _ rfl; exact ⟨by linarith, by linarith⟩) fun i =>
      ⟨fun hi => ?_, fun hi => ?_⟩
    · have h2 := h.place_Ico (by linarith) (by linarith) hi
      have h3 : τ ≤ V (X i) := (hafter i hi.1).elim id fun h => by linarith [h2.2]
      by_contra h4
      have h5 := hgap _ (h.mem (by linarith) (by linarith [h2.2]))
        (lt_of_le_of_ne h3 fun h => h4 h.symm)
      linarith [h2.2]
    · have : X k = X i := h.chart.inj (by linarith) (by linarith) (hk.trans hi.symm)
      rw [← this]; exact ⟨hak, hkw⟩
  obtain ⟨l, r, hF⟩ := exists_first h.near.fit hka' hak
  have h5 : V r < V w' + ν := h.end_late hG.few hj hjT hka' haD' hra' haw' (by linarith)
    (by linarith) hF hone.ge (by
      have : μ * (1 + (V w' - V a')) ≤ 1 / 4 * (1 + (V w' - V a')) :=
        mul_le_mul_of_nonneg_right s3 (by linarith)
      rw [hone]; push_cast; linarith)
  have hkr : X k < r := by
    obtain ⟨m, hm⟩ := obs_pos.1 hF.pos
    refine lt_of_le_of_lt (not_lt.1 fun h6 => ?_) hm.2
    have h7 := h.chart.lt (by linarith) (by linarith) h6
    rcases hafter m (hF.le.trans hm.1) with h8 | h8 <;> linarith
  have hrr : r₀ < r := (hra'.trans hak).trans_lt hkr
  have hVr : V (X k) < V r := h.chart.strict _ _ (hra'.trans hak) hkr (by linarith)
  refine ⟨r, (h.near.fit.isKnot hF.mem).2, (h.near.dom _ hF.mem).2, hrr, by linarith,
    abs_le.2 ⟨by linarith, by linarith⟩, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have h6 := h.chart.lt (by linarith) (by linarith) hi
    by_contra! h7
    linarith [hgap _ (h.mem (by linarith) (by linarith)) h7]
  · refine lt_of_le_of_lt (not_lt.1 fun h6 => ?_) hkr
    linarith [h.chart.strict _ _ (hra'.trans hak) h6 (by linarith)]

/-- The number of observations between two knots is the number of points. -/
theorem obs_count {w : ℝ} (hs : 0 ≤ s) (htY : t < Y)
    (h1 : ∀ i, X i ∈ Ico a w ↔ V (X i) ∈ Ioc s t) : obs X a w = count Ξ s t :=
  h.obs_num (fun _ hy => ⟨hs.trans_lt hy.1, hy.2.trans_lt htY⟩) h1

/-- **Lemma D6.** The next bin of the near fit has the observations of the next greedy bin. -/
theorem align_step (hG : Good Ξ B M T K μ₀ j) (hG' : Good Ξ B M T K μ₀ (j + 1)) (hτΞ : τ ∈ Ξ)
    (hτj : (j * T : ℝ) + 4 ≤ τ) (hτ' : τ' < (j + 1 : ℕ) * T + T / 2) (hr : Reach Ξ τ)
    (hr' : Reach Ξ τ') (hj : ε * Y ≤ j * T) (hjT : (j * T : ℝ) + 2 * T ≤ (1 - ε) * Y)
    (hs : Reach Ξ s) (hτs : τ ≤ s) (hsτ' : s < τ') (hb : IsBin Ξ s t c) (hθ : 0 ≤ θ)
    (hθμ : θ + 3 * ν ≤ μ₀) (hA : Aligned V D X P r₀ Y s θ a) :
    ∃ l r, First X P a l r ∧ Aligned V D X P r₀ Y t (θ + 2 * ν) r := by
  have hY := h.start
  have hν := h.nu_pos
  have hμ := h.mu_pos
  have hμ₀ := h.apart
  have hV := h.chart.mono
  have hΞ := h.finite
  have hst := hb.lt
  have htτ' : t ≤ τ' := hs.next hr' hsτ' hb
  push_cast at hτ'
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA.close
  -- a point after `τ'`
  obtain ⟨ξ₂, hξ₂, h2, h3⟩ := (num_pos hΞ).1 hG'.some₂
  push_cast at h2 h3
  -- (a) differences
  obtain ⟨ξ₁, hξ₁, h4, h5, m, h6⟩ := hr.elim fun _ h1 => hs.elim fun _ h2 =>
    (bins_between h1 h2 hτs).elim fun _ h3 =>
      bins_half hΞ h3 ⟨τ, hτΞ, le_rfl, le_rfl, 0, by simp⟩
  have diff : ∀ ξ ∈ Ξ, s < ξ → ξ ≤ j * T + 2 * T → ∀ k : ℕ, μ₀ < |ξ - (s + k / 2)| := by
    intro ξ hξ h7 h8 k
    have h9 := hG.apart ξ ⟨hξ, by linarith, h8⟩ ξ₁ ⟨hξ₁, by linarith, by linarith⟩
      (h5.trans_lt h7).ne' (m + k)
    have e : ξ - ξ₁ - ((m + k : ℤ) : ℝ) / 2 = ξ - (s + k / 2) := by rw [h6]; push_cast; ring
    rwa [e] at h9
  have hgap : ∀ ξ ∈ Ξ, t < ξ → t + μ₀ < ξ := fun ξ hξ h7 => by
    by_contra! h8
    rcases isBin_end hΞ hb with h9 | h9
    · have h10 := diff ξ hξ (hst.trans h7) (by linarith) c
      rw [← h9, abs_of_pos (by linarith)] at h10
      linarith
    · have h10 := hG.apart ξ ⟨hξ, by linarith, by linarith⟩ t ⟨h9, by linarith, by linarith⟩
        h7.ne' 0
      rw [Int.cast_zero, zero_div, sub_zero, abs_of_pos (by linarith)] at h10
      linarith
  have hξ₂t : t + μ₀ < ξ₂ := hgap ξ₂ hξ₂ (by linarith)
  -- (b) not late
  obtain ⟨w, hw⟩ := h.chart.onto (t + θ + ν) (by linarith) (by linarith)
  have hmem : ∀ i, X i ∈ Ico a w ↔ V (X i) ∈ Ioc s t := by
    refine fun i => ⟨fun hi => ?_, fun hi => ⟨?_, h.chart.lt_of_lt (by linarith [hi.2])⟩⟩
    · have h7 : s < V (X i) := not_le.1 fun h7 => ((hA.iff i).2 h7).not_ge hi.1
      have h8 := h.chart.lt (by linarith) (by linarith) hi.2
      refine ⟨h7, not_lt.1 fun h9 => ?_⟩
      linarith [hgap _ (h.mem (by linarith) (by linarith)) h9]
    · exact not_lt.1 fun h7 => ((hA.iff i).1 h7).not_gt hi.1
  have hcw : obs X a w = c := (h.obs_count (by linarith) (by linarith) hmem).trans hb.count_eq
  have haw : a < w := h.chart.lt_of_lt (by linarith)
  have hhalf := hb.half_le
  obtain ⟨i₀, hi₀⟩ := obs_pos.1 (hcw ▸ hb.pos)
  obtain ⟨l, r, hF⟩ := exists_first h.near.fit hA.knot hi₀.1
  have hVr : V r < V w + ν := by
    refine h.end_late hG.few hj hjT hA.knot hA.dom hA.gt.le haw (by linarith) (by linarith) hF
      (hcw ▸ hb.pos) ?_
    have h7 : μ * (1 + (V w - V a)) ≤ μ * (2 * T + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ.le
    have h8 : μ * (2 * T + 2) = 2 * ν := by rw [← h.mu]; ring
    rw [hcw]; linarith
  -- (c) not early
  have hal := hV hF.le
  have hpr : V l ≤ V r := hV hF.lt.le
  have hE := h.end_early hG.few hj hjT hF.mem (by linarith) hF.pos hξ₂ (by linarith) (by linarith)
  have hsub : ∀ i, X i < r → V (X i) ≤ t := fun i hi => by
    have h7 := h.chart.lt (by linarith) (by linarith) hi
    by_contra! h8
    linarith [hgap _ (h.mem (by linarith) (by linarith)) h8]
  have hrw : ∀ i, X i ∈ Ico a r → X i ∈ Ico a w := fun i hi =>
    ⟨hi.1, h.chart.lt_of_lt (by linarith [hsub i hi.2])⟩
  have hcr : obs X a r ≤ c := hcw ▸ obs_mono hrw
  rw [← hF.obs_eq] at hE
  have hpos : 1 ≤ obs X a r := by rw [hF.obs_eq]; exact hF.pos
  have hceq : obs X a r = c := by
    by_contra hne
    have h7 := isBin_inner hΞ hb hpos (lt_of_le_of_ne hcr hne)
    have h8 : num Ξ (Ioc s (s + (obs X a r : ℝ) / 2)) ≤ obs X a r := by
      have hlt : (obs X a r : ℝ) < c := by exact_mod_cast lt_of_le_of_ne hcr hne
      refine h.num_le_obs (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        fun i h9 => ⟨?_, ?_⟩
      · exact not_lt.1 fun h10 => ((hA.iff i).1 h10).not_gt h9.1
      · have h10 := diff _ (h.mem (by linarith [h9.1]) (by linarith [h9.2])) h9.1
          (by linarith [h9.2]) (obs X a r)
        rw [abs_sub_comm, abs_of_nonneg (by linarith [h9.2])] at h10
        exact h.chart.lt_of_lt (by linarith)
    exact absurd (h7.trans h8) (by omega)
  -- the observations up to `t` are in the bin
  have hsup : ∀ i, V (X i) ≤ t → X i < r := fun i hi => by
    rcases le_or_gt (V (X i)) s with h7 | h7
    · exact ((hA.iff i).2 h7).trans (hF.le.trans_lt hF.lt)
    · have h8 : (Finset.univ.filter fun i => X i ∈ Ico a r) =
          Finset.univ.filter fun i => X i ∈ Ico a w := by
        refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (hcw.trans hceq.symm).le
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hrw i (Finset.mem_filter.1 hi).2⟩
      have h9 : i ∈ Finset.univ.filter fun i => X i ∈ Ico a w :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem i).2 ⟨h7, hi⟩⟩
      rw [← h8] at h9
      exact (Finset.mem_filter.1 h9).2.2
  -- (d) place
  have hlow : t - (θ + 2 * ν) ≤ V r := by
    rcases isBin_end hΞ hb with h7 | h7
    · rw [hceq] at hE; linarith
    · obtain ⟨i, hi, -⟩ := h.mem_iff.1 h7
      linarith [hV (hsup i hi.le).le]
  refine ⟨l, r, hF, (h.near.fit.isKnot hF.mem).2, (h.near.dom _ hF.mem).2,
    hA.gt.trans_le (hF.le.trans hF.lt.le), by linarith, abs_le.2 ⟨by linarith, by linarith⟩,
    fun i => ⟨hsub i, hsup i⟩⟩

end Ctx

end TameBins.Sparse.Det
