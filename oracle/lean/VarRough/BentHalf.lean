module

public import VarRough.Bent
import Mathlib.Tactic

/-! # One half of a chain, for a bent function

The lemmas of `CountClt.ForceHalf` with `Bent` in place of `Steep`. Every split and every longer bin
that the proof uses has length at least 1/2 or 1. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open SharpRisk OracleCount.CountClt

/-- One half of a chain. -/
structure BHalf (φ : ℝ → ℝ) (Λ ρ γ : ℝ) (m : ℕ) (t y : ℕ → ℝ) : Prop where
  steep : Bent Λ φ
  small : Small Λ ρ γ
  mono : ∀ i < m, t i < t (i+1)
  good : ∀ i ≤ m, Good (61*Λ^2) (5*Λ^2) ρ γ (t i) (y i)
  inner : ∀ i < m, t i < 1 + ρ
  last : 1 + ρ ≤ t m

variable {φ : ℝ → ℝ} {Λ ρ γ a b z w : ℝ} {m r i j k : ℕ} {t y : ℕ → ℝ}

/-- The last bin contains the stretch beyond 1+ρ. -/
theorem BHalf.bs_last (h : BHalf φ Λ ρ γ m t y) (hi : i < m) : bias φ (1+ρ) (t m) ≤ bs φ t i m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
  rw [← bs_add (Nat.le_of_lt_succ hi) (Nat.le_succ m), bs_one]
  have h1 := bias_part h.steep.cont (h.inner m (by omega)).le h.last le_rfl
  have h2 := bs_nonneg (φ := φ) (i := i) (j := m) h.mono (by omega)
  linarith

theorem BHalf.top (h : BHalf φ Λ ρ γ m t y) : y m ≤ -(t m/4) + γ ∧ -(t m/4) - γ ≤ y m := by
  have h0 := h.small.rho
  have h1 := h.last
  have h2 : |t m| = t m := abs_of_nonneg (by linarith)
  have h3 := (h.good m le_rfl).far (by rwa [h2])
  rw [h2, abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

/-- **Half of the comparator.** The knots are 0, 1+ρ and b, where 1+ρ is dropped if it is close
to b. -/
theorem bhalf_comp (hS : Bent Λ φ) (hs : Small Λ ρ γ) (hb : 1+ρ ≤ b)
    (hz : Good (61*Λ^2) (5*Λ^2) ρ γ b z) (hw : Good (61*Λ^2) (5*Λ^2) ρ γ (1+ρ) w) :
    (γ ≤ b-(1+ρ) → w^2/(1+ρ) + (z-w)^2/(b-(1+ρ)) + cutBias φ ρ b ≤
      b/16 + cutBias φ ρ b + 7*Λ^2*γ) ∧
    (b-(1+ρ) < γ → z^2/b + bias φ 0 b ≤ b/16 + cutBias φ ρ b + 7*Λ^2*γ) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hs.facts
  have hr := hs.rho
  have hg := hs.gam
  have hb0 : 0 < b := by linarith
  have h1 := hz.far (by rwa [abs_of_pos hb0])
  have h2 := hw.far (by rw [abs_of_pos (by linarith)])
  rw [abs_of_pos hb0, abs_le] at h1
  rw [abs_of_pos (show 0 < 1+ρ by linarith), abs_le] at h2
  constructor
  · intro hD
    obtain ⟨D, hDe⟩ : ∃ D, D = b-(1+ρ) := ⟨_, rfl⟩
    rw [← hDe] at hD ⊢
    have hD0 : 0 < D := by linarith
    have e1 : w^2/(1+ρ) ≤ (1+ρ)/16 + γ := by
      rw [div_le_iff₀ (by linarith)]
      have : w^2 ≤ ((1+ρ)/4+γ)^2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith
    have e2 : (z-w)^2/D ≤ D/16 + 5*γ := by
      rw [div_le_iff₀ hD0]
      have : (z-w)^2 ≤ (D/4+2*γ)^2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith
    linarith
  · intro hD
    have e1 : z^2/b ≤ b/16 + γ := by
      rw [div_le_iff₀ hb0]
      have : z^2 ≤ (b/4+γ)^2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith
    have e2 := hS.bias_grow (l := 0) (p := 0) (q := 1+ρ) (r := b) le_rfl (by linarith) hb
      (by linarith)
    have e3 : 0 ≤ bias φ (1+ρ) b := bias_nonneg hb
    have e4 : (b-0)^2 ≤ 2 := by
      have : b ≤ 1.1 := by linarith
      nlinarith
    have e5 : (0 - 0 + (b-(1+ρ))) * (Λ^2*(b-0)^2) ≤ γ*(Λ^2*2) := by
      gcongr; linarith
    unfold cutBias
    linarith

/-- **Without inside knots**: the part of the chain right of the bin that contains 0. -/
theorem BHalf.outer (h : BHalf φ Λ ρ γ m t y) (h0 : 1 ≤ t 0) :
    (t m - t 0)/16 + cutBias φ ρ (t m) - 4*Λ^2*(ρ+γ) ≤
      nz t y 0 m + bs φ t 0 m + bias φ 0 (t 0) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.small.facts
  have hr := h.small.rho
  have hg := h.small.gam
  unfold cutBias
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 := h.steep.bias_split (l := 0) (m := 1+ρ) (r := t 0) (by linarith) h.last
      (by linarith)
    have h2 : 0 ≤ (1+ρ-0)*(t 0-(1+ρ))*(t 0-0)/4 := by
      have := h.last
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (by norm_num)
    simp only [nz, bs, Finset.Ico_self, Finset.sum_empty]
    linarith
  · have h1 := nz_tangent (y := y) h.mono (1/4) (Nat.zero_le m) le_rfl
    have h2 := h.bs_last hm
    have h3 := h.inner 0 hm
    have h4 := (h.good 0 (by omega)).ring (by rwa [abs_of_nonneg (by linarith)])
      (by rw [abs_of_nonneg (by linarith)]; exact h3.le)
    have h5 := h.steep.bias_grow (l := 0) (p := 0) (q := t 0) (r := 1+ρ) le_rfl (by linarith) h3.le
      (by linarith)
    have h6 : (1+ρ-0)^2 ≤ 2 := by nlinarith
    have h7 : (0-0+(1+ρ-t 0))*(Λ^2*(1+ρ-0)^2) ≤ ρ*(Λ^2*2) := by gcongr; linarith
    linarith [h.top.1]

/-- The bias after the last inside knot. If the next knot is the last, a further term is free. -/
theorem BHalf.bias_right (h : BHalf φ Λ ρ γ m t y) (hi : Inside a m r t) :
    cutBias φ ρ (t m) - 2*Λ^2*(a+ρ) ≤ bs φ t r m ∧
    (r+1 = m → a ≤ 1/2 → cutBias φ ρ (t m) - 2*Λ^2*(a+ρ) +
      (1+ρ-max (t r) 0)*(t m-(1+ρ))*(t m-max (t r) 0)/4 ≤ bs φ t r m) := by
  have hr := h.small.rho
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.small.facts
  obtain ⟨p, hp⟩ : ∃ p, p = max (t r) 0 := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ le_max_right _ _
  have p1 : t r ≤ p := hp ▸ le_max_left _ _
  have p2 : p < 1 := hp ▸ max_lt hi.one one_pos
  have p3 : p ≤ a := hp ▸ max_le hi.right hi.nonneg
  have h6 : (1+ρ-0)^2 ≤ 2 := by nlinarith
  have hgrow (c : ℝ) (c1 : 1 ≤ c) (c2 : c ≤ 1+ρ) :
      bias φ 0 (1+ρ) - 2*Λ^2*(a+ρ) ≤ bias φ p c := by
    have h1 := h.steep.bias_grow p0 (show p < c by linarith) c2 (by linarith)
    have h2 : (p-0+(1+ρ-c))*(Λ^2*(1+ρ-0)^2) ≤ (a+ρ)*(Λ^2*2) := by
      gcongr <;> linarith [hi.nonneg]
    linarith
  rw [← hp]
  have hmain : r+1 = m → a ≤ 1/2 → cutBias φ ρ (t m) - 2*Λ^2*(a+ρ) +
      (1+ρ-p)*(t m-(1+ρ))*(t m-p)/4 ≤ bs φ t r m := by
    rintro rfl ha
    rw [bs_one]
    have h1 := bias_part h.steep.cont p1 (by linarith [hi.next]) (le_refl (t (r+1)))
    have h2 := h.steep.bias_split (l := p) (m := 1+ρ) (r := t (r+1)) (by linarith) h.last
      (by linarith [hi.next])
    have h3 := hgrow (1+ρ) (by linarith) le_rfl
    unfold cutBias
    linarith
  refine ⟨?_, hmain⟩
  rcases (Nat.succ_le_of_lt hi.lt).eq_or_lt with he | hlt
  · obtain rfl : r+1 = m := he
    rw [bs_one]
    have h1 := bias_part h.steep.cont p1 (by linarith [hi.next]) (le_refl (t (r+1)))
    have h2 := bias_parts h.steep.cont (l := p) (m := 1+ρ) (r := t (r+1)) (by linarith) h.last
    have h3 := hgrow (1+ρ) (by linarith) le_rfl
    unfold cutBias
    linarith
  · rw [← bs_add (Nat.le_succ r) hlt.le, Nat.succ_eq_add_one, bs_one]
    have h1 := bias_part h.steep.cont p1 (by linarith [hi.next]) (le_refl (t (r+1)))
    have h2 := hgrow _ hi.next (h.inner _ hlt).le
    have h3 := h.bs_last hlt
    unfold cutBias
    simp only [Nat.succ_eq_add_one] at h3
    linarith

/-- **With inside knots**: the excess of one half over the comparator. -/
theorem BHalf.excess (h : BHalf φ Λ ρ γ m t y) (hi : Inside a m r t) :
    t m/16 + cutBias φ ρ (t m) + 7*Λ^2*γ + y 0/2 - (1/16+2*Λ^2)*a - 10*Λ^2*(ρ+γ) ≤
      nz t y 0 m + bs φ t r m := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.small.facts
  have h1 := nz_tangent (y := y) h.mono (1/4) (Nat.zero_le m) le_rfl
  linarith [(h.bias_right hi).1, h.top.1, hi.left]

/-- **The next knot is low**, if the excess is small. -/
theorem BHalf.low (h : BHalf φ Λ ρ γ m t y) (hi : Inside a m r t) (hy : 0 ≤ y 0)
    (hy1 : y 0 ≤ 1/250) (ha : 61*Λ^2*a ≤ y 0)
    (hE : nz t y 0 m + bs φ t r m ≤ t m/16 + cutBias φ ρ (t m) + 7*Λ^2*γ + 10*Λ^2*(ρ+γ)) :
    t (r+1) ≤ 2 ∧ -1 ≤ y (r+1) ∧ y (r+1) ≤ -(1/8) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.small.facts
  have hr := h.small.rho
  have hg := h.small.gam
  have ha0 := hi.nonneg
  have ha1 : a ≤ Λ^2*a := le_mul_of_one_le_left ha0 f1
  have hc := hi.next
  rcases (Nat.succ_le_of_lt hi.lt).eq_or_lt with he | hlt
  · have h1 := nz_tangent (y := y) h.mono (1/4) (Nat.zero_le m) le_rfl
    have h2 := (h.bias_right hi).2 he (by linarith)
    have h3 := h.top
    have h4 := hi.left
    have h5 := h.last
    have he' : t (r+1) = t m := by rw [← he]
    have he2 : y (r+1) = y m := by rw [← he]
    obtain ⟨p, hp⟩ : ∃ p, p = max (t r) 0 := ⟨_, rfl⟩
    have p3 : p ≤ a := hp ▸ max_le hi.right hi.nonneg
    rw [← hp] at h2
    have h6 : 1/2 ≤ (1+ρ-p)*(t m-p) := by nlinarith
    have h7 : (t m-(1+ρ))/8 ≤ (1+ρ-p)*(t m-(1+ρ))*(t m-p)/4 := by
      have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ t m-(1+ρ) by linarith)
      linarith
    rw [he', he2]
    have h8 : t m ≤ 2 := by linarith
    exact ⟨h8, by linarith, by linarith⟩
  · rw [Nat.succ_eq_add_one] at hlt
    have h3 := h.inner _ hlt
    have hab : |t (r+1)| = t (r+1) := abs_of_nonneg (by linarith)
    have h4 := (h.good _ hlt.le).ring (by rwa [hab]) (by rw [hab]; exact h3.le)
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra! hW
    have h1 := nz_tangent (y := y) h.mono (3/16) (Nat.zero_le (r+1)) hlt.le
    have h2 := nz_tangent (y := y) h.mono (1/4) hlt.le le_rfl
    have h5 := nz_add (t := t) (y := y) (Nat.zero_le (r+1)) hlt.le
    linarith [(h.bias_right hi).1, h.top.1, hi.left]

/-- **All inside knots replaced by 0**: this half gets cheaper. -/
theorem BHalf.replace (h : BHalf φ Λ ρ γ m t y) (hi : Inside a m r t) (hy : 0 < y 0)
    (ha : 61*Λ^2*a ≤ y 0) (h2 : t (r+1) ≤ 2) (h3 : -1 ≤ y (r+1)) (h4 : y (r+1) ≤ -(1/8)) :
    y (r+1)^2/t (r+1) + bias φ 0 (t (r+1)) < nz t y 0 (r+1) + bias φ (t r) (t (r+1)) := by
  obtain ⟨f1, -⟩ := h.small.facts
  have hc := hi.next
  have ha0 := hi.nonneg
  have ha1 : a ≤ Λ^2*a := le_mul_of_one_le_left ha0 f1
  obtain ⟨p, hp⟩ : ∃ p, p = max (t r) 0 := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ le_max_right _ _
  have p1 : t r ≤ p := hp ▸ le_max_left _ _
  have p2 : p < 1 := hp ▸ max_lt hi.one one_pos
  have p3 : p ≤ a := hp ▸ max_le hi.right hi.nonneg
  have b1 := h.steep.bias_grow p0 (show p < t (r+1) by linarith) le_rfl (by linarith)
  have b2 := bias_part h.steep.cont p1 (by linarith) (le_refl (t (r+1)))
  have b3 : (p-0+(t (r+1)-t (r+1)))*(Λ^2*(t (r+1)-0)^2) ≤ a*(Λ^2*4) := by
    have : (t (r+1)-0)^2 ≤ 4 := by nlinarith
    gcongr; linarith
  obtain ⟨c, hcd⟩ : ∃ c, c = -y (r+1)/t (r+1) := ⟨_, rfl⟩
  have hc0 : 0 < t (r+1) := by linarith
  have c1 : 1/16 ≤ c := by rw [hcd, le_div_iff₀ hc0]; linarith
  have c2 : c ≤ 1 := by rw [hcd, div_le_iff₀ hc0]; linarith
  have n1 := nz_tangent (y := y) h.mono c (Nat.zero_le (r+1)) hi.lt
  have n2 : 2*c*(-y (r+1)) - c^2*t (r+1) = y (r+1)^2/t (r+1) := by rw [hcd]; field_simp; ring
  have n3 : c^2*(-t 0) ≤ a := by
    have : c^2 ≤ 1 := pow_le_one₀ (by linarith) c2
    calc c^2*(-t 0) ≤ c^2*a := mul_le_mul_of_nonneg_left (by linarith [hi.left]) (sq_nonneg c)
      _ ≤ a := mul_le_of_le_one_left ha0 this
  have n4 : 1/16*y 0 ≤ c*y 0 := mul_le_mul_of_nonneg_right c1 hy.le
  linarith

end OracleCount.VarRough
