module

public import GridH1.VisitScales
public import GridH1.ZeroShare
public import GridH1.ZeroVisited

/-! # Visited cells of a shell that are not fine

Let τ³ be the mean number of observations n a ρ of a shell, and let R bound the length ρ of the
shell in units of the length of fine cells. For all curves with energy of order τ at once, the
number of visited cells that are not fine, over all depths up to M, has mean at most
A (√(τ R) + log² n). -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lo hi u v a ρ κ₁ κ₂ τ R : ℝ} {N e : ℕ}

/-- A depth at which the cells have length about x. -/
theorem base_depth {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : ∃ e, width e ≤ x ∧ x < 2*width e := by
  have hex : ∃ e, width e ≤ x := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hx (show (1/2:ℝ) < 1 by norm_num)
    exact ⟨N, hN.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, width, pow_zero]; linarith
  · have h1 := not_le.mp (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
    have h2 := width_succ (Nat.find hex - 1)
    rw [Nat.sub_add_cancel (by omega)] at h2
    rwa [← h2]

/-- The cells of the shell at a base depth form a block. -/
theorem shell_block (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hτ : 1 ≤ τ)
    (he : a*ρ/τ < 2*width e) (N : ℕ) (hN : N ≤ e) :
    ((shellCells f u v N).card:ℝ) ≤ 2*hi*τ*(1/2)^(e-N) + 2 := by
  have h1 := shellCells_card s hf N
  have ha := s.a_pos
  have hr := s.rho_pos
  have hhi := s.hi_one
  have hτ0 : 0 < τ := by linarith
  have h2 : a*ρ*2^e ≤ 2*τ := by
    have h3 := width_mul e
    push_cast at h3
    rw [div_lt_iff₀ hτ0] at he
    calc a*ρ*2^e ≤ 2*width e*τ*2^e := by gcongr
      _ = 2*τ*(2^e*width e) := by ring
      _ = 2*τ := by rw [h3, mul_one]
  have h4 : (2:ℝ)^N = 2^e*(1/2)^(e-N) := by
    conv_rhs => rw [show e = N+(e-N) by omega, pow_add, Nat.add_sub_cancel_left, mul_assoc,
      ← mul_pow]
    norm_num
  refine h1.trans (add_le_add_left ?_ _)
  rw [h4]
  calc hi*a*ρ*(2^e*(1/2)^(e-N)) = hi*(a*ρ*2^e)*(1/2)^(e-N) := by ring
    _ ≤ hi*(2*τ)*(1/2)^(e-N) := by gcongr
    _ = _ := by ring

theorem block_shell (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hτ : 1 ≤ τ)
    (he : a*ρ/τ < 2*width e) : Block e (4*hi*τ) (shellCells f u v e) := by
  have hhi := s.hi_one
  have h0 : 1 ≤ hi*τ := one_le_mul_of_one_le_of_one_le hhi hτ
  refine ⟨?_, fun j hj => ?_⟩
  · have := shell_block s hf hτ he e le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at this
    linarith
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) ((shell_block s hf hτ he (e-j)
      (Nat.sub_le _ _)).trans ?_)
    · intro k hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      have h1 : 0 < prim f v := by
        have h2 := (s.mass hf le_rfl s.lt.le le_rfl).1
        have h3 : 0 < lo*a*(v-u) := mul_pos (mul_pos s.lo_pos s.a_pos) (sub_pos.mpr s.lt)
        have h4 := hf.mono s.left
        rw [prim_zero] at h4
        linarith
      have hu : cellOf e (prim f u)/2^j = cellOf (e-j) (prim f u) := by
        have h4 := hf.mono s.left
        rw [prim_zero] at h4
        rcases h4.eq_or_lt with h5 | h5
        · rw [← h5]; simp [cellOf]
        · exact cellOf_div hj h5
      obtain ⟨h2, h3⟩ := Finset.mem_Icc.mp hl
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · rw [← hu]; exact Nat.div_le_div_right h2
      · rw [← cellOf_div hj h1]; exact Nat.div_le_div_right h3
    · rw [Nat.sub_sub_self hj]
      have : 0 ≤ hi*τ*(1/2)^j := by positivity
      linarith

/-- The share of the cells that are not fine, at any depth. Here q = 2^(e-N). -/
theorem rough_share (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hτ : 0 < τ) (h1 : 0 < κ₁)
    (h2 : 0 < κ₂) (hR : (ρ/(lo*κ₂))^5 + hi*ρ^3*a^2/(lo^4*κ₁) ≤ R^5)
    (he : width e ≤ a*ρ/τ) {q : ℝ} (hq : 0 < q) (hN : width N = q*width e) :
    1 ≤ (R/τ)^5*q^5 ∨ ((roughCells f g κ₁ κ₂ u v N).card:ℝ) ≤ (R/τ)^5*q^5*(τ/q) := by
  have ha := s.a_pos
  have hr := s.rho_pos
  have hlo := s.lo_pos
  have hhi := s.hi_one
  have hw : width N ≤ q*(a*ρ/τ) := by rw [hN]; gcongr
  have i1 : 0 ≤ (ρ/(lo*κ₂))^5 := by positivity
  have i2 : 0 ≤ hi*ρ^3*a^2/(lo^4*κ₁) := by positivity
  rcases le_or_gt (width N) (lo*a*κ₂) with h | h
  · right
    have h3 := rough_few (κ₁ := κ₁) s hf h
    refine le_of_mul_le_mul_right (h3.trans ?_) h1
    have h4 : (width N/(lo*a))^4 ≤ (q*(a*ρ/τ)/(lo*a))^4 := by
      have := (width_pos N).le
      gcongr
    calc _ ≤ (q*(a*ρ/τ)/(lo*a))^4*(hi*a^2/ρ) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = hi*ρ^3*a^2/(lo^4*κ₁)*(q^4/τ^4*κ₁) := by field_simp
      _ ≤ R^5*(q^4/τ^4*κ₁) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  · left
    have h3 : lo*a*κ₂ < q*(a*ρ/τ) := h.trans_le hw
    have h4 : τ/q ≤ ρ/(lo*κ₂) := by
      rw [div_le_div_iff₀ hq (by positivity)]
      have h5 : a*(τ*(lo*κ₂)) ≤ a*(ρ*q) := by
        rw [mul_div_assoc', lt_div_iff₀ hτ] at h3
        linarith
      exact le_of_mul_le_mul_left h5 ha
    have h5 : (τ/q)^5 ≤ R^5 := (pow_le_pow_left₀ (by positivity) h4 5).trans (by linarith)
    rw [div_pow, div_le_iff₀ (by positivity)] at h5
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact h5

end OracleCount.GridH1
