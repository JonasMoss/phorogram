import MenuOrder.Clear
import MenuOrder.Fine

/-! # The rule for odd points

An odd point is flagged when the cells on both sides of it hold observations. A flagged point has a
high price, unless it lies in the set S. Heights and means are divided by `thk f'`, so that all bins
at the knots are long. -/

open Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {c c' : ℕ → ℕ → ℝ} {i j k l q r M : ℕ} {X Z : Fin n → ℝ}
  {S : Finset ℕ}

/-! ### The knots next to a knot -/

theorem On.restr (h : On c M q) (hk : On c M k) (hqk : q ≤ k) : On c k q := by
  revert h hk
  induction M using chain_ind c with
  | h0 =>
    intro h hk
    have := h.le; have := hk.le
    obtain rfl : q = 0 := by omega
    obtain rfl : k = 0 := by omega
    exact On.top
  | hs M hM ih =>
    intro h hk
    rcases hk.cases_top with rfl | ⟨-, hk'⟩
    · exact h
    rcases h.cases_top with rfl | ⟨-, h'⟩
    · have := hk'.le; have := prev_lt c hM; omega
    · exact ih h' hk'

theorem On.next (hk : On c M k) (hkM : k < M) : ∃ j, On c M j ∧ 0 < j ∧ prev c j = k ∧
    ∀ q, On c M q → q ≤ k ∨ j ≤ q := by
  revert hk hkM
  induction M using chain_ind c with
  | h0 => intro _ h; omega
  | hs M hM ih =>
    intro hk hkM
    rcases hk.cases_top with rfl | ⟨-, hk'⟩
    · omega
    rcases hk'.le.eq_or_lt with h | h
    · refine ⟨M, On.top, hM, h.symm, fun q hq => ?_⟩
      rcases hq.cases_top with rfl | ⟨-, hq'⟩
      · exact Or.inr le_rfl
      · exact Or.inl (h ▸ hq'.le)
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih hk' h
      refine ⟨j, (On.top.step hM).trans h1, h2, h3, fun q hq => ?_⟩
      rcases hq.cases_top with rfl | ⟨-, hq'⟩
      · exact Or.inr (h1.le.trans (prev_lt c hM).le)
      · exact h4 q hq'

theorem On.pred (hk : On c M k) (hq : On c M q) (h : q < k) : q ≤ prev c k := by
  rcases (hq.restr hk h.le).cases_top with rfl | ⟨-, h'⟩
  · omega
  · exact h'.le

/-- The chain of c has a cost for c'. -/
theorem opt_le_of_chain (h : ∀ j, On c M j → 0 < j → c' (prev c j) j ≤ c (prev c j) j) :
    opt c' M ≤ opt c M := by
  rw [← binSum_self c]
  exact (opt_le_binSum c c' M).trans (binSum_mono_on h)

/-! ### Scaled cell means and heights -/

def thk (f' : ℝ → ℝ) : ℝ := 32 * top f'

def al (f f' : ℝ → ℝ) (N : ℕ) : ℕ → ℝ := fun l => (thk f')⁻¹ * mea f N l
def ga (f f' : ℝ → ℝ) (X : Fin n → ℝ) (N : ℕ) : ℕ → ℝ := fun l => (thk f')⁻¹ * exc f X N l

def Flag (X : Fin n → ℝ) (N k : ℕ) : Prop := k % 2 = 1 ∧ occ X N (k-1) ∧ occ X N k

def price (S : Finset ℕ) (X : Fin n → ℝ) (N q : ℕ) : ℝ := if Flag X N q ∧ q ∉ S then (N:ℝ) + 2 else 0

/-- The cost when the flagged points outside S have a price. -/
def rul (f f' : ℝ → ℝ) (S : Finset ℕ) (X : Fin n → ℝ) (N : ℕ) : ℕ → ℕ → ℝ :=
  ruled (price S X N) (al f f' N) (ga f f' X N)

theorem thk_ge (f' : ℝ → ℝ) : 64 ≤ thk f' := by have := top_ge f'; unfold thk; linarith

theorem price_nonneg (S : Finset ℕ) (X : Fin n → ℝ) (N q : ℕ) : 0 ≤ price S X N q := by
  unfold price; split_ifs <;> positivity

theorem al_mem (hD : Dens f f') : ∀ l < N, 0 ≤ al f f' N l ∧ al f f' N l ≤ 1/32 := fun l hl => by
  have h := thk_ge f'
  have h1 := mea_le hD hl
  refine ⟨mul_nonneg (by positivity) (mea_nonneg hD _ _), ?_⟩
  unfold al
  rw [inv_mul_le_iff₀ (by positivity)]
  unfold thk; linarith

theorem var_al (hD : Dens f f') (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) :
    var (al f f' N) N ≤ 1/16 := by
  have h := thk_ge f'
  have := var_mea hD hN h1
  unfold al
  rw [var_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  unfold thk; linarith

theorem ga_total (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h : Unit X) :
    psum (ga f f' X N) N = 0 := by
  unfold ga; rw [psum_scale, exc_total hD hn hN h, mul_zero]

theorem ga_sub (hn : 0 < n) (X : Fin n → ℝ) (N : ℕ) (h : i ≤ j) :
    psum (ga f f' X N) j - psum (ga f f' X N) i =
      (thk f')⁻¹ * (N/n * cnt X N i j) - (psum (al f f' N) j - psum (al f f' N) i) := by
  have := exc_sub (f := f) hn X N h
  unfold ga al
  rw [psum_scale, psum_scale, psum_scale, psum_scale, ← mul_sub, this]; ring

section chain
set_option linter.unusedSectionVars false
variable (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) (hX : Unit X)
include hD hn hN h1 hX

theorem rul_slope (hq : On (rul f f' S X N) N q) (hq0 : 0 < q) :
    |MeshExcess.slope (ga f f' X N) (prev (rul f f' S X N) q) q| ≤ 1/4 := by
  have := slopes_bdd (price_nonneg S X N) (ga_total hD hn hN hX) hN hq hq0
  have := var_al hD hN h1
  unfold rul; linarith

/-- Count in one bin of the chain. -/
theorem rul_count (hq : On (rul f f' S X N) N q) (hq0 : 0 < q) :
    N/n * cnt X N (prev (rul f f' S X N) q) q ≤ 9 * top f' * ((q:ℝ) - prev (rul f f' S X N) q) := by
  have h2 := rul_slope hD hn hN h1 hX hq hq0
  have h3 := prev_lt (rul f f' S X N) hq0
  have h4 := ga_sub (f := f) (f' := f') hn X N h3.le
  have h5 := (slope_mem (al_mem hD) h3 hq.le).2
  have hp := len_pos h3
  have ht := thk_ge f'
  have h6 := (abs_le.1 h2).2
  unfold MeshExcess.slope at h5 h6
  rw [div_le_iff₀ hp] at h5 h6
  have h7 : (thk f')⁻¹ * (N/n * cnt X N (prev (rul f f' S X N) q) q) ≤
      9/32 * ((q:ℝ) - prev (rul f f' S X N) q) := by linarith
  rw [inv_mul_le_iff₀ (by positivity)] at h7
  refine h7.trans (le_of_eq ?_)
  unfold thk; ring

/-- All bins at a knot have four cells or more. -/
theorem rul_long {i j : ℕ} (hi : i < k) (hj : k < j) (hjN : j ≤ N)
    (h : rul f f' S X N i k + rul f f' S X N k j ≤ rul f f' S X N i j) :
    1/((k:ℝ) - i) + 1/((j:ℝ) - k) ≤ 1/4 := by
  have h2 := (ruled_knot (price_nonneg S X N k) hi hj h).2
  have h3 := pair_le_var (α := al f f' N) hi hj
  have h4 := var_mono (al f f' N) hjN
  have h5 := var_nonneg (al f f' N) i
  have h6 := var_al hD hN h1
  unfold ph at h2
  linarith

end chain

end OracleCount.MenuOrder
