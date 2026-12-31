import ShortBins.Noise
import Mathlib.Tactic

/-! # The squared error of all partitions at once

The squared error of a partition with k bins, m of them longer than β, is at most about Λ times the
smaller of k - m and (k+1)/2, plus the part of the long bins (`noise_le`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk

variable {n : ℕ} {f g : ℝ → ℝ} {w v β F ε a b r : ℝ} {t₀ : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- The squared error of the long bins. -/
def long (β : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := if β < e.2 - e.1 then noise f X e else 0

theorem Chain.noise_split (h : Chain w a b l) (hw : 0 < w) (hD : Dens f g) (hβ : 0 ≤ β)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (h0 : 0 ≤ a) (h1 : b ≤ 1) :
    total (noise f X) l ≤ total (short β X) l + total (long β f X) l + F^2*β*l.length := by
  induction h with
  | nil a => simp
  | @cons a r b l h t ih =>
    have har : a < r := by linarith
    have hr := t.le hw.le
    have ih := ih (by linarith) h1
    have h2 := noise_le_gain (X := X) hD hF h0 har (hr.trans h1)
    simp only [total_cons, List.length_cons]
    push_cast
    have h3 : noise f X (a, r) ≤ short β X (a, r) + long β f X (a, r) + F^2*β := by
      have : 0 ≤ F^2*β := by positivity
      unfold short long
      split_ifs with h4
      · linarith
      · have := mul_le_mul_of_nonneg_left (not_lt.mp h4) (sq_nonneg F)
        linarith
    linarith

section
variable (hn : 0 < n) (hw : 0 < w) (hε : 0 < ε) (hv : v = w/(4*ε)) (hX : Calm v β t₀ X)
include hn hw hε hv hX

theorem one_bin (h0 : 0 ≤ a) (h : w ≤ b - a) (h1 : b ≤ 1) : short β X (a, b) ≤
    (if β < b - a then 0 else (1+ε)*(4/(n^2*w))) +
      (t₀:ℝ)^2/(n^2*w)*charge (2*((t₀:ℝ)^2*v)) X (a, b) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv0 : 0 < v := by rw [hv]; positivity
  have hL : 0 < 4/((n:ℝ)^2*w) := by positivity
  have hq : 0 ≤ (t₀:ℝ)^2/(n^2*w)*charge (2*((t₀:ℝ)^2*v)) X (a, b) :=
    mul_nonneg (by positivity) (charge_nonneg _ _ _)
  have hεL : 0 < ε*(4/((n:ℝ)^2*w)) := by positivity
  by_cases hl : β < b - a
  · simp only [short, hl, ite_true]; linarith
  rw [ite_eq_right hl]
  rcases kinds hn hw hε hv hX h0 h h1 with h2 | ⟨h2, h3, h4⟩
  · linarith
  · have := kind_one (a := a) (b := b) (X := X) (s := 2*((t₀:ℝ)^2*v)) hn hw (by nlinarith [sq_nonneg (t₀:ℝ)]) h3
    linarith

theorem two_bins (h0 : 0 ≤ a) (h : w ≤ r - a) (h' : w ≤ b - r) (h1 : b ≤ 1) :
    short β X (a, r) + short β X (r, b) ≤ (1+2*ε)*(4/(n^2*w)) +
      (t₀:ℝ)^2/(n^2*w)*(charge (2*((t₀:ℝ)^2*v)) X (a, r) + charge (2*((t₀:ℝ)^2*v)) X (r, b)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv0 : 0 < v := by rw [hv]; positivity
  have hL : 0 < 4/((n:ℝ)^2*w) := by positivity
  set s := 2*((t₀:ℝ)^2*v) with hs
  have hC : 0 ≤ (t₀:ℝ)^2/(n^2*w) := by positivity
  have q1 := mul_nonneg hC (charge_nonneg s X (a, r))
  have q2 := mul_nonneg hC (charge_nonneg s X (r, b))
  have hεL : 0 < ε*(4/((n:ℝ)^2*w)) := by positivity
  have hs' : (t₀:ℝ)^2*v ≤ s := by rw [hs]; nlinarith [sq_nonneg (t₀:ℝ)]
  rw [mul_add]
  rcases kinds hn hw hε hv hX h0 h (by linarith) with h2 | ⟨h2, h3, h4⟩ <;>
    rcases kinds hn hw hε hv hX (show 0 ≤ r by linarith) h' h1 with k2 | ⟨k2, k3, k4⟩
  · linarith
  · have := kind_one (a := r) (b := b) (X := X) hn hw (k2.trans hs') k3
    linarith
  · have := kind_one (a := a) (b := r) (X := X) hn hw (h2.trans hs') h3
    linarith
  · have := kind_two (a := a) (r := r) (b := b) (X := X) (s := s) hn hw (by linarith) (by linarith)
      (by linarith) h3 k3
    linarith

theorem Chain.short_one (h : Chain w a b l) (h0 : 0 ≤ a) (h1 : b ≤ 1) :
    total (short β X) l + (1+ε)*(4/(n^2*w))*longs β l ≤ (1+ε)*(4/(n^2*w))*l.length +
      (t₀:ℝ)^2/(n^2*w)*total (charge (2*((t₀:ℝ)^2*v)) X) l := by
  induction h with
  | nil a => simp [longs]
  | @cons a r b l h t ih =>
    have hr := t.le hw.le
    have ih := ih (by linarith) h1
    have h2 := one_bin hn hw hε hv hX h0 h (hr.trans h1)
    simp only [total_cons, List.length_cons, longs]
    split_ifs at h2 ⊢ <;> push_cast <;> linarith

theorem Chain.short_two : ∀ (k : ℕ) (a : ℝ) (l : List (ℝ × ℝ)), l.length ≤ k → Chain w a b l →
    0 ≤ a → b ≤ 1 → total (short β X) l ≤ (1+2*ε)*(4/(n^2*w))*((l.length+1)/2) +
      (t₀:ℝ)^2/(n^2*w)*total (charge (2*((t₀:ℝ)^2*v)) X) l := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < 4/((n:ℝ)^2*w) := by positivity
  have hεL : 0 < ε*(4/((n:ℝ)^2*w)) := by positivity
  intro k
  induction k with
  | zero =>
    intro a l hk h h0 h1
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hk)
    simp; positivity
  | succ k ih =>
    intro a l hk h h0 h1
    cases h with
    | nil a => simp; positivity
    | @cons a r b l h t =>
      cases t with
      | nil =>
        have h2 := one_bin hn hw hε hv hX h0 h h1
        simp only [total_cons, total_nil, List.length_cons, List.length_nil]
        push_cast
        split_ifs at h2 <;> linarith
      | @cons _ r' _ l h' t' =>
        have hr := t'.le hw.le
        have h2 := two_bins hn hw hε hv hX h0 h h' (hr.trans h1)
        simp only [List.length_cons] at hk
        have h3 := ih r' l (by omega) t' (by linarith) h1
        simp only [total_cons, List.length_cons]
        push_cast
        linarith
end

/-- **What a partition can earn.** -/
theorem noise_le (hn : 0 < n) (hw : 0 < w) (hε : 0 < ε) (hε1 : ε ≤ 1) (hv : v = w/(4*ε))
    (hX : Calm v β t₀ X) (hD : Dens f g) (hβ : 0 ≤ β) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F)
    (hβ' : F^2*β ≤ ε*(4/(n^2*w))) (h : Chain w 0 1 l) :
    total (noise f X) l ≤ 4/(n^2*w)*(min ((l.length:ℝ) - longs β l) ((l.length+1)/2) + 3*ε*l.length) +
      (t₀:ℝ)^2/(n^2*w)*(∑ i, partners (2*((t₀:ℝ)^2*v)) X i) + total (long β f X) l := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := h.noise_split (X := X) hw hD hβ hF le_rfl le_rfl
  have h2 := h.short_one hn hw hε hv hX le_rfl le_rfl
  have h3 := Chain.short_two hn hw hε hv hX l.length 0 l le_rfl h le_rfl le_rfl
  have h4 := mul_le_mul_of_nonneg_left (h.charge_le (X := X) hw.le (2*((t₀:ℝ)^2*v)))
    (show 0 ≤ (t₀:ℝ)^2/(n^2*w) by positivity)
  have hm : (longs β l:ℝ) ≤ l.length := by exact_mod_cast longs_le β l
  have hk : (0:ℝ) ≤ l.length := by positivity
  have hm0 : (0:ℝ) ≤ longs β l := by positivity
  have h5 := mul_le_mul_of_nonneg_right hβ' hk
  set Λ := 4/((n:ℝ)^2*w) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set k := (l.length:ℝ) with hk'
  set m := (longs β l:ℝ) with hm'
  have hk1 : k = 0 ∨ 1 ≤ k := by
    rcases Nat.eq_zero_or_pos l.length with e | e
    · exact .inl (by rw [hk', e, Nat.cast_zero])
    · exact .inr (by rw [hk']; exact_mod_cast e)
  have hεΛ := mul_pos hε hΛ0
  rcases min_cases (k - m) ((k+1)/2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · have : ε*Λ*m ≥ 0 := by positivity
    have : ε*Λ*k ≥ 0 := by positivity
    linarith
  · rcases hk1 with e | e
    · have : l = [] := List.length_eq_zero_iff.mp (by simpa [hk'] using e)
      subst this
      exact absurd h.nil_eq (by norm_num)
    · have : ε*Λ ≤ ε*Λ*k := le_mul_of_one_le_right hεΛ.le e
      linarith

end OracleCount.ShortBins
