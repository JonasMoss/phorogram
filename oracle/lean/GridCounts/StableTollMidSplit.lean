module
public import GridCounts.StableTollMid
import Mathlib.Tactic

/-! # A costly insertion controls both endpoint offsets

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Inside the reference bin, use optimality at zero. Outside it, the
expensive insertion into the competing bin gives the reverse test.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a b c d H T v P : ℝ} {W : ℝ → ℝ}

theorem toll_mid_split {z : ℝ} (hc : c < z) (hd : z < d) (hp : 0 < P)
    (hs : P/2 < tollSplit W c z d) (he : |W z - splitChord W z c d| ≤ H)
    (hh : 16*H^2 ≤ P*T) :
    (z-c)*(d-z) ≤ 2*H ∧ (z-c < T/2 ∨ d-z < T/2) := by
  have hl := sub_pos.mpr hc
  have hr := sub_pos.mpr hd
  have hcd := sub_pos.mpr (hc.trans hd)
  unfold tollSplit splitRadius at hs
  rw [div_mul_eq_mul_div,lt_div_iff₀ (mul_pos hl hr)] at hs
  have h₀ := (abs_nonneg _).trans he
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₁
  have h₂ : ((z-c)*(d-z)/2)^2 < H^2 := by
    apply lt_of_mul_lt_mul_left _ hcd.le
    linarith only [hs,mul_le_mul_of_nonneg_left h₁ hcd.le,
      show 0 < P*((z-c)*(d-z)) by positivity]
  constructor
  · by_contra! h
    exact h₂.not_ge (pow_le_pow_left₀ h₀ (by linarith only [h]) _)
  by_contra! hn
  have h₃ := mul_le_mul_of_nonneg_right hn.1 hr.le
  have h₄ := mul_le_mul_of_nonneg_left hn.2 hl.le
  have h₅ : (d-c)*T ≤ 4*((z-c)*(d-z)) := by linarith only [h₃,h₄]
  linarith only [hs,mul_le_mul_of_nonneg_left h₁ hcd.le,mul_le_mul_of_nonneg_left hh hcd.le,
    mul_le_mul_of_nonneg_left h₅ hp.le,mul_nonneg hcd.le (sq_nonneg ((z-c)*(d-z)/2)),
    mul_nonneg hcd.le (sq_nonneg H)]

theorem toll_mid_bound (hab : a < b) (hcd : c < d) (hl : c ≤ (a+b)/2) (hr : (a+b)/2 ≤ d)
    (hp : 0 < P) (hh : 16*H^2 ≤ P*(b-a))
    (hx : ∀ z, z = c ∨ z = d → a ≤ z → z ≤ b → splitRadius z a b ≤ H)
    (hy : ∀ z, z = a ∨ z = b → c < z → z < d →
      P/2 < tollSplit W c z d ∧ |W z - splitChord W z c d| ≤ H)
    (he : |splitChord W ((a+b)/2) a b - splitChord W ((a+b)/2) c d| ≤ H) (v : ℝ) :
    visitCrossFee (fee W id v) a b c d ≤ P := by
  have ht := sub_pos.mpr hab
  have h₁ : |c-a| * (b-a) ≤ 4*H ∧ a-c ≤ (b-a)/2 := by
    rcases le_or_gt a c with h|h
    · have hh' := hx c (.inl rfl) h (by linarith)
      unfold splitRadius at hh'
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact ⟨by linarith only [hh',mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)],by linarith⟩
    have had : a < d := by linarith
    obtain ⟨hs,he'⟩ := hy a (.inl rfl) h had
    obtain ⟨h₁,h₂⟩ := toll_mid_split h had hp hs he' hh
    rw [abs_of_neg (sub_neg.mpr h)]
    exact ⟨by linarith only [h₁,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h.le)],
      (h₂.resolve_right (by linarith)).le⟩
  have h₂ : |d-b| * (b-a) ≤ 4*H ∧ d-b ≤ (b-a)/2 := by
    rcases le_or_gt d b with h|h
    · have hh' := hx d (.inr rfl) (by linarith) h
      unfold splitRadius at hh'
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact ⟨by linarith only [hh',mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h)],by linarith⟩
    have hcb : c < b := by linarith
    obtain ⟨hs,he'⟩ := hy b (.inr rfl) hcb h
    obtain ⟨h₁,h₂⟩ := toll_mid_split hcb h hp hs he' hh
    rw [abs_of_pos (sub_pos.mpr h)]
    exact ⟨by linarith only [h₁,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.le)],
      (h₂.resolve_left (by linarith)).le⟩
  apply le_of_mul_le_mul_right _ ht
  exact (toll_mid_cross hab hcd hl hr (by linarith only [h₁.2,h₂.2]) h₁.1 h₂.1 he v).trans hh

end OracleCount.GridCone
