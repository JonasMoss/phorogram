module
public import GridCounts.StableRampCells
import Mathlib.Tactic

/-! # Oscillation across adjacent cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Include the incomplete last cell in the exceptional set. A point at most
one cell width from the center can lie only in the central cell or one
of its two neighbors. Chain at their common endpoint.
-/

open Finset
open Set (Icc)
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def rampOff (S : Set ℝ) (r γ H d : ℝ) (W : ℝ → ℝ) :=
  rampCells S r γ H d ⌊r/d⌋₊ W ∪ {⌊r/d⌋₊}

private theorem adjacent_gap {F : ℝ → ℝ} {r d z H : ℝ}
    (hd : 0 < d) (hz : 0 ≤ z) (hz' : z ≤ r)
    (hc : ∀ (a : ℕ) (p q : ℝ), p ≤ r → |p-z| ≤ d →
      p ∈ Icc (a*d) (((a:ℝ)+1)*d) → q ∈ Icc (a*d) (((a:ℝ)+1)*d) →
      |F p - F q| ≤ 1024*H) {p : ℝ} (hp : p ∈ Icc 0 r) (hpz : |p-z| ≤ d) :
    |F p - F z| ≤ 2048*H := by
  let i := ⌊z/d⌋₊
  have hl : i*d ≤ z := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hz hd.le))
  have hu : z < ((i:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have h₀ (q : ℝ) (hq : q ∈ Icc (i*d) (((i:ℝ)+1)*d)) : |F q - F z| ≤ 1024*H := by
    rw [abs_sub_comm]
    exact hc i z q hz' (by simpa using hd.le) ⟨hl,hu.le⟩ hq
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hpz
  by_cases h : p < i*d
  · have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr fun he => by
      rw [he,Nat.cast_zero,zero_mul] at h
      exact h.not_ge hp.1
    have ht : ((i-1:ℕ):ℝ) = (i:ℝ)-1 := by rw [Nat.cast_sub hi,Nat.cast_one]
    have h' := hc (i-1) p (i*d) hp.2 hpz
      (by rw [ht]; constructor <;> linarith only [hl,h,hp₁])
      (by rw [ht]; constructor <;> linarith only [hd])
    have h'' := h₀ (i*d) ⟨le_rfl,by linarith only [hd]⟩
    linarith only [h',h'',abs_sub_le (F p) (F (i*d)) (F z)]
  by_cases h' : p ≤ ((i:ℝ)+1)*d
  · have h₁ := h₀ p ⟨le_of_not_gt h,h'⟩
    linarith only [h₁,abs_nonneg (F p - F z)]
  have h₁ := hc (i+1) p (((i:ℝ)+1)*d) hp.2 hpz
    (by push_cast; constructor <;> linarith only [hu,h',hp₂])
    (by push_cast; constructor <;> linarith only [hd])
  have h₂ := h₀ (((i:ℝ)+1)*d) ⟨by linarith only [hd],le_rfl⟩
  linarith only [h₁,h₂,abs_sub_le (F p) (F (((i:ℝ)+1)*d)) (F z)]

theorem turnNear.ramp_adjacent {x y : ℕ → ℝ} {j m : ℕ} {r γ H d z : ℝ} {S : Set ℝ}
    {W : ℝ → ℝ} (hx : turnNear S 0 r γ W x j) (hy : turnNear S 0 r γ W y m)
    (hd : 0 < d) (hz : 0 ≤ z) (hz' : z ≤ r)
    (hg : ∀ a ∈ rampOff S r γ H d W, z < a*d-d ∨ ((a:ℝ)+2)*d < z)
    {p q : ℝ} (hp : p ∈ Icc 0 r) (hq : q ∈ Icc 0 r) (hpz : |p-z| ≤ d) (hqz : |q-z| ≤ d) :
    |(rampHeight W x j p - rampHeight W y m p) -
      (rampHeight W x j q - rampHeight W y m q)| ≤ 4096*H := by
  let F (v : ℝ) := rampHeight W x j v - rampHeight W y m v
  have hc (a : ℕ) (u v : ℝ) (hu : u ≤ r) (huz : |u-z| ≤ d)
      (h₁ : u ∈ Icc (a*d) (((a:ℝ)+1)*d)) (h₂ : v ∈ Icc (a*d) (((a:ℝ)+1)*d)) :
      |F u - F v| ≤ 1024*H := by
    have ho : a ∉ rampOff S r γ H d W := by
      intro ha
      obtain ⟨hl,hr⟩ := abs_le.mp huz
      rcases hg a ha with h|h
      · linarith only [h,hr,h₁.1]
      · linarith only [h,hl,h₁.2]
    have ha : a < ⌊r/d⌋₊ := lt_of_le_of_ne
      (Nat.le_floor ((le_div_iff₀ hd).mpr (h₁.1.trans hu)))
      (fun h => ho (mem_union.mpr (Or.inr (mem_singleton.mpr h))))
    have hs (w : ℝ) (hw : w ∈ Icc (a*d) (((a:ℝ)+1)*d)) :
        |F w - F (a*d)| ≤ 512*H := by
      by_contra! h
      exact ho (mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨mem_range.mpr ha,x,j,y,m,hx,hy,w,hw,h⟩)))
    have hv := hs v h₂
    rw [abs_sub_comm] at hv
    linarith only [hs u h₁,hv,abs_sub_le (F u) (F (a*d)) (F v)]
  have h₁ := adjacent_gap hd hz hz' hc hp hpz
  have h₂ := adjacent_gap hd hz hz' hc hq hqz
  rw [abs_sub_comm] at h₂
  change |F p - F q| ≤ _
  linarith only [h₁,h₂,abs_sub_le (F p) (F z) (F q)]

end OracleCount.GridCone
