module
public import GridCounts.LongGuard
public import GridCounts.LongTiles
import Mathlib.Tactic

/-! # Guarded windows on each steep interval

For oracle/notes/ratio-one-general.md, §§2–3. One rounded physical
width d works for every steep interval and every offset. Use a margin
of 2ζ for placing the windows and retain the inner margin ζ for guards.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure SteepTiling (n : ℕ) (T G a δ ζ R d l r : ℝ) (f : ℝ → ℝ) where
  k : ℕ
  W : Fin k → SampleWindow n T G a δ R f
  ordered : ∀ i j, i < j → (W i).U ≤ (W j).L
  guard : ∀ i, (W i).Guarded ζ
  width : ∀ i, (W i).U - (W i).L = d
  buffer : ∀ i, T*((W i).B-(W i).A) = 2*log (n:ℝ)^2
  inside : ∀ i, l+2*ζ ≤ (W i).L ∧ (W i).U ≤ r-2*ζ
  cover : Icc (l+2*ζ+1/G) (r-2*ζ-d) ⊆ ⋃ i, Icc (W i).L (W i).U

theorem sample_steep_tiles {T G : ℕ → ℝ} {f : ℝ → ℝ} {δ ζ R : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (h : SampleRegime T G)
    (hd : 0 < δ) (hz : 0 < ζ) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/T n ≤ d ∧ d ≤ 2*R/T n+1/G n ∧ d ≤ ζ ∧
      ∀ a l r, 0 ≤ l → r ≤ 1 → SteepOn l r δ f →
        Nonempty (SteepTiling n (T n) (G n) a δ ζ R d l r f) := by
  filter_upwards [guarded_sites hf h hd hz hR,long_guard_scales h hR hz] with n hv hs
  obtain ⟨ht,hh,_,hb,hw⟩ := hs
  obtain ⟨d,hm,hl,hu⟩ := long_grid_right 0 (2*R/T n) hh
  have hp := lt_of_lt_of_le (by positivity) hl
  refine ⟨d,hl,hu,by linarith,?_⟩
  intro a l r h₀ h₁ hf'
  obtain ⟨k,L,hm',ho,hc⟩ := long_grid_tiles hh hp hm a (l+2*ζ) (r-2*ζ)
  have hwindows (i : Fin k) := hv h₀ h₁ hf' (hm' i).1 (hm' i).2.1
    (hm' i).2.2.1 (hm' i).2.2.2 (by simpa using hl) (by simpa using hu)
  choose W hL hU hg he using hwindows
  refine ⟨⟨k,W,?_,hg,?_,he,?_,?_⟩⟩
  · intro i j hij
    rw [hU,hL]
    exact ho i j hij
  · intro i
    rw [hU,hL,add_sub_cancel_left]
  · intro i
    rw [hU,hL]
    exact (hm' i).2.2
  · simpa only [hL,hU] using hc

end OracleCount.GridCone
