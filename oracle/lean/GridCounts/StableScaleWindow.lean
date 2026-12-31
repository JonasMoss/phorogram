module
public import GridCounts.StableScalePair
import Mathlib.Tactic

/-! # A whole price interval with small zero-price loss

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Given a desired relative width, choose h from a fixed geometric list.
For all b in [r h,h/2] every pair within a small multiple of b L u of
the two signed minima has small zero-price excess even on that scale.
All such pairs have essentially the same count difference.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {n : ℕ} {u h ρ ε r b : ℝ} {p : Path × Path}

theorem scaleLoss_pair (hn : 0 < n) (hu : 0 < u) (hh : 0 < h)
    (hr : 0 < r) (hε : 0 < ε)
    (hp : scaleLoss n u h ρ p ≤ (r*ε/2)*((n:ℝ)*u*(1/u)^((1:ℝ)/5)))
    (hb : b ∈ Icc (r*h) (h/2)) {x y : ℕ → ℝ} {j m : ℕ}
    (hy : pairNear n u p b (b*(ε/4)*((n:ℝ)*u)*u) x j y m) :
    let L := (n:ℝ)*u
    let t := (1/u)^((1:ℝ)/5)
    pairExcess n u p x j y m ≤ b*ε*L*u ∧
      |((j:ℝ)-m) - lineBinsGap n u h p| ≤ ε*L*t := by
  intro L t
  have hb₀ := (mul_pos hr hh).trans_le hb.1
  have hm := hy.scale (h:=h) hn hu hb₀.le (by linarith only [hb.2]) ρ
  have hc : linePrice u h * scaleLoss n u h ρ p ≤ b*(ε/2)*L*u := by
    refine (mul_le_mul_of_nonneg_left hp (by unfold linePrice; positivity)).trans ?_
    rw [show r*ε/2*(↑n*u*(1/u)^((1:ℝ)/5)) = r*ε/2*L*(1/u)^((1:ℝ)/5) by
      unfold L; ring,linePrice_window hu]
    have hl : 0 < L := by unfold L; positivity
    linarith only [mul_le_mul_of_nonneg_right hb.1 (by positivity : 0 ≤ ε*L*u)]
  have hv : 0 < linePrice u b := by unfold linePrice; positivity
  have hl : 0 < L := by unfold L; positivity
  have hw : 0 ≤ b*ε*L*u := by positivity
  constructor
  · unfold L at *
    linarith only [hm.2.1,hc]
  refine le_of_mul_le_mul_left ?_ hv
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv]
  unfold t
  rw [linePrice_window hu]
  unfold L at *
  linarith only [hm.2.2,hc,hw]

theorem stable_scale_pair {ε q r : ℝ} (hε : 0 < ε) (hq : 0 < q) (hr : 0 < r) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) (min r 1), ∃ N : ℕ,
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → 1 ≤ (n:ℝ)*u →
      ∀ a ∈ Set.Ioc (0:ℝ) 1, ∃ i < N,
        let h := ρ^i*a
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ b ∈ Icc (r*h) (h/2), ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄,
            pairNear n u p b (b*(ε/4)*L*u) x j y m →
            pairExcess n u p x j y m ≤ b*ε*L*u ∧
              |((j:ℝ)-m) - lineBinsGap n u h p| ≤ ε*L*t := by
  obtain ⟨ρ,hρ,N,hw⟩ := stable_scale_pick (show 0 < r*ε/2 by positivity) hq hr
  refine ⟨ρ,hρ,N,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu n hn hl a ha
  obtain ⟨i,hi,he⟩ := hw n hn hl a ha
  refine ⟨i,hi,?_⟩
  intro h L t
  refine ⟨_,he,?_⟩
  intro p hp b hb x j y m hy
  exact scaleLoss_pair hn hu (mul_pos (pow_pos hρ.1 i) ha.1) hr hε
    (show scaleLoss n u h ρ p ≤ _ from not_lt.mp hp) hb hy

end OracleCount.GridCone
