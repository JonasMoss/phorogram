module
public import GridCounts.VisitOscTree
import Mathlib.Tactic

/-! # Oscillations over a knot span

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). A span no wider
than a dyadic cell meets at most two consecutive cells. If the span is
at least half a cell wide, their oscillation bounds give a normalized
increment estimate at the actual endpoints.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem pair_bound {d k j : ℕ} {y z R : ℝ} (g : ℝ → ℝ)
    (hR : 0 ≤ R) (hy : y ∈ Ioc (left d k) (right d k))
    (hz : z ∈ Ioc (left d k) (right d k)) (hyz : y ≤ z) (hu : z-y ≤ width (d+j))
    (h : ∀ l ∈ descendants k j, ∀ t ∈ Icc (left (d+j) l) (right (d+j) l),
      |g t - g (left (d+j) l)| ≤ R) :
    |g z-g y| ≤ 3*R := by
  have hmem {x : ℝ} (hx : x ∈ Ioc (left d k) (right d k)) :
      cellOf (d+j) x ∈ descendants k j := by
    rw [mem_descendants,cellOf_div (by omega) ((left_nonneg _ _).trans_lt hx.1),
      Nat.add_sub_cancel,cellOf_eq hx]
  let l := cellOf (d+j) y
  have h₁ : y ∈ Ioc (left (d+j) l) (right (d+j) l) :=
    cellOf_mem ((left_nonneg _ _).trans_lt hy.1)
  have h₂ := h l (hmem hy)
  have h₃ := h₂ y (Ioc_subset_Icc_self h₁)
  have h₄ : |g z - g (left (d+j) l)| ≤ 2*R := by
    rcases le_or_gt z (right (d+j) l) with ha|ha
    · exact (h₂ z ⟨h₁.1.le.trans hyz,ha⟩).trans (by linarith)
    have hb : z ∈ Ioc (left (d+j) (l+1)) (right (d+j) (l+1)) := by
      refine ⟨ha,?_⟩
      have hc : y ≤ left (d+j) (l+1) := h₁.2
      linarith only [hu,hc,right_sub_left (d+j) (l+1)]
    have hm := hmem hz
    rw [cellOf_eq hb] at hm
    have h₅ := h (l+1) hm z (Ioc_subset_Icc_self hb)
    have h₆ := h₂ _ (right_mem_Icc.mpr (left_lt_right _ _).le)
    exact (abs_sub_le _ (g (left (d+j) (l+1))) _).trans
      ((add_le_add h₅ h₆).trans_eq (two_mul R).symm)
  exact (abs_sub_le _ (g (left (d+j) l)) _).trans
    ((add_le_add h₄ ((abs_sub_comm _ _).le.trans h₃)).trans_eq (by ring))

theorem visit_batchZ_shift {n : ℕ} {T : ℝ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (w : Batch) {y : ℝ} (hy : 0 ≤ y) :
    (countIn (Ioc 0 y) w:ℝ)-n*y = T*(batchZ n T w (T*y)-batchZ n T w 0) := by
  rw [batchZ_inc hT hn (mul_nonneg hT.le hy),zone,zero_div,mul_div_cancel_left₀ _ hT.ne',
    mul_div_cancel₀ _ hT.ne',hn]
  ring

theorem visit_oscillation_pair :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d k J : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 → 1 ≤ d → k < 2^d →
      1 ≤ (n:ℝ)*width (d+J) →
      ∃ W : (Fin n → ℝ) → ℝ, Measurable W ∧ (∀ X, 0 ≤ W X) ∧
        Integrable (fun X => W X ^ 32) (iidLaw linearLaw n) ∧
        (∫ X, W X ^ 32 ∂iidLaw linearLaw n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ j ≤ J,
          ∀ y ∈ Ioc (left d k) (right d k), ∀ z ∈ Ioc (left d k) (right d k),
          width (d+j)/2 ≤ z-y → z-y ≤ width (d+j) →
          |((countIn (Ioc 0 z) (sampleTimes n X):ℝ)-n*z) -
           ((countIn (Ioc 0 y) (sampleTimes n X):ℝ)-n*y)| ≤
            (6*(41/40:ℝ)^j*W X)*√((n:ℝ)*(z-y)) := by
  obtain ⟨A,hA,h⟩ := visit_oscillation_tree
  refine ⟨A,hA,?_⟩
  intro n d k J T hT hn hd hk hJ
  obtain ⟨W,hW,hW₀,hi,hb,hae⟩ := h n d k J T hT hn hd hk hJ
  refine ⟨W,hW,hW₀,hi,hb,?_⟩
  filter_upwards [hae] with X hX j hj y hy z hz hl hu
  have hpos : 0 < z-y := (half_pos (width_pos _)).trans_le hl
  let R := (41/40:ℝ)^j * W X
  have hR : 0 ≤ R := mul_nonneg (by positivity) (hW₀ X)
  have hh := pair_bound (j := j) (fun t => batchZ n T (sampleTimes n X) (T*t))
    (mul_nonneg hR (sqrt_nonneg (T*width (d+j)))) hy hz (sub_pos.mp hpos).le hu (hX j hj)
  have hs : T*√(T*width (d+j)) ≤ 2*√((n:ℝ)*(z-y)) := by
    rw [← sqrt_sq hT.le,← sqrt_mul (sq_nonneg _),sqrt_sq hT.le,hn,
      show (2:ℝ) = √4 by norm_num,← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ T^3),
      mul_pos (by positivity : 0 < T^3) hpos]
  rw [visit_batchZ_shift hT hn _ ((left_nonneg _ _).trans hz.1.le),
    visit_batchZ_shift hT hn _ ((left_nonneg _ _).trans hy.1.le),
    ← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hT]
  refine (mul_le_mul_of_nonneg_left hh hT.le).trans ?_
  calc
    _ = 3*R*(T*√(T*width (d+j))) := by ring
    _ ≤ 3*R*(2*√((n:ℝ)*(z-y))) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by unfold R; ring

end OracleCount.GridCone
