module
public import Penalised.FastScanMarkScale
public import Penalised.FastScanMarkTail
public import Penalised.FastScanCore
import Mathlib.Tactic

/-! A uniform bound on the conditioned scan probability for all
unit-horizon marks in a growing Gaussian truncation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMarkBound
open Filter Topology Set Real ScanRebuild ScanMarkScale ScanMarkTail ScanBlocks

def ends (L T : ℝ) (p : Mark) :=
  ScanRescale.scaledEnds L 0 (stretch T p).1 (stretch T p).2.1

theorem norm_eq {L T : ℝ} (hL : 0 < L) (ht : 0 < T) (p : Mark) :
    ‖ends L T p‖ = √(L*T) * ScanMarkTail.size p := by
  have he (a : ℝ) : ‖ScanJoin.axis a‖ = |a| := by
    simp [ScanJoin.axis,Prod.norm_def,Real.norm_eq_abs]
  rw [ends,ScanRescale.scaledEnds,Prod.norm_def]
  simp only [he,stretch,ScanMarkTail.size,zero_sub,← mul_sub,abs_mul,abs_neg,
    abs_of_nonneg (sqrt_nonneg _),sqrt_mul hL.le]
  rw [mul_max_of_nonneg _ _ (mul_nonneg (sqrt_nonneg _) (sqrt_pos.mpr ht).le),
    mul_assoc,mul_assoc]

theorem uniform {L x o C T B : ℕ → ℝ} {c : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (ht : ∀ n, 0 < T n) (ho : ∀ n, 0 ≤ o n)
    (hv : Tendsto (fun n => √(L n*T n)*√(8*x n)/B n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ p : Mark, p.2.2 ∈ Ioo 0 1 → ScanMarkTail.size p ≤ √(8*x n) →
      ScanCore.prob (L n) (x n) (o n + T n*p.2.2) (C n) (L n*(T n*p.2.2))
        (L n*(T n-T n*p.2.2)) (ends (L n) (T n) p) (B n) / rare (x n) < 16*cStar/c^2 + 1 := by
  by_contra h
  have hf := not_eventually.mp h
  push Not at hf
  have sub {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
      ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧ ∀ n, P (ns n) :=
    subseq_forall_of_frequently (p := P) tendsto_id h
  obtain ⟨ns,hns,hn⟩ := sub hf
  choose p hp hsize hbad using hn
  let z := fun n => o (ns n) + T (ns n)*(p n).2.2
  let S := fun n => L (ns n)*(T (ns n)*(p n).2.2)
  let D := fun n => L (ns n)*(T (ns n)-T (ns n)*(p n).2.2)
  let v := fun n => ends (L (ns n)) (T (ns n)) (p n)
  have hz : ∀ᶠ n in atTop, 0 ≤ S n ∧ S n ≤ L (ns n)*z n := by
    filter_upwards [hns.eventually (hL.eventually (eventually_ge_atTop 0))] with n hL'
    exact ⟨mul_nonneg hL' (mul_nonneg (ht _).le (hp n).1.le),
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ho _)) hL'⟩
  have he : Tendsto (fun n => ‖v n‖ / B (ns n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hv.comp hns) ?_ ?_
    · filter_upwards [hns.eventually (hb.eventually (eventually_ge_atTop 0))] with n hb'
      exact div_nonneg (norm_nonneg _) hb'
    filter_upwards [hns.eventually (hL.eventually (eventually_gt_atTop 0)),
      hns.eventually (hb.eventually (eventually_ge_atTop 0))] with n hL' hb'
    unfold v
    rw [norm_eq hL' (ht _)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsize n) (sqrt_nonneg _)) hb'
  obtain ⟨n,hn⟩ := (ScanCore.all_positions (z := z) (S := S) (T := D) (v := v)
    (hL.comp hns) (hx.comp hns) (hs.comp hns) hc (hC.comp hns) (hb.comp hns) hz he
    (lt_add_one _)).exists
  exact (not_lt.mpr (hbad n)) hn

end OracleCount.Penalised.Extreme.Fast.ScanMarkBound
