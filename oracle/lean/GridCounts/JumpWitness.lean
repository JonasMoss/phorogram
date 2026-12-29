module
public import GridCounts.JumpStable
import Mathlib.Tactic

/-! # One stable window controls the target gap

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
If the mean absolute error from a proposed gap is small enough,
some stable sample realizes a gap close to that target. The target
must then be small when the price is small compared with δ.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem jump_witness {u h δ ε μ q : ℝ} {k : ℕ}
    (hu : 0 < u) (hk : 0 < k) (hh : 0 < h) (hε : 0 < ε)
    (hp : h*(μ+ε) ≤ δ)
    (hs : lineLaw.real (nearGap k u (δ*(k*u)*u) (ε*(k*u)*(1/u)^((1:ℝ)/5))) ≤ 1-q)
    (he : (∫ p, |lineBinsGap k u h p - μ*(k*u)*(1/u)^((1:ℝ)/5)| ∂lineLaw) <
      q*(ε*(k*u)*(1/u)^((1:ℝ)/5))) :
    μ ≤ 2*ε := by
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hl : 0 < L := by unfold L; positivity
  let E := nearGap k u (δ*L*u) (ε*L*t)
  have hme : MeasurableSet E := measurableSet_nearGap k hu _ _
  have hec : q ≤ lineLaw.real (Eᶜ) := by
    rw [measureReal_compl hme,probReal_univ]
    change lineLaw.real E ≤ 1-q at hs
    linarith only [hs]
  by_contra! hm
  apply he.not_ge
  refine (mul_le_mul_of_nonneg_right hec (show 0 ≤ ε*L*t by positivity)).trans ?_
  rw [← smul_eq_mul,← integral_indicator_const _ hme.compl]
  refine integral_mono ((integrable_const _).indicator hme.compl)
    ((integrable_lineBinsGap hk hu h).sub (integrable_const (μ*L*t))).abs ?_
  intro p
  by_cases hn : p ∈ Eᶜ
  · rw [indicator_of_mem hn]
    by_contra! hdev
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hdev
    apply hn
    refine nearGap_of_lineBinsGap hk hu hh ?_ ?_
    · linarith only [hlo,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm hl) ht]
    · have hbd : lineBinsGap k u h p ≤ (μ+ε)*L*t := by linarith only [hhi]
      have hprice : 0 ≤ linePrice u h := by unfold linePrice; positivity
      refine (mul_le_mul_of_nonneg_left hbd hprice).trans ?_
      unfold t
      rw [linePrice_window hu]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hl.le) hu.le
  · rw [indicator_of_notMem hn]
    exact abs_nonneg _

end OracleCount.GridCone
