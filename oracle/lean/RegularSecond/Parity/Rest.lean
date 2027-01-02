module
public import RegularSecond.Parity.RestFew
public import RegularSecond.Parity.RestMean
public import RegularSecond.LineSpline.Reduce
public import RegularSecond.LineGap.Interface

/-! # Uniform deterministic remainder for the plain criterion

The population spline has the required slope bound. The finite-sample
correction for the missing off-diagonal pairs is small uniformly on the
menu. Only the wave term needs an exceptional set. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {f f' v p : ℝ → ℝ} {C c η h δ : ℝ} {n m : ℕ} {k : ℝ → ℝ → ℝ}
open Spline (Ord ord_small allMean mean_sq mean_abs)

private theorem mean_bound (D : LineSpline.Dens U f v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Ker U (gap4 c n) k → ∀ m ∈ menu n,
      |allMean (law f) (dq k (1 / m)) / n| ≤ 2 * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) := by
  have hp := D.prob
  let F := LineSpline.top v
  have hF := top_pos v
  filter_upwards [nums D hc, ord_small (√(F * (48 * 1 ^ 2 * c⁻¹ ^ 3)) * 1)
    (a := (1 / 12 + 2 / 100) / 2 + -1) (b := -(5 / 6 + 1 / 100)) (ε := 2)
    (by norm_num) (by norm_num)] with n O hB k K m hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hm0, hmi⟩ := O.menu m hm
  let h := 1 / (m:ℝ)
  have hh : 0 < h := by unfold h; positivity
  let R := F * (48 * h ^ 2 / gap4 c n ^ 3)
  have B := dq_bdd K D.dom O.pos hh D
  have h1 : |allMean (law f) (dq k h)| ≤ √R :=
    mean_abs fun x => abs_le_sqrt ((mean_sq (B.sec x) (B.sup x)).1.trans (B.row x))
  have h2 : Ord n R (F * (48 * 1 ^ 2 * c⁻¹ ^ 3)) (1 / 12 + 2 / 100) := by
    unfold R h
    rw [one_div, div_eq_mul_inv, ← inv_pow]
    exact ((Ord.const hF.le).mul hn (((Ord.const (by norm_num : (0:ℝ) ≤ 48)).mul hn
      (hmi.pow hn 2)).mul hn (O.di.pow hn 3))).mono hn1 (by norm_num)
  have h3 : Ord n (n:ℝ)⁻¹ 1 (-1) := by
    simpa using Ord.inv hn one_pos (x := (n:ℝ)) (a := 1) (by simp)
  rw [abs_div, abs_of_pos hn, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (hB _ ((h2.sqrt hn).mul hn h3))

private theorem population_fine (D : LineSpline.Dens U f v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Ker U (gap4 c n) k → ∀ p, Proj U (gap4 c n) f p →
      ∃ d, Fine U f v c 0 n p d (fun m => -(allMean (law f) (dq k (1 / m)) / n)) := by
  have hC := D.mod.pos
  filter_upwards [nums D hc, mean_bound D hc, ord_small (96 * C * c)
    (a := -(1 / 4)) (b := -(1 / 4) + 1 / 100) (ε := 1) (by norm_num) one_pos]
    with n O hm hh k K p H
  obtain ⟨d, E, hd⟩ := exists_err D O.pos O.le H.spl
  refine ⟨d, E, ?_, fun m h => by simpa using hm k K m h⟩
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  have hδ := O.pos
  have h1 := H.err_sq D hδ O.le
  have h2 : ∫ x, d x ^ 2 ≤ 96 * C * gap4 c n := by
    refine hd.trans ?_
    calc _ ≤ 24 / gap4 c n ^ 2 * (2 * C * gap4 c n ^ 3 + 2 * C * gap4 c n ^ 3) := by gcongr
         _ = _ := by field_simp; ring
  refine sqrt_le_iff.mpr ⟨by positivity, h2.trans ?_⟩
  rw [← rpow_natCast, ← rpow_mul hn.le]
  have h3 := hh _ (((Ord.const (show 0 ≤ 96 * C by positivity)).mul hn O.d).mono
    (by exact_mod_cast O.one) (by norm_num))
  convert h3 using 1
  norm_num

private theorem base_cut (P : Pair Ω U) (hf : LineH1 Ω f f') (H : SplineKernel Ω δ k)
    {X : Fin n → ℝ} (hX : ∀ i, X i ∈ U) :
    base f (linePilot k X) X = base (U.indicator f) (linePilot (cut U k) X) X := by
  have hfe := P.ae_eq (f := f) fun x hx => (hf.outside x hx).1
  have h : ∀ᵐ x, ∀ i : Fin n, cut U k x (X i) = k x (X i) := ae_all_iff.mpr fun i => cut_ae P H (hX i)
  unfold base
  congr 1
  · apply integral_congr_ae
    filter_upwards [h, hfe] with x hx hf
    simp only [linePilot, hx, hf]
  · congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [linePilot, indicator_of_mem (hX i), fun j => cut_in (k := k) (hX i) (hX j)]

/-- After centering the score error, the diagonal is the only term that
can exceed the gap scale outside m₀^0.51 exceptional integers. -/
theorem remainder (P : Pair Ω U) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k, SplineKernel Ω (gap4 c n) k →
    ∃ (S : Finset ℕ) (a : ℝ), (S.card : ℝ) ≤ lineCount f' n ^ (51 / 100 : ℝ) ∧
      ∀ m : ℕ, |(m:ℝ) - lineCount f' n| ≤ lineCount f' n ^ (3 / 4 + 1 / 100 : ℝ) → m ∉ S →
        |drift f k n m - 2 * ((∫ x, f x * dq (cut U k) (1 / m) x x) / n) - a| ≤
          η * LineGap.gapScale f' n := by
  obtain ⟨v, C, D, hv⟩ := exists_dens P hf hs
  let g := U.indicator f
  have hg : g =ᵐ[volume] f := P.ae_eq fun x hx => (hf.outside x hx).1
  filter_upwards [nums D hc, exceptional_card D hc, population_fine D hc, off_exceptional D hc hη,
    window_near D.energy_pos (by norm_num : (1 / 100 : ℝ) < 1 / 4)] with n O hb hF hE hW k H
  let q := cut U k
  have K := ker_cut P O.pos H
  obtain ⟨p, hp, ho⟩ := exists_proj P O.pos D.h1.sq
  have hp' : Proj U (gap4 c n) g p := ⟨hp, ho⟩
  obtain ⟨d, F⟩ := hF q K p hp'
  have hM := (pr_count v n).trans (LineSpline.count_congr hv n)
  refine ⟨exceptional v C c n, sig v d (gap4 c n) / (6 * bestCount (LineSpline.pr v) n ^ 2),
    by rwa [← hM], fun m hm he => ?_⟩
  have hw : m ∈ window (LineSpline.pr v) (1 / 100) n := mem_window.mpr (by rwa [hM])
  have hm0 := (O.menu m (O.close m (hW m hw)).1).1
  have h1 : drift f k n m = drift g q n m := by
    rw [drift, drift, ← LineSpline.law_congr hg]
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem n] with X hX
    rw [crit_cut P H hX, ← LineSpline.loss_congr hg, base_cut P hf H hX]
  have h2 : (∫ x, f x * dq q (1 / m) x x) = ∫ x, g x * dq q (1 / m) x x :=
    integral_congr_ae (hg.mono fun x hx => by simp only [hx])
  have h3 : LineGap.gapScale f' n = Gap.gapScale (LineSpline.pr v) n := by
    rw [LineGap.gapScale, Gap.gapScale, hM]
  unfold q at h1 h2
  rw [h1, h3, drift_eq D K hp' O.pos O.one hm0, h2]
  have h4 := hE _ _ _ F m hw he
  unfold exc at h4
  convert h4 using 2
  ring

end OracleCount.RegularSecond.Parity
