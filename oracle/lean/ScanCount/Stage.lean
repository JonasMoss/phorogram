import ScanCount.Upper
import ShortBins.Fit
import Mathlib.Tactic

/-! # The fits of a rule at one sample size -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber CountCurve
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain los rel exc fit_chain)

variable {f₀ g : ℝ → ℝ} {c₁ F K P η d w τ : ℝ} {n : ℕ} {Y : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

/-- What is used at one sample size. -/
structure Stage (f₀ g : ℝ → ℝ) (c₁ F K P η d w : ℝ) (n : ℕ) (Y : (Fin n → ℝ) → ℝ) : Prop where
  h1 : H1Density f₀
  reg : Reg (ext f₀) g c₁ F K
  η_pos : 0 < η
  η_half : η ≤ 1/4
  n_pos : 0 < n
  w_pos : 0 < w
  d_one : 1 ≤ d
  cap : 1/w ≤ n
  Y0 : ∀ X, 0 ≤ Y X
  Yi : Integrable Y (sampleLaw f₀ n)
  Ym : ∫ X, Y X ∂sampleLaw f₀ n ≤ η
  facts : ∀ᵐ X ∂sampleLaw f₀ n, Facts (ext f₀) g F P η d w X (Y X)

/-- The loss of the fit with k bins in units of 1/d². -/
def lo (f₀ : ℝ → ℝ) (d : ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (k : Numbers w)
    (X : Fin n → ℝ) : ℝ := los f₀ (1/d^2) c k X

/-- The perfect correction in units of 1/d², less a part common to all k. -/
def gp (f₀ : ℝ → ℝ) (d : ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (k : Numbers w) : ℝ :=
  ∫ X, (lo f₀ d c k X - su (ext f₀) d (c k) X) ∂sampleLaw f₀ n

theorem ext_law (h : H1Density f₀) (n : ℕ) : sampleLaw (ext f₀) n = sampleLaw f₀ n := by
  rw [sampleLaw, sampleLaw, h.law_ext]

variable (S : Stage f₀ g c₁ F K P η d w n Y)
include S

theorem Stage.d_pos : 0 < d := by linarith [S.d_one]

theorem Stage.list (hc : Fits w τ c) (k : Numbers w) (X : Fin n → ℝ) : ∃ l, Best X w τ l ∧ l.length = k ∧
    su (ext f₀) d (c k) X = rr (ext f₀) X d l ∧
    lo f₀ d c k X = bb (ext f₀) d l + nn (ext f₀) X d l := by
  have hd := S.d_pos
  obtain ⟨l, l1, l2, l3, l4⟩ := near_list S.reg.dens.cont S.n_pos S.w_pos (hc.near k X) d
  obtain ⟨m, m1, m2, m3⟩ := ShortBins.of_cuts (hc.near k X).wide
  have hC := (hc.near k X).wide.cuts S.w_pos
  refine ⟨l, l1, l2, l3, ?_⟩
  have e : histLoss f₀ X (cutBins (c k X)) =
      ShortBins.total (ShortBins.bias (ext f₀)) l + ShortBins.total (ShortBins.noise (ext f₀) X) l := by
    rw [loss_split S.h1 hC X, ← l4, ← l4, ← stepLoss_ext hC (CountCurve.avg f₀ (c k X)), stepLoss]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ShortBins.bias, SharpRisk.bias]
      rw [CountCurve.prim_ext (hC.mem _), CountCurve.prim_ext (hC.mem _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [CountCurve.avg]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ShortBins.noise, massErr]
      rw [CountCurve.prim_ext (hC.mem _), CountCurve.prim_ext (hC.mem _)]
  rw [lo, los, listLoss, e, bb, nn]; field_simp

theorem Stage.lo_int (hc : Fits w τ c) (k : Numbers w) : Integrable (lo f₀ d c k) (sampleLaw f₀ n) :=
  have := S.d_pos
  ShortBins.los_int S.h1 S.w_pos (by positivity) hc k

theorem Stage.su_int (hc : Fits w τ c) (k : Numbers w) :
    Integrable (su (ext f₀) d (c k)) (sampleLaw f₀ n) := by
  have := (S.reg.su_int (d := d) S.n_pos S.w_pos S.cap (hc.meas k) (hc.near k)).2
  rwa [ext_law S.h1] at this

theorem Stage.crit (hc : Fits w τ c) {κ : (Fin n → ℝ) → Numbers w} (hκ : PerfectChoice f₀ c κ)
    (X : Fin n → ℝ) (k : Numbers w) :
    su (ext f₀) d (c (κ X)) X + gp f₀ d c (κ X) ≤ su (ext f₀) d (c k) X + gp f₀ d c k := by
  have hd := S.d_pos
  have hr : 0 < 1/d^2 := by positivity
  have hprob := sampleLaw_prob S.h1 n
  have h1 := ShortBins.perfect_rel S.h1 S.w_pos hr hc hκ X k
  have hcom : Integrable (com (ext f₀)) (sampleLaw f₀ n) :=
    Integrable.of_bound (com_meas S.reg.cut1_meas).aestronglyMeasurable _ (ae_of_all _ (S.reg.com_bound S.n_pos))
  have e (k : Numbers w) (X) : su (ext f₀) d (c k) X = rel f₀ (1/d^2) c k X + 2*d^2*com (ext f₀) X := by
    unfold su zc ShortBins.minus rel ShortBins.sq2; field_simp; ring
  have e2 (k : Numbers w) : gp f₀ d c k = exc f₀ (1/d^2) c k - ∫ X, 2*d^2*com (ext f₀) X ∂sampleLaw f₀ n := by
    rw [gp, exc, ← integral_sub (f := fun X => los f₀ (1/d^2) c k X - rel f₀ (1/d^2) c k X)
      (g := fun X => 2*d^2*com (ext f₀) X) ((ShortBins.los_int S.h1 S.w_pos hr hc k).sub
      (ShortBins.rel_int S.h1 S.w_pos hr hc k)) (hcom.const_mul _)]
    congr 1; funext X
    rw [e, lo]; ring
  rw [e, e, e2, e2]
  linarith

theorem Stage.pos (k : Numbers w) : 0 < ((k:ℕ):ℝ)/d := by
  have := S.d_pos
  have : (0:ℝ) < ((k:ℕ):ℝ) := by exact_mod_cast k.2.1
  positivity

theorem Stage.lo_top (hc : Fits w τ c) (hτ : d^2*τ ≤ 1) : ∀ᵐ X ∂sampleLaw f₀ n, ∀ k : Numbers w,
    lo f₀ d c k X ≤ 3*K^2/(((k:ℕ):ℝ)/d)^2 + 3*(F+1)*(((k:ℕ):ℝ)/d) + 7 + 8*Y X := by
  filter_upwards [S.facts] with X hX k
  obtain ⟨l, l1, l2, l3, l4⟩ := S.list hc k X
  have := S.reg.loss_top hX S.η_pos (by linarith [S.η_half]) (S.Y0 X) S.n_pos S.w_pos S.d_pos l1 hτ
    (by rw [l2]; exact k.2.1)
  rw [l4]; rwa [l2] at this

theorem Stage.lo_mean (hc : Fits w τ c) (hτ : d^2*τ ≤ 1) (k : Numbers w) : ∫ X, lo f₀ d c k X ∂sampleLaw f₀ n ≤
    3*K^2/(((k:ℕ):ℝ)/d)^2 + 3*(F+1)*(((k:ℕ):ℝ)/d) + 9 := by
  have hprob := sampleLaw_prob S.h1 n
  have h1 := integral_mono_ae (S.lo_int hc k) ((integrable_const _).add (S.Yi.const_mul 8)) (by
    filter_upwards [S.lo_top hc hτ] with X hX
    exact hX k)
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_const _) (S.Yi.const_mul 8), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith [S.Ym, S.η_half]

/-- The loss against the score. -/
theorem Stage.lo_su (hc : Fits w τ c) : ∀ᵐ X ∂sampleLaw f₀ n, ∀ k : Numbers w,
    0 ≤ lo f₀ d c k X ∧ -su (ext f₀) d (c k) X - η - Y X ≤ lo f₀ d c k X ∧
      -2*su (ext f₀) d (c k) X - η - Y X ≤ lo f₀ d c k X - su (ext f₀) d (c k) X ∧
      -(η*lo f₀ d c k X) - η - Y X ≤ lo f₀ d c k X - su (ext f₀) d (c k) X := by
  filter_upwards [S.facts] with X hX k
  obtain ⟨l, l1, l2, l3, l4⟩ := S.list hc k X
  have b0 := S.reg.bb_nonneg S.w_pos l1.chain d
  have n0 := S.reg.nn_nonneg (X := X) S.w_pos l1.chain d
  have h1 := hX.loss_low (by linarith [S.η_half]) l1.chain b0
  have h2 := abs_le.mp (hX.cross l l1.chain)
  have h3 := rr_eq (ext f₀) X d l
  have h4 := mul_nonneg S.η_pos.le n0
  rw [l3, l4]
  refine ⟨by linarith, h1.1, by linarith [h1.2], by rw [mul_add]; linarith⟩

theorem Stage.gp_low (hc : Fits w τ c) (k : Numbers w) :
    2*(-∫ X, su (ext f₀) d (c k) X ∂sampleLaw f₀ n) - 1 ≤ gp f₀ d c k ∧
      -(η*∫ X, lo f₀ d c k X ∂sampleLaw f₀ n) - 1 ≤ gp f₀ d c k := by
  have hprob := sampleLaw_prob S.h1 n
  have i1 := S.lo_int hc k
  have i2 := S.su_int hc k
  constructor
  · have h1 := integral_mono_ae (((i2.const_mul (-2)).sub (integrable_const η)).sub S.Yi) (i1.sub i2) (by
      filter_upwards [S.lo_su hc] with X hX
      exact (hX k).2.2.1)
    have a1 := integral_sub ((i2.const_mul (-2)).sub (integrable_const (μ := sampleLaw f₀ n) η)) S.Yi
    have a2 := integral_sub (i2.const_mul (-2)) (integrable_const (μ := sampleLaw f₀ n) η)
    simp only [Pi.sub_apply] at h1 a1 a2
    rw [a1, a2, integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    unfold gp
    linarith [S.Ym, S.η_half]
  · have h1 := integral_mono_ae (((i1.const_mul (-η)).sub (integrable_const η)).sub S.Yi) (i1.sub i2) (by
      filter_upwards [S.lo_su hc] with X hX
      have := (hX k).2.2.2
      simp only [Pi.sub_apply]; linarith)
    have a1 := integral_sub ((i1.const_mul (-η)).sub (integrable_const (μ := sampleLaw f₀ n) η)) S.Yi
    have a2 := integral_sub (i1.const_mul (-η)) (integrable_const (μ := sampleLaw f₀ n) η)
    simp only [Pi.sub_apply] at h1 a1 a2
    rw [a1, a2, integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    unfold gp
    linarith [S.Ym, S.η_half]

theorem Stage.gp_top (hc : Fits w τ c) (k : Numbers w) :
    gp f₀ d c k ≤ 2*(∫ X, lo f₀ d c k X ∂sampleLaw f₀ n) + 1 := by
  have hprob := sampleLaw_prob S.h1 n
  have i1 := S.lo_int hc k
  have i2 := S.su_int hc k
  have h1 := integral_mono_ae (i1.sub i2) (((i1.const_mul 2).add (integrable_const η)).add S.Yi) (by
    filter_upwards [S.lo_su hc] with X hX
    have := (hX k).2.1
    simp only [Pi.sub_apply, Pi.add_apply]; linarith)
  have a1 := integral_add ((i1.const_mul 2).add (integrable_const (μ := sampleLaw f₀ n) η)) S.Yi
  have a2 := integral_add (i1.const_mul 2) (integrable_const (μ := sampleLaw f₀ n) η)
  simp only [Pi.sub_apply, Pi.add_apply] at h1 a1 a2
  rw [a1, a2, integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  unfold gp
  linarith [S.Ym, S.η_half]

end OracleCount.ScanCount
