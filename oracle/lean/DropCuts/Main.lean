module
public import DropCuts.Lower
import Mathlib.Tactic

/-! # Dropping cuts from a cheap least squares fit

Λ = 2 log(1/d) for the least width d. For prices up to Λ/2 + b log Λ with b < 3/2 the best partition
that uses only cuts of the fit has the risk C·L of the best partition of all, to first order. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth SharpRisk BrownianC

variable {W : Path} {ε d p L : ℝ} {l : List Bin}

/-- The least risk after dropping cuts of l, with the truth known. -/
def dropRisk (L : ℝ) (W : Path) (l : List Bin) : ℝ := sInf {r | ∃ l', Drops L l l' ∧ total (risk W 1) l' = r}

theorem exists_fit (hd : 0 < d) (hL : d ≤ L) (p : ℝ) (W : Path) : ∃ l, IsFit d p L W l := by
  obtain ⟨l,h1,h2⟩ := best_attained' hd hL p 0 W
  exact ⟨l,h1,fun k hk => h2.trans_le (best_le hd hL p 0 W hk)⟩

theorem dropRisk_between (h : IsFit d p L W l) (hd : 0 < d) {y : ℝ} (hy : ∃ l', Drops L l l' ∧ total (risk W 1) l' ≤ y) :
    pinOpt L W ≤ dropRisk L W l ∧ dropRisk L W l ≤ y := by
  obtain ⟨l',h1,h2⟩ := hy
  constructor
  · refine le_csInf ⟨_,l',h1,rfl⟩ ?_
    rintro _ ⟨k,hk,rfl⟩
    exact pin_le_risk hk
  · have hb : BddBelow {r | ∃ l', Drops L l l' ∧ total (risk W 1) l' = r} := by
      refine ⟨pinOpt L W,?_⟩
      rintro _ ⟨k,hk,rfl⟩
      exact pin_le_risk hk
    exact (csInf_le hb ⟨l',h1,rfl⟩).trans h2

/-- **Dropping cuts reaches the constant of the best partition.** The bound η serves for all widths and
prices, and G for all fits. -/
theorem drop_l1 (hε : 0 < ε) : ∃ η > 0, ∀ d p : ℝ, 0 < d → 0 ≤ p → d*Real.exp p ≤ η*√(1+p)^3 →
    ∀ᶠ L : ℝ in atTop, ∃ G : Path → ℝ, Integrable G wiener ∧ ∫ W, G W ∂wiener ≤ ε ∧
      ∀ W l, IsFit d p L W l → |dropRisk L W l/L-sharpC| ≤ G W := by
  obtain ⟨η,hη,h⟩ := drop_upper (show 0 < ε/4 by linarith)
  refine ⟨η,hη,fun d p hd hp hdp => ?_⟩
  filter_upwards [h d p hd hp hdp,pin_l1 (show 0 < ε/4 by linarith),eventually_gt_atTop 0]
    with L ⟨Y,iY,mY,hY⟩ ⟨iP,mP⟩ hL
  have iA : Integrable (fun W : Path => |pinOpt L W-sharpC*L|) wiener := (iP.sub (integrable_const _)).abs
  have iB : Integrable (fun W : Path => Y W-pinOpt L W) wiener := iY.sub iP
  have iG : Integrable (fun W : Path => |pinOpt L W-sharpC*L|+(Y W-pinOpt L W)) wiener := iA.add iB
  refine ⟨fun W => (|pinOpt L W-sharpC*L|+(Y W-pinOpt L W))/L,iG.div_const L,?_,fun W l hl => ?_⟩
  · rw [integral_div,div_le_iff₀ hL,integral_add iA iB,integral_sub iY iP]
    have := norm_integral_le_integral_norm (μ := wiener) (fun W : Path => pinOpt L W-sharpC*L)
    simp only [Real.norm_eq_abs] at this
    rw [integral_sub iP (integrable_const _)] at this
    simp only [integral_const,probReal_univ,one_smul] at this
    have := (abs_le.mp (this.trans mP)).1
    nlinarith
  · obtain ⟨h1,h2⟩ := dropRisk_between hl hd (hY W l hl)
    rw [show dropRisk L W l/L-sharpC = (dropRisk L W l-sharpC*L)/L by field_simp,abs_div,abs_of_pos hL]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hL.le
    obtain ⟨c1,c2⟩ := abs_le.mp (le_refl |pinOpt L W-sharpC*L|)
    constructor <;> linarith

/-- The size of the prices that are allowed. -/
theorem price_range {b η : ℝ} (hb : b < 3/2) (hη : 0 < η) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p, 0 ≤ p →
    p ≤ (2*Real.log (1/d))/2+b*Real.log (2*Real.log (1/d)) → d*Real.exp p ≤ η*√(1+p)^3 := by
  have hΛ : Tendsto (fun d : ℝ => 2*Real.log (1/d)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop two_pos
  have g1 : Tendsto (fun x : ℝ => x^(-(3/2-b))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
  have g2 : Tendsto (fun x : ℝ => Real.exp (-(x/4))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hΛ.eventually (eventually_gt_atTop 0),
    (g1.comp hΛ).eventually_lt_const (show 0 < η/8 by linarith),(g2.comp hΛ).eventually_lt_const hη]
    with d hd h0 h1 h2 p hp hp'
  have hd : 0 < d := hd
  set x := 2*Real.log (1/d)
  simp only [Function.comp] at h1 h2
  have ed : d = Real.exp (-(x/2)) := by
    simp only [x]
    rw [one_div,Real.log_inv,show -(2*-Real.log d/2) = Real.log d by ring,Real.exp_log hd]
  have hr : 1 ≤ √(1+p) := Real.one_le_sqrt.mpr (by linarith)
  rcases le_or_gt p (x/4) with h|h
  · calc d*Real.exp p ≤ Real.exp (-(x/4)) := by
          rw [ed,← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ η*1 := by linarith
      _ ≤ _ := by gcongr; exact one_le_pow₀ hr
  · have a1 : d*Real.exp p ≤ x^b := by
      rw [Real.rpow_def_of_pos h0,ed,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have a2 : x^b = x^(-(3/2-b))*x^(3/2:ℝ) := by rw [← Real.rpow_add h0]; ring_nf
    have a3 : x^(3/2:ℝ) = √x^3 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul h0.le]; norm_num
    have a4 : √x ≤ 2*√(1+p) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by linarith)]; linarith
    calc d*Real.exp p ≤ x^(-(3/2-b))*√x^3 := by rw [← a3,← a2]; exact a1
      _ ≤ η/8*(2*√(1+p))^3 := by gcongr
      _ = _ := by ring

/-- **Theorem 1 of the note, in the mean.** Λ = 2 log(1/d). For a small least width d and every price up to
Λ/2 + b log Λ with b < 3/2, the best partition from the cuts of an exact fit has risk C·L. -/
theorem drop_cuts {b : ℝ} (hb : b < 3/2) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p, 0 ≤ p →
    p ≤ (2*Real.log (1/d))/2+b*Real.log (2*Real.log (1/d)) →
    ∀ᶠ L : ℝ in atTop, ∃ G : Path → ℝ, Integrable G wiener ∧ ∫ W, G W ∂wiener ≤ ε ∧
      ∀ W l, IsFit d p L W l → |dropRisk L W l/L-sharpC| ≤ G W := by
  obtain ⟨η,hη,h⟩ := drop_l1 hε
  filter_upwards [price_range hb hη,self_mem_nhdsWithin] with d h1 hd p hp hp'
  exact h d p hd hp (h1 p hp hp')

/-- The same with high probability, as in the note. -/
theorem drop_cuts_prob {b : ℝ} (hb : b < 3/2) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p, 0 ≤ p →
    p ≤ (2*Real.log (1/d))/2+b*Real.log (2*Real.log (1/d)) →
    ∀ᶠ L : ℝ in atTop, wiener {W | ∃ l, IsFit d p L W l ∧ ε ≤ |dropRisk L W l/L-sharpC|} ≤ ENNReal.ofReal ε := by
  filter_upwards [drop_cuts hb (show 0 < ε*ε by positivity),self_mem_nhdsWithin] with d h hd p hp hp'
  filter_upwards [h p hp hp',eventually_ge_atTop d] with L ⟨G,h1,h2,h3⟩ hL
  have h0 (W : Path) : 0 ≤ G W := by
    obtain ⟨l,hl⟩ := exists_fit hd hL p W
    exact (abs_nonneg _).trans (h3 W l hl)
  have hm := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) h1 ε).trans h2
  have hm' : wiener.real {W | ε ≤ G W} ≤ ε := le_of_mul_le_mul_left hm hε
  refine (measure_mono (t := {W | ε ≤ G W}) ?_).trans ?_
  · rintro W ⟨l,hl,hW⟩
    exact hW.trans (h3 W l hl)
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hm'

/-- At every price ρΛ with ρ ≤ 1/2, for example at half the critical price. -/
theorem drop_ratio {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ᶠ L : ℝ in atTop, ∃ G : Path → ℝ, Integrable G wiener ∧ ∫ W, G W ∂wiener ≤ ε ∧
      ∀ W l, IsFit d (ρ*(2*Real.log (1/d))) L W l → |dropRisk L W l/L-sharpC| ≤ G W := by
  filter_upwards [drop_cuts (b := 0) (by norm_num) hε,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with d h hd
  have : 0 ≤ Real.log (1/d) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hd.1).mpr hd.2.le)
  exact h _ (by positivity) (by nlinarith)

end OracleCount.DropCuts
