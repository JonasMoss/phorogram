import WindowCuts.CartGain

/-! # The pruned data tree gets worse by order √ε -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l : ℝ}

/-- The mean cost of the pruned middle tree without the noise of the whole interval. -/
def keepMean (d : ℕ) (l : ℝ) : ℝ := ∫ Z, keep d Z l ∂treeLaw nor

theorem capped_large (hl : 0 < l) (d : ℕ) : capped d l (l^3) = keepMean d l := by
  unfold capped keepMean; congr 1; ext Z
  have : 0 < l^3 := by positivity
  exact min_eq_right (by linarith [(keep_mem d (Z := Z) hl.le).2])

theorem trim_large (h0 : 0 < ε) (h1 : ε < 1/2) (hl : 0 < l) (d : ℕ) (W : Path) : min (l^3) (trim ε W d 0 l) = trim ε W d 0 l := by
  have k := (trim_mem h0.le h1 W.continuous d hl).2
  rw [sub_zero] at k
  have : 0 < l^3 := by positivity
  exact min_eq_right (by linarith)

/-- **The pruned data tree gets worse by order √ε.** -/
theorem cart_loss (hl : 0 < l) : ∃ c > 0, ∃ C > 0, ∀ ε > 0, ∀ d : ℕ, 256*ε*2^(d+2) ≤ 1 →
    keepMean (d+2) l + c*√ε ≤ ∫ W : Path, trim ε W (d+2) 0 l ∂wiener + C*(2^(d+3)*ε) := by
  have q0 : 0 < cube l := by unfold cube; positivity
  have d0 : 0 < dens (2*(cube l/4+3*(cube l/800))) := gaussianPDFReal_pos _ _ _ one_ne_zero
  have f0 : 0 < fac l := by unfold fac; positivity
  have m0 := absNor_pos
  have mp := mov_pos
  have K0 := con_pos hl
  have u0 := luck_pos hl
  refine ⟨luck l*(fac l*(absNor/2)), by positivity, con l + fac l*(1600/cube l*mov), by positivity, fun ε h0 d hd => ?_⟩
  have pw : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have h2 : 1024*ε ≤ 1 := by rw [pow_add] at hd; nlinarith
  have h1 : ε ≤ 1/8 := by linarith
  have hr2 : 512*ε*l ≤ l := by nlinarith
  have hr0 : 256*ε*l ≤ l := by nlinarith
  have H := Frame.whole (ε := ε) hl
  have hD : Cap 0 l (4*ε*l) fun _ => l^3 := ⟨measurable_const, fun _ _ _ => rfl, fun _ => by positivity⟩
  have hr1 : 256*ε*l*2^(d+1) ≤ l/2 := by
    have : 256*ε*2^(d+2)*l ≤ 1*l := by gcongr
    rw [pow_succ] at this; linarith
  have sw := (cart_swap h0 h1 hr2 hl H le_rfl hD (cart_all h0 h1 hl (d+1) hr1 (by linarith))).1
  have r3 : 0 ≤ l^3/12 := by positivity
  have mt := two_meas (d+1) l
  have sp := spread_mean h0 h1 hl
  have mv := move_sq (s := 0) (r := l) h0.le (by linarith) le_rfl le_rfl rfl (by positivity) (by linarith)
  set g : Path → ℝ := fun W => fac l*((|spread ε l W| + spread ε l W)/2 - 1600/cube l*move ε 0 l (4*ε*l) W^2)
  have j1 := (sp.1.abs.add sp.1).div_const 2
  have gi : Integrable g wiener := (j1.sub (mv.1.const_mul (1600/cube l))).const_mul _
  have ge : fac l*(absNor/2*√ε - 1600/cube l*(mov*ε)) ≤ ∫ W, g W ∂wiener := by
    have k1 := integral_sub j1 (mv.1.const_mul (1600/cube l))
    have k2 := integral_add sp.1.abs sp.1
    simp only [Pi.sub_apply, Pi.add_apply] at k1
    simp only [g]
    rw [integral_const_mul, k1, integral_div, k2, sp.2.1, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ f0.le
    have m2 : ∫ W, move ε 0 l (4*ε*l) W^2 ∂wiener ≤ mov*ε := mv.2.trans_eq (by field_simp)
    have := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ 1600/cube l)
    linarith [sp.2.2]
  set S := cheap (d+1) l
  set μ := (treeLaw nor).prod (treeLaw nor)
  have hj : 1/2+ε ∈ win ε := ⟨by linarith, le_rfl⟩
  have N q := (cart_node h0 h1 hr0 hl H le_rfl le_rfl hD (two_nonneg hl.le (d+1) q)).1
  have n1 (q : Tree ℝ × Tree ℝ) : ∫ W : Path, ∫ z, capStep (l^3) (l^3/12) (two (d+1) l q) z ∂nor ∂wiener + S.indicator (fun _ => ∫ W, g W ∂wiener) q ≤
      ∫ W, dstep ε (fun _ => 0) (fun _ => l) (fun _ => l^3) (two (d+1) l q) W ∂wiener + con l*ε := by
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq]
      exact N q g gi ⟨1/2+ε, hj, fun W => won_low h0 (by linarith) hl hq W⟩
    · rw [indicator_of_notMem hq]
      have := N q (fun _ => 0) (integrable_const _) ⟨1/2+ε, hj, fun W => integral_nonneg fun z =>
        ((H.near h0 h1 hr0 hl W).node W).gain_nonneg hj z⟩
      simpa only [integral_const, smul_zero] using this
  have i1 : Integrable (fun q => ∫ W : Path, ∫ z, capStep (l^3) (l^3/12) (two (d+1) l q) z ∂nor ∂wiener) μ := by
    have m : Measurable fun p : ((Tree ℝ × Tree ℝ) × Path) × ℝ => capStep (l^3) (l^3/12) (two (d+1) l p.1.1) p.2 := by
      unfold capStep; fun_prop
    exact (bdd_int (μ := (μ.prod wiener).prod nor) m fun p =>
      capStep_mem (by positivity) r3 (two_nonneg hl.le (d+1) p.1.1)).integral_prod_left.integral_prod_left
  have L W := H.len h0 h1 hr0 hl W
  have i2 : Integrable (fun q => ∫ W, dstep ε (fun _ => 0) (fun _ => l) (fun _ => l^3) (two (d+1) l q) W ∂wiener) μ := by
    have m : Measurable fun p : (Tree ℝ × Tree ℝ) × Path => dstep ε (fun _ => 0) (fun _ => l) (fun _ => l^3) (two (d+1) l p.1) p.2 := by
      have := dnoi_meas h0 h1 hr0 hl H
      unfold dstep capStep; fun_prop
    exact (bdd_int (C := l^3) (μ := μ.prod wiener) m fun p => by
      have k := capStep_mem (y := dnoi ε (fun _ => 0) (fun _ => l) p.2) (hD.n p.2) (by linarith [L p.2] : 0 ≤ (l-0)^3/12) (two_nonneg hl.le (d+1) p.1)
      exact ⟨k.1, k.2.trans (by linarith [L p.2])⟩).integral_prod_left
  have i3 : Integrable (S.indicator fun _ => ∫ W, g W ∂wiener) μ := (integrable_const _).indicator (cheap_meas _ _)
  have k1 := integral_mono (i1.add i3) (i2.add (integrable_const (con l*ε))) n1
  have j2 := integral_add i1 i3
  have j3 := integral_add i2 (integrable_const (con l*ε))
  rw [integral_const, probReal_univ, one_smul] at j3
  simp only [Pi.add_apply] at k1
  rw [j2, j3, integral_indicator (cheap_meas _ _), setIntegral_const, smul_eq_mul] at k1
  have cs := capped_succ (D := fun _ => l^3) hl.le (d+1) measurable_const fun _ => by positivity
  rw [← cs, integral_const, probReal_univ, one_smul, capped_large hl] at k1
  have tr : ∫ W : Path, min (l^3) (dtree ε (d+1+1) (fun _ => 0) (fun _ => l) W) ∂wiener = ∫ W : Path, trim ε W (d+2) 0 l ∂wiener := by
    congr 1; ext W; exact trim_large h0 (by linarith) hl (d+2) W
  rw [tr] at sw
  -- the chance of S
  have p1 : luck l ≤ μ.real S := cheap_luck hl d
  have p2 : μ.real S ≤ 1 := measureReal_le_one
  have p0 : 0 ≤ μ.real S := measureReal_nonneg
  have k2 : luck l*(fac l*(absNor/2))*√ε - fac l*(1600/cube l*mov)*ε ≤ μ.real S*∫ W, g W ∂wiener := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ge p0)
    have a1 := mul_le_mul_of_nonneg_right p1 (by positivity : 0 ≤ fac l*(absNor/2)*√ε)
    have a2 := mul_le_mul_of_nonneg_right p2 (by positivity : 0 ≤ fac l*(1600/cube l*mov)*ε)
    linarith
  have x2 : fac l*(1600/cube l*mov)*ε ≤ fac l*(1600/cube l*mov)*(2^(d+3)*ε) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1:ℝ) ≤ 2^(d+3) := one_le_pow₀ (by norm_num)
    nlinarith
  have x3 : 2*(con l*((2^(d+1+1)-1)*ε)) + con l*ε ≤ con l*(2^(d+3)*ε) := by
    have : 0 < con l*ε := by positivity
    have e : con l*(2^(d+3)*ε) = 2*(con l*((2^(d+1+1)-1)*ε)) + 2*(con l*ε) := by ring
    linarith
  have e : (con l + fac l*(1600/cube l*mov))*(2^(d+3)*ε) = con l*(2^(d+3)*ε) + fac l*(1600/cube l*mov)*(2^(d+3)*ε) := by ring
  rw [e]
  linarith

end OracleCount.RandomCuts.WindowCuts
