module
public import FactorFour.LikeMain
public import FactorFour.LikeExists
public import FactorFour.Example
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! The hypotheses for likelihood hold for the density 1/2 + x, two bins and every least width
0 < w ≤ 9/20. The best cut lies between 0.456 and 0.458. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot Information
variable {w c : ℝ}

/-- Two bins with the cut c. -/
def two (c : ℝ) : Fin (2+1) → ℝ := ![0,c,1]

theorem two_mem : two c ∈ Cuts 2 w ↔ w ≤ c ∧ w ≤ 1-c := by
  constructor
  · intro h
    exact ⟨by simpa [two] using h.2.2 0,by simpa [two] using h.2.2 1⟩
  · intro h
    refine ⟨rfl,rfl,fun i => ?_⟩
    fin_cases i
    · simpa [two] using h.1
    · simpa [two] using h.2

theorem eq_two {t : Fin (2+1) → ℝ} (ht : t ∈ Cuts 2 w) : t = two (t 1) := by
  funext j
  fin_cases j
  · exact ht.1
  · rfl
  · exact ht.2.1

/-- The loss at cut c, up to a constant, and its first two derivatives. -/
def cost (c : ℝ) : ℝ :=
  -(Real.log ((1+c)/2) * (c*(1+c)/2) + Real.log ((2+c)/2) * ((1-c)*(2+c)/2))
def slope (c : ℝ) : ℝ := (1/2+c)*(Real.log (2+c) - Real.log (1+c)) - 1/2
def bend (c : ℝ) : ℝ := Real.log (2+c) - Real.log (1+c) + (1/2+c)*(1/(2+c) - 1/(1+c))

theorem cost_deriv (hc : 0 < c) : HasDerivAt cost (slope c) c := by
  have h1 : HasDerivAt (fun c : ℝ => (1+c)/2) (1/2) c := by
    simpa using ((hasDerivAt_id' c).const_add 1).div_const 2
  have h2 : HasDerivAt (fun c : ℝ => (2+c)/2) (1/2) c := by
    simpa using ((hasDerivAt_id' c).const_add 2).div_const 2
  have h3 : HasDerivAt (fun c : ℝ => c*(1+c)/2) (1/2+c) c := by
    convert ((hasDerivAt_id' c).mul ((hasDerivAt_id' c).const_add 1)).div_const 2 using 1
    ring
  have h4 : HasDerivAt (fun c : ℝ => (1-c)*(2+c)/2) (-(1/2+c)) c := by
    convert (((hasDerivAt_id' c).const_sub 1).mul ((hasDerivAt_id' c).const_add 2)).div_const 2
      using 1
    ring
  refine HasDerivAt.congr_deriv (f := cost)
    (((h1.log (by positivity)).mul h3).add ((h2.log (by positivity)).mul h4)).neg ?_
  unfold slope
  rw [Real.log_div (by positivity) two_ne_zero,Real.log_div (by positivity) two_ne_zero]
  field_simp
  ring

theorem slope_deriv (hc : 0 < c) : HasDerivAt slope (bend c) c := by
  have h1 : HasDerivAt (fun c : ℝ => 1/2+c) 1 c := (hasDerivAt_id' c).const_add _
  have h2 : HasDerivAt (fun c : ℝ => Real.log (2+c)) (1/(2+c)) c :=
    ((hasDerivAt_id' c).const_add 2).log (by positivity)
  have h3 : HasDerivAt (fun c : ℝ => Real.log (1+c)) (1/(1+c)) c :=
    ((hasDerivAt_id' c).const_add 1).log (by positivity)
  refine HasDerivAt.congr_deriv (f := slope) ((h1.mul (h2.sub h3)).sub_const (1/2)) ?_
  unfold bend; simp

theorem bend_pos (hc : 0 < c) : 0 < bend c := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (2+c)/(1+c) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1
  have h2 : bend c - (Real.log (2+c) - Real.log (1+c) - (1 - ((2+c)/(1+c))⁻¹)) =
      1/(2*(1+c)*(2+c)) := by unfold bend; field_simp; ring
  have h3 : 0 < 1/(2*(1+c)*(2+c)) := by positivity
  linarith

theorem slope_mono : StrictMonoOn slope (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (slope_deriv hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(slope_deriv hx).deriv]
  exact bend_pos hx

/-- The best cut. -/
theorem exists_cut : ∃ c ∈ Ioo (0.456:ℝ) 0.458, slope c = 0 := by
  have h1 : slope 0.456 < 0 := by
    have : Real.log ((2+0.456)/(1+0.456)) ≤ 0.523 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    unfold slope; linarith
  have h2 : 0 < slope 0.458 := by
    have : 0.522 ≤ Real.log ((2+0.458)/(1+0.458)) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      refine (Real.exp_bound' (n := 7) (by norm_num) (by norm_num) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    unfold slope; linarith
  have hc : ContinuousOn slope (Icc 0.456 0.458) := fun x hx =>
    (slope_deriv (show 0 < x by linarith [hx.1])).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo (by norm_num) hc ⟨h1,h2⟩

theorem cost_min {x : ℝ} (hc : 0 < c) (h0 : slope c = 0) (hx : 0 < x) (hne : x ≠ c) :
    cost c < cost x := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine strictAntiOn_of_deriv_neg (convex_Icc x c) (fun y hy =>
      (cost_deriv (hx.trans_le hy.1)).continuousAt.continuousWithinAt) (fun y hy => ?_)
      (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    rw [interior_Icc] at hy
    rw [(cost_deriv (hx.trans hy.1)).deriv,← h0]
    exact slope_mono (hx.trans hy.1) hc hy.2
  · refine strictMonoOn_of_deriv_pos (convex_Icc c x) (fun y hy =>
      (cost_deriv (hc.trans_le hy.1)).continuousAt.continuousWithinAt) (fun y hy => ?_)
      (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    rw [interior_Icc] at hy
    rw [(cost_deriv (hc.trans hy.1)).deriv,← h0]
    exact slope_mono hc (hc.trans hy.1) hy.1

/-- The density 1/2 + x. -/
theorem half_density : Density (tilt (1/2)) := tilt_density (by norm_num) (by norm_num)

theorem kl_two (hw : 0 < w) (h : two c ∈ Cuts 2 w) :
    kl (tilt (1/2)) (average (tilt (1/2)) (two c)) = cost c +
      ∫ x in (0:ℝ)..1, tilt (1/2) x * Real.log (tilt (1/2) x) := by
  obtain ⟨h1,h2⟩ := two_mem.mp h
  have hc : c ≠ 0 := by linarith
  have hc' : 1-c ≠ 0 := by linarith
  rw [kl_average half_density hw h,Fin.sum_univ_two]
  have m0 : mass (tilt (1/2)) (two c) 0 = c*(1+c)/2 := by
    refine (tilt_int (1/2) 0 c).trans ?_
    ring
  have m1 : mass (tilt (1/2)) (two c) 1 = (1-c)*(2+c)/2 := by
    refine (tilt_int (1/2) c 1).trans ?_
    ring
  have w0 : width (two c) 0 = c := by simp [width,two]
  have w1 : width (two c) 1 = 1-c := by simp [width,two]
  have e0 : height (tilt (1/2)) (two c) 0 = (1+c)/2 := by
    rw [height,m0,w0]; field_simp
  have e1 : height (tilt (1/2)) (two c) 1 = (2+c)/2 := by
    rw [height,m1,w1]; field_simp
  rw [e0,e1,m0,m1,cost]

theorem line_best (hw : 0 < w) (hw' : w ≤ 9/20) (hc : c ∈ Ioo (0.456:ℝ) 0.458)
    (h0 : slope c = 0) : BestLogCuts (tilt (1/2)) 2 w (two c) := by
  obtain ⟨c1,c2⟩ := hc
  norm_num at c1 c2
  have hc0 : 0 < c := by linarith
  have hs : two c ∈ Cuts 2 w := two_mem.mpr ⟨by linarith,by linarith⟩
  have hwide : ∀ i : Fin 2, w < two c i.succ - two c i.castSucc := fun i => by
    fin_cases i
    · simp [two]; linarith
    · simp [two]; linarith
  refine ⟨rfl,rfl,hwide,fun t ht hne => ?_,fun v hv0 hv1 hv => ?_⟩
  · obtain ⟨x,rfl⟩ : ∃ x, t = two x := ⟨_,eq_two ht⟩
    rw [kl_two hw hs,kl_two hw ht]
    have h1 := (two_mem.mp ht).1
    have := cost_min hc0 h0 (hw.trans_le h1) fun h => hne (by rw [h])
    linarith
  · let d := v 1
    have hd : d ≠ 0 := fun h => hv (by
      funext j; fin_cases j
      exacts [hv0,h,hv1])
    obtain ⟨ρ,hρ,hn⟩ := near_cuts (s := two c) rfl rfl hwide
    have hev : (fun r : ℝ => kl (tilt (1/2)) (average (tilt (1/2)) (two c + r • v))) =ᶠ[𝓝 0]
        fun r => cost (c + r*d) +
          ∫ x in (0:ℝ)..1, tilt (1/2) x * Real.log (tilt (1/2) x) := by
      have hz : Tendsto (fun r : ℝ => ‖r • v‖) (𝓝 0) (𝓝 0) := by
        have : Continuous fun r : ℝ => ‖r • v‖ := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hz.eventually_lt_const hρ] with r hr
      have hm := hn (r • v) (Moves.smul ⟨hv0,hv1⟩ r) hr
      have he : two c + r • v = two (c + r*d) := eq_two hm
      rw [he] at hm ⊢
      exact kl_two hw hm
    have hpos : ∀ᶠ r : ℝ in 𝓝 0, 0 < c + r*d := by
      have : Continuous fun r : ℝ => c + r*d := by fun_prop
      exact this.continuousAt.eventually_const_lt (by simpa using hc0)
    have hin (r : ℝ) : HasDerivAt (fun r : ℝ => c + r*d) d r := by
      simpa using ((hasDerivAt_id' r).mul_const d).const_add c
    have d1 : deriv (fun r : ℝ => cost (c + r*d) +
          ∫ x in (0:ℝ)..1, tilt (1/2) x * Real.log (tilt (1/2) x)) =ᶠ[𝓝 0]
        fun r => slope (c + r*d) * d := by
      filter_upwards [hpos] with r hr
      exact (((cost_deriv hr).comp r (hin r)).add_const _).deriv
    have d2 : HasDerivAt (fun r : ℝ => slope (c + r*d) * d) (bend c * d * d) 0 := by
      have hb : HasDerivAt slope (bend c) (c + 0*d) := by simpa using slope_deriv hc0
      exact (hb.comp (0:ℝ) (hin 0)).mul_const d
    rw [hev.iteratedDeriv_eq 2,iteratedDeriv_succ,iteratedDeriv_one,d1.deriv_eq,d2.deriv,mul_assoc]
    exact mul_pos (bend_pos hc0) (mul_self_pos.mpr hd)

/-- **An example with every hypothesis verified.** For the density 1/2 + x and two bins of width
at least w ≤ 9/20, the best cut c for the Kullback-Leibler loss lies between 0.456 and 0.458.
There are measurable likelihood fits with score within 1/(n+1) of the best, and their gap is
asymptotically four times the extra loss. -/
theorem line_factor_four_log (hw : 0 < w) (hw' : w ≤ 9/20) :
    ∃ c ∈ Ioo (0.456:ℝ) 0.458, BestLogCuts (tilt (1/2)) 2 w ![0,c,1] ∧
      ∃ (T : ∀ n, (Fin n → ℝ) → Fin (2+1) → ℝ) (m : ℝ), 0 < m ∧
        (∀ n : ℕ, LogFits w (1/((n:ℝ)+1)) (T n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLogLoss (tilt (1/2)) (T n) -
          kl (tilt (1/2)) (average (tilt (1/2)) ![0,c,1]))) atTop (𝓝 m) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * meanLogGap (tilt (1/2)) (T n)) atTop (𝓝 (4*m)) := by
  obtain ⟨c,hc,h0⟩ := exists_cut
  have hb := line_best hw hw' hc h0
  obtain ⟨m,hm,h⟩ := factor_four_log half_density hw le_rfl hb
  choose T hT using fun n : ℕ =>
    exists_log_fits hw hb.mem n (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  exact ⟨c,hc,hb,T,m,hm,hT,h _ T tolerance hT⟩

/-- The density of the example. -/
example (x : ℝ) : tilt (1/2) x = 1/2 + x := by unfold tilt; ring

end OracleCount.FactorFour
