module

public import StringLine.TailShape
public import StringLine.Inner

/-! # The mean loss in a tail

`tail_mean`: if the tail beyond c has mass and energy at most ν³, then for large n the loss of the
slope and of the histogram beyond b > c has mean at most M ν n^{-2/3}, where M depends only on the
radii and on a bound for f. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {n : ℕ} {f : ℝ → ℝ} {B a b c d h l s t u v x y κ θ ν : ℝ} {X : Fin n → ℝ} {k : Bool}
  {T : ℝ → ℝ}

/-- The bound for εK. -/
theorem level_bound {ε g I : ℝ} (hθ : 0 < θ) (hv : 0 < v) (hI : 0 ≤ I)
    (hg : (g-a)^2 ≤ 2/v*κ) : ε*(g + √(2*v*I)) ≤ θ*v*ε^2 + (a^2+2*κ/v)/(θ*v) + I/θ := by
  set r := √(2*v*I) with hr
  have h1 : r^2 = 2*v*I := Real.sq_sqrt (by positivity)
  have h2 : (g+r)^2 ≤ 4*a^2 + 8*κ/v + 4*v*I := by
    have e : 8*κ/v = 4*(2/v*κ) := by ring
    rw [e]
    nlinarith [sq_nonneg (g-r), sq_nonneg (g-2*a)]
  have h3 : 4*θ*v*(ε*(g+r)) ≤ 4*θ*v*(θ*v*ε^2) + (g+r)^2 := by nlinarith [sq_nonneg (2*θ*v*ε-(g+r))]
  have h4 : 4*θ*v*(ε*(g+r)) ≤ 4*θ*v*(θ*v*ε^2 + (a^2+2*κ/v)/(θ*v) + I/θ) := by
    have e : 4*θ*v*(θ*v*ε^2 + (a^2+2*κ/v)/(θ*v) + I/θ) =
        4*θ*v*(θ*v*ε^2) + (4*a^2 + 8*κ/v + 4*v*I) := by field_simp; ring
    rw [e]; linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **The loss in the tail for one sample.** The observations start before c and end beyond t. -/
theorem tail_point (hT : TailOf f c κ) (hB : 0 < B) (hfB : ∀ x, f x ≤ B) (hκ : κ = ν^3) (hν : 0 < ν)
    (hs : 0 < s) (hv : 0 < v) (hθ : 0 < θ) (hd : c+2*(1/v) ≤ d) (hdt : d ≤ t) (hfd : f d = 4*ν*s)
    (hFt : lineCDF f t = 1 - s^3/2)
    (hdrop : ∀ u ≥ t, ∀ y ∈ Icc c d, lineCDF f u - lineCDF f y + s^3 ≤ f y*(u-y)) (hb : c+1/v ≤ b)
    (hK : Kind X (s^3) k l u T) (hl : l ≤ c) (hu : t ≤ u)
    (hX : Clean (fun x => lineCDF f (max c x)) (times f X))
    (hA : ∀ᵐ x, x ∈ fine (s^3) (1/v) (fun x => lineCDF f (max c x)) (times f X))
    {I₁ I₂ : ℝ≥0∞} (h1 : I₁ = ∫⁻ x, rho (near (s^3)) (fun x => lineCDF f (max c x)) (times f X) x)
    (h2 : I₂ = ∫⁻ x, rho (far (1/v)) (fun x => lineCDF f (max c x)) (times f X) x) (h3 : I₁+I₂ ≠ ⊤) :
    lineErr f T (Ici b) ≤ ENNReal.ofReal (726*(4*(1/v)^2*κ + (s^3)^2/(b-c) +
      7*(θ*v*(s^3)^2 + ((4*ν*s)^2+2*κ/v)/(θ*v)))) + ENNReal.ofReal (726*(1+7/θ))*(I₁+I₂) := by
  have hf := hT.h1.density
  have hc := LineRisk.lineH1_cont hT.h1
  obtain ⟨σ, H, S, m, w', w, hD, hTk⟩ := hK.or
  have hε : 0 < s^3 := by positivity
  have hh : 0 < 1/v := by positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hE := sample_env (ε := s^3) (h := 1/v) hf (clock_right hf hB hfB c) (J := Ici c)
    (fun x hx => by rw [max_eq_right hx]) hε hX
  set G := fun x => lineCDF f (max c x)
  set R := nearR (s^3) G (times f X)
  set Q := farQ (1/v) G (times f X)
  set A := fine (s^3) (1/v) G (times f X)
  have hRm : Measurable R := (rho_measurable _ _ _).ennreal_toReal.sqrt
  have hQm : Measurable Q := (rho_measurable _ _ _).ennreal_toReal.sqrt
  have hR : ∫⁻ x, ENNReal.ofReal (R x^2) ≤ I₁ := h1 ▸ lintegral_mono fun x => root_sq_le _
  have hQ : ∫⁻ x, ENNReal.ofReal (Q x^2) ≤ I₂ := h2 ▸ lintegral_mono fun x => root_sq_le _
  set I := (I₁+I₂).toReal
  have hI : ENNReal.ofReal I = I₁+I₂ := ENNReal.ofReal_toReal h3
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set g := f (d-2*(1/v))
  have hZ : ZoneAt f (lineCDF f) (s^3) (1/v) c d u (g + √(2*v*I)) A R Q := by
    refine ⟨by linarith, hdrop u hu, fun r hr => ?_⟩
    have := level_avg hh hA hI0 ((add_le_add hR hQ).trans hI.ge) hRm hr
    rwa [show 2/(1/v) = 2*v by field_simp] at this
  have hg : (g - 4*ν*s)^2 ≤ 2/v*κ := by
    have := hT.step (x := d-2*(1/v)) (y := d) (by linarith) (by linarith)
    rw [hfd] at this
    refine this.trans_eq ?_
    ring
  have hlev := level_bound (ε := s^3) hθ hv hI0 hg
  have hfg : f d ≤ g + √(2*v*I) := by
    have h5 : f d ≤ g := hT.anti (show c ≤ d-2*(1/v) by linarith) (show c ≤ d by linarith)
      (by linarith)
    linarith [Real.sqrt_nonneg (2*v*I)]
  set K := g + √(2*v*I)
  have hK0 : 0 ≤ K := (hf.nonneg d).trans hfg
  have hloss := hD.tail_loss hE hT.falls hl hh hZ hb hA hc.measurable hRm hQm hTk
  have hbey : ∫⁻ x in Ici u, ENNReal.ofReal (f x^2) ≤ ENNReal.ofReal (s^3*K) := by
    refine (hT.beyond (by linarith) (hdt.trans hu)).trans (ENNReal.ofReal_le_ofReal ?_)
    have := lineCDF_mono hf hu
    have h5 : 1 - lineCDF f u ≤ s^3 := by linarith
    calc f d*(1 - lineCDF f u) ≤ f d*s^3 := mul_le_mul_of_nonneg_left h5 (hf.nonneg d)
      _ ≤ K*s^3 := by gcongr
      _ = _ := by ring
  have hbc : 0 < b-c := by linarith
  calc lineErr f T (Ici b) ≤ 726*(ENNReal.ofReal (4*(1/v)^2*κ) + I₁ + I₂ +
        ENNReal.ofReal ((s^3)^2/(b-c)) + ENNReal.ofReal (6*(s^3*K))) + ENNReal.ofReal (s^3*K) := by
        refine hloss.trans ?_
        gcongr
        exact hT.bias hh hb
    _ ≤ 726*(ENNReal.ofReal (4*(1/v)^2*κ) + I₁ + I₂ +
        ENNReal.ofReal ((s^3)^2/(b-c)) + ENNReal.ofReal (6*(s^3*K))) + 726*ENNReal.ofReal (s^3*K) := by
        gcongr
        exact le_mul_of_one_le_left' (by norm_num)
    _ = ENNReal.ofReal (726*(4*(1/v)^2*κ + I + (s^3)^2/(b-c) + 7*(s^3*K))) := by
        rw [show (7:ℝ)*(s^3*K) = 6*(s^3*K) + s^3*K by ring,
          ENNReal.ofReal_mul (show (0:ℝ) ≤ 726 by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), hI,
          show ENNReal.ofReal 726 = 726 by norm_num]
        ring
    _ ≤ ENNReal.ofReal (726*(4*(1/v)^2*κ + (s^3)^2/(b-c) +
          7*(θ*v*(s^3)^2 + ((4*ν*s)^2+2*κ/v)/(θ*v))) + 726*(1+7/θ)*I) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 726*(1+7/θ)*I = 726*(I + 7*(I/θ)) := by ring
        rw [e]; linarith
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (show 0 ≤ 726*(1+7/θ) by positivity), hI]

/-! ### The rare event -/

theorem pow_small {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hn : 0 < n) : (1-r)^n ≤ 2*(1/(n*r))^2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1-r)^n ≤ Real.exp (-(n*r)) := by
    calc (1-r)^n ≤ Real.exp (-r)^n := by
          have h2 := Real.add_one_le_exp (-r)
          exact pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ n*r by positivity)
  refine h1.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  have e : (2*(1/(n*r))^2)⁻¹ = (n*r)^2/2 := by field_simp
  rw [e]; linarith [show 0 < n*r by positivity]

theorem all_in (hf : SquareDensity f) (n : ℕ) {J : Set ℝ} (hJ : MeasurableSet J) :
    lineSample f n {X | ∀ i, X i ∈ J} = ENNReal.ofReal ((∫ x in J, f x)^n) := by
  have := hf.prob
  have e : {X : Fin n → ℝ | ∀ i, X i ∈ J} = Set.pi univ fun _ => J := by ext X; simp
  rw [e, lineSample, OracleCount.sampleLaw, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (setIntegral_nonneg hJ fun x _ => hf.nonneg x), ← hf.law_real hJ,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- All observations are beyond c, or all are before t. -/
def Short (n : ℕ) (c t : ℝ) : Set (Fin n → ℝ) := {X | ∀ i, X i ∈ Ioi c} ∪ {X | ∀ i, X i ∈ Iic t}

theorem short_measurable (n : ℕ) (c t : ℝ) : MeasurableSet (Short n c t) := by
  have (J : Set ℝ) (hJ : MeasurableSet J) : MeasurableSet {X : Fin n → ℝ | ∀ i, X i ∈ J} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hJ
  exact (this _ measurableSet_Ioi).union (this _ measurableSet_Iic)

theorem short_rare (hf : SquareDensity f) (hc : 0 < lineCDF f c) {ε t : ℕ → ℝ} (hε : Rates ε)
    (ht : ∀ᶠ n in atTop, lineCDF f (t n) = 1 - ε n/2) :
    Tendsto (fun n => scale n * lineSample f n (Short n c (t n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (10*(cube n^2*(1/(n*ε n))^2))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hε.noise.const_mul 10)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (.of_forall fun _ => zero_le)
    ?_
  filter_upwards [ht, hε.pos, hε.one, hε.zero.eventually_le_const hc, eventually_gt_atTop 0]
    with n g1 g2 g3 g4 g5
  have hn0 : (0:ℝ) < n := by exact_mod_cast g5
  have e1 : ∫ x in Ioi c, f x = 1 - lineCDF f c := by
    rw [lineCDF, ← hf.total, ← integral_add_compl measurableSet_Iic hf.integrable, compl_Iic]; ring
  have e2 : ∫ x in Iic (t n), f x = 1 - ε n/2 := g1
  have p1 : lineSample f n (Short n c (t n)) ≤ ENNReal.ofReal (10*(1/(n*ε n))^2) := by
    refine (measure_union_le _ _).trans ?_
    rw [all_in hf n measurableSet_Ioi, all_in hf n measurableSet_Iic, e1, e2,
      ← ENNReal.ofReal_add (pow_nonneg (by linarith [(lineCDF_mem hf c).2]) _)
        (pow_nonneg (by linarith) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q1 := pow_small (n := n) hc (lineCDF_mem hf c).2 g5
    have q2 := pow_small (n := n) (half_pos g2) (by linarith) g5
    have q3 : (1/(n*lineCDF f c))^2 ≤ (1/(n*ε n))^2 := by gcongr
    have q4 : (1/(n*(ε n/2)))^2 = 4*(1/(n*ε n))^2 := by field_simp; norm_num
    linarith
  refine (mul_le_mul_right p1 _).trans_eq ?_
  rw [scale, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; ring

/-- An observation before c and one beyond t. -/
theorem short_compl {t : ℝ} (hX : X ∉ Short n c t) (hW : Within X l u) : l ≤ c ∧ t ≤ u := by
  simp only [Short, mem_union, mem_ofPred_eq, not_or, not_forall, mem_Ioi, mem_Iic, not_lt, not_le] at hX
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hX
  exact ⟨(hW i).1.trans hi, hj.le.trans (hW j).2⟩

end OracleCount.StringLine
