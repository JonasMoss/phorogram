module
public import BestWidth.CountSlope
public import BestWidth.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! The limiting best cost has a derivative in the price. It is the limiting number of bins per unit
of length of the exact fits. A forced cut inside the interval separates its two ends, so second
differences in the length are summable, uniformly in the price. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ p s : ℝ} {n : ℕ}

/-- No block among the first m lies in E. -/
def miss (E : Set Block) (m : ℕ) : Set Path := ⋂ i ∈ Finset.range m, (block i ⁻¹' E)ᶜ

theorem miss_measurable {E : Set Block} (hE : MeasurableSet E) (m : ℕ) : MeasurableSet (miss E m) :=
  MeasurableSet.biInter (Finset.range m).countable_toSet fun i _ => (block_measurable i hE).compl

theorem miss_mass {E : Set Block} (hE : MeasurableSet E) (m : ℕ) :
    wiener.real (miss E m) = (1-wiener.real (block 0 ⁻¹' E))^m := by
  have h : wiener (miss E m) = ∏ i ∈ Finset.range m, wiener (block i ⁻¹' E)ᶜ :=
    (iIndepSet_iff _ _).mp (block_independent hE) _ (f := fun i => (block i ⁻¹' E)ᶜ)
      (fun i _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (block i ⁻¹' E))).compl)
  rw [Measure.real,h,ENNReal.toReal_prod]
  have e (i : ℕ) : (wiener (block i ⁻¹' E)ᶜ).toReal = 1-wiener.real (block 0 ⁻¹' E) := by
    change wiener.real _ = _
    rw [probReal_compl_eq_one_sub (block_measurable i hE),block_mass i hE]
  simp [e]

theorem miss_summable {E : Set Block} (hE : MeasurableSet E) (h0 : 0 < wiener.real (block 0 ⁻¹' E)) :
    Summable (fun n : ℕ => 4*((n:ℝ)+2)*wiener.real (miss E (n/12))) := by
  set u : ℝ := 1-min (wiener.real (block 0 ⁻¹' E)) (1/2)
  have hu : 0 < u := by unfold u; linarith [min_le_right (wiener.real (block 0 ⁻¹' E)) (1/2:ℝ)]
  have hu1 : u < 1 := sub_lt_self _ (lt_min h0 (by norm_num))
  set ρ := u^((12:ℝ)⁻¹)
  have hρ : 0 < ρ := by positivity
  have he : ρ^12 = u := by
    simpa only [ρ,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hu.le (n := 12) (by decide)
  have hρ1 : ρ < 1 := by
    by_contra! h
    exact hu1.not_ge (he ▸ one_le_pow₀ h (n := 12))
  refine (poly_geom 4 (1/u) hρ hρ1).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have h1 : wiener.real (miss E (n/12)) ≤ 1/u*ρ^n := by
    rw [miss_mass hE,one_div,inv_mul_eq_div,le_div_iff₀ hu]
    calc _ ≤ u^(n/12)*u := by
          gcongr
          · exact sub_nonneg.mpr measureReal_le_one
          · exact sub_le_sub_left (min_le_left (wiener.real (block 0 ⁻¹' E)) (1/2)) 1
      _ = ρ^(12*(n/12)+12) := by rw [pow_add,pow_mul,he]
      _ ≤ ρ^n := pow_le_pow_of_le_one hρ.le hρ1.le (by omega)
  have h2 : (n:ℝ)+2 ≤ ((n:ℝ)+3)^3 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [pow_nonneg this 2,pow_nonneg this 3]
  gcongr

/-- One event on a block forces a common cut at all prices near p. -/
theorem price_forcing (θ p : ℝ) : ∃ E : Set Block, MeasurableSet E ∧ 0 < wiener.real (block 0 ⁻¹' E) ∧
    ∀ s : ℝ, |s| ≤ 1 → Forces θ (p+s) E := by
  obtain ⟨M,hm,hpos⟩ := unbounded_peaks (tentScale θ (|p|+1) (1/32768) (1/32))
  refine ⟨_,(peak_closed _ _ _).measurableSet,hpos,fun s hs =>
    forcing_of_scale_signed (by norm_num) le_rfl (by norm_num) (by norm_num) (le_trans ?_ hm)⟩
  have : |p+s| ≤ |p|+1 := (abs_add_le _ _).trans (by linarith)
  unfold tentScale
  gcongr

/-- The change of the best cost, per unit of price. -/
def priceQuot (θ p s : ℝ) (n : ℕ) (W : Path) : ℝ := (value θ (p+s) 0 n W-value θ p 0 n W)/s

theorem priceQuot_int (θ p s : ℝ) (n : ℕ) : Integrable (priceQuot θ p s n) wiener :=
  ((value_int_signed θ (p+s) (by norm_num) n).sub (value_int_signed θ p (by norm_num) n)).div_const s

theorem priceQuot_bound (θ p s : ℝ) (n : ℕ) (W : Path) : ‖priceQuot θ p s n W‖ ≤ n := by
  have h (a b : ℝ) : value θ a 0 n W ≤ value θ b 0 n W+|a-b| * n := by
    obtain ⟨l,hl,he⟩ := attained θ b 0 n W
    rw [he]
    simpa using (value_le θ a 0 W hl).trans (hl.price_shift W θ a b 0)
  have h1 := h (p+s) p
  have h2 := h p (p+s)
  rw [add_sub_cancel_left] at h1
  rw [sub_add_cancel_left,abs_neg] at h2
  rw [priceQuot,norm_div,Real.norm_eq_abs,Real.norm_eq_abs]
  exact div_le_of_le_mul₀ (abs_nonneg s) (Nat.cast_nonneg n) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem priceQuot_cancel {W : Path} (h : Good θ p n W) (h' : Good θ (p+s) n W) :
    mixed (priceQuot θ p s) n W = 0 := by
  have h1 := h.cancel_S (q := 0) (by norm_num)
  have h2 := h'.cancel_S (q := 0) (by norm_num)
  simp only [mixed,S,sub_zero,div_one,one_mul] at h1 h2
  have e : mixed (priceQuot θ p s) n W = (mixed (fun i => value θ (p+s) 0 i) n W-mixed (fun i => value θ p 0 i) n W)/s := by
    simp only [mixed,priceQuot]; ring
  rw [e]
  simp only [mixed]
  rw [h1,h2,sub_zero,zero_div]

theorem priceQuot_second {E : Set Block} (hE : MeasurableSet E) (hf : ∀ s : ℝ, |s| ≤ 1 → Forces θ (p+s) E)
    (hs : |s| ≤ 1) (n : ℕ) :
    ‖second (fun i => ∫ W, priceQuot θ p s i W ∂wiener) n‖ ≤ 4*((n:ℝ)+2)*wiener.real (miss E (n/12)) := by
  have hm := miss_measurable hE (n/12)
  have e : 4*((n:ℝ)+2)*wiener.real (miss E (n/12)) =
      ∫ W, (miss E (n/12)).indicator (fun _ => 4*((n:ℝ)+2)) W ∂wiener := by
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  rw [← integral_mixed _ (priceQuot_int θ p s),e]
  refine norm_integral_le_of_norm_le ((integrable_const _).indicator hm) (Eventually.of_forall fun W => ?_)
  by_cases hW : W ∈ miss E (n/12)
  · rw [indicator_of_mem hW]
    have b (i : ℕ) (hi : i ≤ n+2) (V : Path) : ‖priceQuot θ p s i V‖ ≤ (n:ℝ)+2 :=
      (priceQuot_bound θ p s i V).trans (by exact_mod_cast hi)
    unfold mixed
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
    linarith [b (n+2) le_rfl W,b (n+1) (by omega) W,b (n+1) (by omega) (shift 1 W),b n (by omega) (shift 1 W)]
  · rw [indicator_of_notMem hW]
    simp only [miss,mem_iInter,not_forall] at hW
    obtain ⟨i,hi,hb⟩ := hW
    have hi' := Finset.mem_range.mp hi
    have hb' : block i W ∈ E := not_not.mp hb
    have g0 := hf 0 (by norm_num) n i (by omega) W hb'
    rw [add_zero] at g0
    rw [priceQuot_cancel g0 (hf s hs n i (by omega) W hb'),norm_zero]

/-- The derivative of the limiting best cost in the price. -/
def countRate (θ p : ℝ) : ℝ := deriv (fun t => H θ t 0) p

/-- **The limiting best cost has a derivative in the price**, at every price other than zero. -/
theorem H_price_deriv (θ : ℝ) (hp : p ≠ 0) : HasDerivAt (fun t => H θ t 0) (countRate θ p) p := by
  suffices h : ∃ c, HasDerivAt (fun s => H θ (p+s) 0) c 0 by
    obtain ⟨c,hc⟩ := h
    have h1 : HasDerivAt (fun t => H θ t 0) c p := by
      have h2 := HasDerivAt.comp (h₂ := fun s => H θ (p+s) 0) (h := fun t : ℝ => t-p) p
        (by rw [sub_self]; exact hc) ((hasDerivAt_id' p).sub_const p)
      simpa [Function.comp_def] using h2
    rw [countRate,h1.deriv]; exact h1
  obtain ⟨E,hE,h0,hf⟩ := price_forcing θ p
  have hs : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| ≤ 1 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)] with s h
    exact abs_le.mpr h
  have fin (n : ℕ) : ∃ r : ℝ, Tendsto (fun s => ∫ W, priceQuot θ p s n W ∂wiener) (𝓝[≠] 0) (𝓝 r) := by
    refine ⟨∫ W, deriv (fun s => value θ (p+s) 0 n W) 0 ∂wiener,
      tendsto_integral_filter_of_dominated_convergence (fun _ => (n:ℝ))
        (Eventually.of_forall fun s => (priceQuot_int θ p s n).aestronglyMeasurable)
        (Eventually.of_forall fun s => Eventually.of_forall fun W => priceQuot_bound θ p s n W)
        (integrable_const _) ?_⟩
    filter_upwards [count_agree θ hp] with W hW
    obtain ⟨r,hr⟩ := hW n
    have h := value_price_deriv hr
    rw [h.deriv]
    simpa only [priceQuot,add_zero] using zero_slope.mp h
  choose r hr using fin
  refine ⟨_,zero_slope.mpr (slope_series (F := fun s n => ∫ W, priceQuot θ p s n W ∂wiener) hr ?_
    (miss_summable hE h0) (hs.mono fun s h n => priceQuot_second hE hf h n))⟩
  refine Eventually.of_forall fun s => ?_
  have a := mean_limit_signed θ (p+s) (q := 0) (by norm_num)
  have b := mean_limit_signed θ p (q := 0) (by norm_num)
  simp only [add_zero]
  refine ((a.sub b).div_const s).congr fun n => ?_
  simp only [priceQuot,mean]
  rw [integral_div,integral_sub (value_int_signed θ (p+s) (by norm_num) n) (value_int_signed θ p (by norm_num) n)]
  ring

/-- **The derivative is the limiting mean number of bins per unit of length**, for all exact fits. -/
theorem count_limit (θ : ℝ) (hp : p ≠ 0) (l : ℕ → Path → List Bin)
    (hl : ∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧ total (cost W θ p 0) (l n W) = value θ p 0 n W) :
    Tendsto (fun n : ℕ => (∫ W, ((l n W).length:ℝ) ∂wiener)/n) atTop (𝓝 (countRate θ p)) := by
  have hd : HasDerivAt (fun s => H θ (p+s) 0) (countRate θ p) 0 := by
    have := HasDerivAt.comp (h₂ := fun t => H θ t 0) (h := fun s : ℝ => p+s) (0:ℝ)
      (by rw [add_zero]; exact H_price_deriv θ hp) ((hasDerivAt_id' (0:ℝ)).const_add p)
    simpa [Function.comp_def] using this
  have int (n : ℕ) : Integrable (fun W => ((l n W).length:ℝ)) wiener := by
    refine Integrable.mono' (integrable_const (n:ℝ)) ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) (f := fun s => priceQuot θ p s n)
        (fun s => (priceQuot_int θ p s n).aestronglyMeasurable) ?_
      filter_upwards [count_agree θ hp,hl n] with W hW h
      obtain ⟨r,hr⟩ := hW n
      rw [hr _ h.1 h.2]
      simpa only [priceQuot,add_zero] using zero_slope.mp (value_price_deriv hr)
    · filter_upwards [hl n] with W h
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      simpa using count_le h.1
  refine secant_limit (F := fun n s => mean θ (p+s) 0 n/n) (H := fun s => H θ (p+s) 0) (d := fun _ => 0)
    (fun s _ => mean_limit_signed θ (p+s) (by norm_num)) hd tendsto_const_nhds fun n s _ => ?_
  have iv := value_int_signed θ p (q := 0) (by norm_num) n
  have h : mean θ (p+s) 0 n ≤ mean θ p 0 n+s*∫ W, ((l n W).length:ℝ) ∂wiener := by
    have := integral_mono_ae (value_int_signed θ (p+s) (q := 0) (by norm_num) n) (iv.add ((int n).const_mul s)) (by
      filter_upwards [hl n] with W h
      have := value_le θ (p+s) 0 W h.1
      rw [total_add_price,h.2] at this
      exact this)
    rwa [integral_add' iv ((int n).const_mul s),integral_const_mul] at this
  have := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  simp only [add_zero]
  calc _ ≤ _ := this
    _ = _ := by ring

theorem H_price_concave (θ : ℝ) : ConcaveOn ℝ (Ici 0) (fun t => H θ t 0) := by
  refine ⟨convex_Ici _,fun x hx y hy a b ha hb hab => ?_⟩
  have h := H_concave θ (q := 0) (r := 0) hx hy (by norm_num) (by norm_num) ha hb hab
  simpa only [smul_eq_mul,mul_zero,add_zero] using h

theorem price_tangent (θ : ℝ) {r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    H θ r 0 ≤ H θ p 0+countRate θ p*(r-p) := by
  have hd := H_price_deriv θ hp.ne'
  have hc := H_price_concave θ
  rcases lt_trichotomy r p with h|h|h
  · have := ConcaveOn.le_slope_of_hasDerivAt hc hr hp.le h hd
    rw [slope_def_field,le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := ConcaveOn.slope_le_of_hasDerivAt hc hp.le hr h hd
    rw [slope_def_field,div_le_iff₀ (by linarith)] at this
    linarith

/-- The price times the number of bins is continuous in the slope and the price, down to price zero. -/
theorem price_count_continuous : ContinuousOn (fun z : ℝ × ℝ => z.2*countRate z.1 z.2) region := by
  rintro ⟨θ,p⟩ hz
  have hz' : 0 < θ ∧ 0 ≤ p := hz
  refine tendsto_of_seq_tendsto fun u hu => ?_
  obtain ⟨hu1,hu2⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu2
  have hu' : Tendsto (fun n => u (n+N)) atTop (𝓝 (θ,p)) := hu1.comp (tendsto_add_atTop_nat N)
  refine (tendsto_add_atTop_iff_nat N).mp ?_
  have m1 (n : ℕ) : 0 < (u (n+N)).1 := (hN _ (by omega)).1
  have m2 (n : ℕ) : 0 ≤ (u (n+N)).2 := (hN _ (by omega)).2
  refine secant_limit (F := fun n q => H (u (n+N)).1 ((u (n+N)).2*(1+q)) 0) (H := fun q => H θ (p*(1+q)) 0)
    (d := fun _ => 0) (fun q hq => ?_) ?_ tendsto_const_nhds fun n q hq => ?_
  · have hq1 : 0 ≤ 1+q := by linarith [(abs_le.mp hq).1]
    have hm : ((θ,p*(1+q)):ℝ × ℝ) ∈ region := ⟨hz'.1,mul_nonneg hz'.2 hq1⟩
    refine (H_continuous (q := 0) (by norm_num) _ hm).tendsto.comp
      (f := fun n => ((u (n+N)).1,(u (n+N)).2*(1+q))) (tendsto_nhdsWithin_iff.mpr
        ⟨?_,Eventually.of_forall fun n => ⟨m1 n,mul_nonneg (m2 n) hq1⟩⟩)
    exact ((continuous_fst.tendsto _).comp hu').prodMk_nhds (((continuous_snd.tendsto _).comp hu').mul_const _)
  · rcases hz'.2.eq_or_lt with h|h
    · simpa [← h] using hasDerivAt_const (0:ℝ) (H θ 0 0)
    · have h1 : HasDerivAt (fun q : ℝ => p*(1+q)) p 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul p
      have := HasDerivAt.comp (h₂ := fun t => H θ t 0) (0:ℝ) (by simpa using H_price_deriv θ h.ne') h1
      simpa [Function.comp_def,mul_comm] using this
  · rcases (m2 n).eq_or_lt with h|h
    · simp [← h]
    · have t := price_tangent (u (n+N)).1 h (r := (u (n+N)).2*(1+q))
        (mul_nonneg h.le (by linarith [(abs_le.mp hq).1]))
      simp only [add_zero,mul_one,Function.comp_apply]
      calc _ ≤ _ := t
        _ = _ := by ring

end OracleCount.BestWidth
