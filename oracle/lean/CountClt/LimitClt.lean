module

public import CountClt.LimitGrid
public import CountClt.LimitFlat
import Mathlib.Tactic

/-! # The limit of the variance, from the limit in a window

Section 10.5 of `oracle/notes/clt-lean.md`. `WindowLimit V` says that the count of a window with L
units has a variance of about V L units of mass, for all densities, and almost no covariance with
the sample size. For the density of `flat_density` all windows of the grid have the same number of
units. So Var m/n is close to V L/L for every large L, and both have one limit v > 0
(`exists_rate`). For a general density all windows of the grid are long, so Var m/n is close to
v too (`count_clt_of`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

/-- The variance and the covariance with the sample size, for windows with L units. -/
def WindowLimit (V : ℝ → ℝ) : Prop := ∀ L, 0 < L → ∀ f g : ℝ → ℝ, Smooth f g → ∀ u v : ℕ → ℝ,
  WinSeq f g L u v → ∀ win, IsWin win →
    Tendsto (fun n : ℕ => Var[win f n (u n) (v n); poissonSample (densLaw f) n]/
      unitMass f g n (u n)) atTop (𝓝 (V L)) ∧
    Tendsto (fun n : ℕ => cov[win f n (u n) (v n), fun w => (w.1:ℝ); poissonSample (densLaw f) n]/
      unitMass f g n (u n)) atTop (𝓝 0)

/-! ### Standard deviations -/

theorem sqrt_sub_le {a b : ℝ} (hb : 0 ≤ b) : |√a - √b| ≤ √(|a - b|) := by
  have key {x y : ℝ} (hy : 0 ≤ y) : √x ≤ √y + √(|x - y|) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt hy
    have h2 := Real.sq_sqrt (abs_nonneg (x-y))
    have h3 : 0 ≤ √y*√(|x-y|) := by positivity
    linarith [le_abs_self (x-y), add_sq √y √(|x-y|)]
  rcases le_total a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := neg_abs_le (a - b)
    exact Real.sqrt_le_sqrt (by linarith)
  · refine abs_le.mpr ⟨?_, by linarith [key (x := a) hb]⟩
    have := key (x := b) ha
    rw [abs_sub_comm] at this; linarith

section approx
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X S : ∀ n, Ω n → ℝ} {w : ℕ → ℝ} {ε : ℝ}

/-- The standard deviation is close to √r, if the variance of the approximation is close to r. -/
theorem Approx.dev_near (h : Approx P X S w ε) (hX : ∀ n, MemLp (X n) 2 (P n)) (hε : 0 < ε)
    {r ϑ : ℝ} (hr : 0 ≤ r) (hϑ : ϑ + ε^2 ≤ (2*ε)^2) (hw : ∀ᶠ n in atTop, |w n - r| ≤ ϑ) :
    ∀ᶠ n in atTop, |dev P X n - √r| ≤ 3*ε := by
  have h1 := h.var.abs.eventually_le_const (show |(0:ℝ)| < ε^2 by rw [abs_zero]; positivity)
  filter_upwards [h.dev_sub hX hε.le, h1, hw] with n h2 h3 h4
  have h5 : |dev P S n - √r| ≤ 2*ε := by
    rw [← Real.sqrt_sq (dev_nonneg (P := P) (X := S) n)]
    refine (sqrt_sub_le hr).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have e : dev P S n ^ 2 - r = (dev P S n ^ 2 - w n) + (w n - r) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have e : dev P X n - √r = (dev P X n - dev P S n) + (dev P S n - √r) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

end approx

/-! ### The number of windows -/

theorem gridHalf_ratio {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => (2*gridHalf L n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 (1/L)) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/(2*L)) atTop atTop :=
    scale_tendsto.atTop_div_const (by positivity)
  have h2 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h1).mul_const (1/L)
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  simp only [Function.comp_apply, gridHalf]
  field_simp

theorem gridHalf_top {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => (gridHalf L n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_floor_atTop.comp (scale_tendsto.atTop_div_const (by positivity)))

theorem gridHalf_bounds {L : ℝ} (hL : 1 ≤ L) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(1/3:ℝ)/(4*L) ≤ gridHalf L n ∧ (2*gridHalf L n:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/L := by
  filter_upwards [scale_tendsto.eventually_ge_atTop (4*L)] with n h1
  obtain ⟨-, a2, a3⟩ := half_count hL h1
  refine ⟨?_, a3⟩
  have e : (n:ℝ)^(1/3:ℝ)/(4*L) = (n:ℝ)^(1/3:ℝ)/(2*L)/2 := by field_simp; norm_num
  rw [e]
  unfold gridHalf; linarith

/-! ### The flat density -/

/-- For the flat density the unit of length is the same multiple of 1/f everywhere. -/
theorem flat_unit {f g : ℝ → ℝ} (h : Smooth f g) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = c*f x^2) : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      ∀ x ∈ Icc (0:ℝ) 1, f x*unitLen f g n x = D/(n:ℝ)^(1/3:ℝ) := by
  refine ⟨(1/c^2)^(1/3:ℝ), by positivity, fun n hn x hx => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hfx := h.pos hx
  have hℓ := h.unitLen_pos hn hx
  have h1 := h.unit_cube hn hx
  rw [hg x hx] at h1
  have third {a : ℝ} (ha : 0 < a) : (a^(1/3:ℝ))^3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have h2 : (f x*unitLen f g n x)^3 = ((1/c^2)^(1/3:ℝ)/(n:ℝ)^(1/3:ℝ))^3 := by
    rw [div_pow, third (by positivity), third hn', mul_pow]
    field_simp
    have h3 : f x*(f x^3*unitLen f g n x^3*c^2*n) = f x*1 := by linarith
    have h4 := mul_left_cancel₀ hfx.ne' h3
    linarith
  exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp h2

/-- The variance of the sum over the grid, for the flat density. -/
theorem flat_grid {V : ℝ → ℝ} (hV : WindowLimit V) {f g : ℝ → ℝ} (h : Smooth f g) {D : ℝ}
    (hD : 0 < D) (hu : ∀ n : ℕ, 0 < n → ∀ x ∈ Icc (0:ℝ) 1, f x*unitLen f g n x = D/(n:ℝ)^(1/3:ℝ))
    {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (hw : IsWin win) {L q : ℝ} (hL : 0 < L)
    {p : ℕ → ℕ → ℝ} (hp : ∀ᶠ n in atTop, HalfGrid f q (gridHalf L n) (p n)) :
    Tendsto (fun n => varP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n)))
      atTop (𝓝 (V (L/D)/(L/D))) := by
  have := h.prob
  obtain ⟨lo, hi, Λ, hb⟩ := h.sloped.bounds h.cont
  have hlo := hb.lo_pos
  have hk := gridHalf_top hL
  have hd : Tendsto (fun n => Λ/(lo^2*(2*gridHalf L n))) atTop (𝓝 0) := by
    simpa only [mul_assoc] using
      (hk.const_mul_atTop (show 0 < lo^2*2 by positivity)).const_div_atTop Λ
  have hLD : 0 < L/D := by positivity
  -- the inverse of the number of units
  have hm : Tendsto (fun n : ℕ => (2*gridHalf L n:ℝ)*(D/(n:ℝ)^(1/3:ℝ))) atTop (𝓝 (D/L)) := by
    have := (gridHalf_ratio hL).mul_const D
    rw [one_div_mul_eq_div] at this
    exact this.congr fun n => by ring
  have hm' := hm.inv₀ (by positivity)
  rw [inv_div] at hm'
  have hα := hm'.mul (hd.const_sub 1)
  have hβ := hm'.mul (hd.const_add 1)
  simp only [sub_zero, add_zero, mul_one] at hα hβ
  have hx : ∀ᶠ n in atTop, ∀ j < 2*gridHalf L n,
      ((2*gridHalf L n:ℝ)*(D/(n:ℝ)^(1/3:ℝ)))⁻¹*(1 - Λ/(lo^2*(2*gridHalf L n))) ≤
        (p n (j+1) - p n j)/unitLen f g n (p n j) ∧
      (p n (j+1) - p n j)/unitLen f g n (p n j) ≤
        ((2*gridHalf L n:ℝ)*(D/(n:ℝ)^(1/3:ℝ)))⁻¹*(1 + Λ/(lo^2*(2*gridHalf L n))) := by
    filter_upwards [hp, hk.eventually_gt_atTop 0, eventually_gt_atTop 0] with n r hk0 hn j hj
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have h1 := r.unit_len hb h.cont (by exact_mod_cast hk0) hj (h.unitLen_pos hn (r.mem hj.le))
    rw [hu n hn _ (r.mem hj.le)] at h1
    have hm0 : 0 < (2*gridHalf L n:ℝ)*(D/(n:ℝ)^(1/3:ℝ)) := by positivity
    obtain ⟨h2, h3⟩ := abs_le.mp h1
    rw [inv_mul_le_iff₀ hm0, le_inv_mul_iff₀ hm0]
    constructor <;> linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have key := grid_limit h (Φ := fun n u v => Var[win f n u v; poissonSample (densLaw f) n])
    (G := V) hLD hα hβ
    (fun L' h1 h2 u v hs => (hV L' (hLD.trans_le h1) f g h u v hs win hw).1) le_rfl
    (v := V (L/D)/(L/D)) (fun L' h1 h2 => by
      rw [le_antisymm h2 h1, div_mul_cancel₀ _ hLD.ne']; simp) hp hk hx (half_pos hε)
  filter_upwards [key, hp, eventually_gt_atTop 0] with n h1 r hn
  rw [r.varP_eq h.cont hn hw, Real.dist_eq]
  linarith

/-! ### The rate -/

theorem gridHalf_cov {V : ℝ → ℝ} (hV : WindowLimit V) {f g : ℝ → ℝ} (h : Smooth f g)
    {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (hw : IsWin win) {L q : ℝ} (hL : 1 ≤ L)
    {p : ℕ → ℕ → ℝ} (hp : ∀ᶠ n in atTop, HalfGrid f q (gridHalf L n) (p n)) :
    Tendsto (fun n => covP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n)))
      atTop (𝓝 0) := by
  refine grid_cov hw h (fun L' hL' u v hs => (hV L' hL' f g h u v hs win hw).2) hp
    (C := 4*L) (by positivity) ?_
  filter_upwards [gridHalf_bounds hL] with n h1
  refine ⟨h1.1, ?_⟩
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have h2 : (n:ℝ)^(1/3:ℝ)/L ≤ (n:ℝ)^(1/3:ℝ) := div_le_self hT hL
  have h3 : (n:ℝ)^(1/3:ℝ) ≤ L*(n:ℝ)^(1/3:ℝ) := le_mul_of_one_le_left hT hL
  linarith [(gridHalf L n).cast_nonneg (α := ℝ)]

/-- **The rate.** V L/L has a positive limit. -/
theorem exists_rate {V : ℝ → ℝ} (hV : WindowLimit V) : ∃ σ : ℝ, 0 < σ ∧
    ∀ ϑ : ℝ, 0 < ϑ → ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L, L₁ ≤ L → |V L/L - σ^2| ≤ ϑ := by
  obtain ⟨f, g, h, c, hc, hg⟩ := flat_density
  obtain ⟨D, hD, hu⟩ := flat_unit h hc hg
  have hF : Fact (Sloped f) := ⟨h.sloped⟩
  have hP := h.prob
  have hr := h.sloped.regular h.cont
  have hK := block_cut h.sloped h.cont
  have hcnt : IsExtreme fun f _ X => loCount f X := .inl rfl
  obtain ⟨win, hw, hX⟩ := hcnt.exists_win h.cont
  have mX (n : ℕ) := hcnt.memLp h.sloped.h1 n
  let X (n : ℕ) (x : Fin n → ℝ) : ℝ := loCount f x
  let s := dev (fun n => iidLaw (densLaw f) n) X
  -- for large L the standard deviation is close to that of a window
  have key (ε : ℝ) (hε : 0 < ε) : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L → 0 ≤ V L/L ∧
      ∀ᶠ n in atTop, |s n - √(V L/L)| ≤ 3*ε := by
    obtain ⟨L₀, h1, h2⟩ := exists_grid_approx hr hK hw hε hX
    refine ⟨L₀/D, by positivity, fun L hL => ?_⟩
    have hL' : L₀ ≤ L*D := (div_le_iff₀ hD).mp hL
    obtain ⟨q, p, hp, ha, -⟩ := h2 (L*D) hL'
    have h3 := (flat_grid hV h hD hu hw (one_pos.trans_le (h1.trans hL')) hp).sub
      ((gridHalf_cov hV h hw (h1.trans hL') hp).pow 2)
    rw [mul_div_cancel_right₀ _ hD.ne'] at h3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h3
    have h0 : 0 ≤ V L/L := ge_of_tendsto h3 ha.pos
    refine ⟨h0, ha.dev_near mX hε h0 (ϑ := ε^2) (by nlinarith) ?_⟩
    have h4 := (h3.sub_const (V L/L)).abs.eventually_le_const
      (show |V L/L - V L/L| < ε^2 by rw [sub_self, abs_zero]; positivity)
    exact h4
  -- so it converges
  have hs : CauchySeq s := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨L₀, -, h1⟩ := key (ε/9) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1 L₀ le_rfl).2
    refine ⟨N, fun n hn => ?_⟩
    have h2 := abs_le.mp (hN n hn)
    have h3 := abs_le.mp (hN N le_rfl)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  obtain ⟨σ, hσ⟩ := cauchySeq_tendsto_of_complete hs
  have hpos : 0 < σ := by
    obtain ⟨⟨a, C, ha, h1⟩, -⟩ := count_normal (f := f) hcnt
    refine (Real.sqrt_pos.mpr ha).trans_le (ge_of_tendsto hσ ?_)
    filter_upwards [h1, eventually_gt_atTop 0] with n h2 hn
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (by exact_mod_cast hn)).mpr h2.1)
  refine ⟨σ, hpos, fun ϑ hϑ => ?_⟩
  obtain ⟨ε, hε, h1, h1'⟩ : ∃ ε : ℝ, 0 < ε ∧ 3*ε ≤ 1 ∧ 3*ε*(2*σ+1) ≤ ϑ := by
    refine ⟨min (1/3) (ϑ/(3*(2*σ+1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1/3:ℝ) (ϑ/(3*(2*σ+1)))]
    · have := min_le_right (1/3:ℝ) (ϑ/(3*(2*σ+1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  obtain ⟨L₀, hL₀, h2⟩ := key ε hε
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨h3, h4⟩ := h2 L hL
  have h5 : |σ - √(V L/L)| ≤ 3*ε := le_of_tendsto (hσ.sub_const _).abs h4
  have h6 := Real.sq_sqrt h3
  have h7 := Real.sqrt_nonneg (V L/L)
  set y := √(V L/L)
  obtain ⟨h8, h9⟩ := abs_le.mp h5
  have e : V L/L - σ^2 = (y-σ)*(y+σ) := by rw [← h6]; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y+σ), abs_sub_comm]
  calc |σ-y| * (y+σ) ≤ 3*ε*(2*σ+1) :=
        mul_le_mul h5 (by linarith) (by linarith) (by positivity)
    _ ≤ ϑ := h1'

/-- **The limit of the variance**, from the limit in a window. One constant v > 0 for all densities
of the class with a continuous derivative, and for both extreme counts. -/
theorem count_clt_of {V : ℝ → ℝ} (hV : WindowLimit V) : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, Sloped f →
    ContDiff ℝ 1 f → ∀ count, IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) := by
  obtain ⟨σ, hσ, hrate⟩ := exists_rate hV
  refine ⟨⟨σ^2, sq_nonneg σ⟩, by change 0 < σ^2; positivity, fun f hs hd count hc => ?_⟩
  change Tendsto _ atTop (𝓝 (σ^2))
  have hdc : Continuous (deriv f) := hd.continuous_deriv le_rfl
  have h : Smooth f (deriv f) := ⟨hd.continuous, hs, hdc, fun x _ => by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun y _ => (hd.differentiable one_ne_zero).differentiableAt) (hdc.intervalIntegrable _ _)]
    ring⟩
  have hP := h.prob
  obtain ⟨win, hw, hX⟩ := hc.exists_win h.cont
  have mX (n : ℕ) : MemLp (count f n) 2 (sampleLaw f n) := hc.memLp hs.h1 n
  obtain ⟨c, C, hc0, hC0, hu⟩ := h.unit_bounds
  obtain ⟨lo, hi, Λ, hb⟩ := hs.bounds h.cont
  have hhi : 0 < hi := hb.lo_pos.trans_le ((hb.low 0 (by simp)).trans (hb.high 0 (by simp)))
  have key : Tendsto (dev (fun n => iidLaw (densLaw f) n) (count f)) atTop (𝓝 σ) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ 3*ε < e := ⟨e/4, by positivity, by linarith⟩
    obtain ⟨L₁, hL₁, h1⟩ := hrate (ε^2) (by positivity)
    obtain ⟨L₀, h2, h3⟩ := exists_grid_approx (hs.regular h.cont) (block_cut hs h.cont) hw hε hX
    let L := max L₀ (2*L₁*(hi*C))
    have hL : 1 ≤ L := h2.trans (le_max_left _ _)
    have hL0 : 0 < L := one_pos.trans_le hL
    obtain ⟨q, p, hp, ha, -⟩ := h3 L (le_max_left _ _)
    have h4 := grid_var hw h (fun L' hL' u v hs' => (hV L' hL' f _ h u v hs' win hw).1) hL₁
      (by positivity) h1 hp (C := 4*L) (by positivity) (by
        filter_upwards [gridHalf_bounds hL, eventually_gt_atTop 0] with n h5 hn
        refine ⟨h5.1, fun x hx => ?_⟩
        have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
        have a1 := (hu n hn x hx).1.2
        have a2 := hb.high x hx
        have a3 := (h.unitLen_pos hn hx).le
        have a5 := (h.pos hx).le
        have a4 := h5.2
        set T := (n:ℝ)^(1/3:ℝ)
        calc _ ≤ 2*L₁*(T/L)*(hi*(C/T)) := by gcongr
          _ = 2*L₁*(hi*C)/L := by field_simp
          _ ≤ 1 := (div_le_one hL0).mpr (le_max_right _ _))
    have h5 := ((gridHalf_cov hV h hw hL hp).pow 2).eventually_le_const
      (show (0:ℝ)^2 < ε^2 by rw [zero_pow two_ne_zero]; positivity)
    have h6 := ha.dev_near mX hε (sq_nonneg σ) (ϑ := 3*ε^2) (by nlinarith) (by
      filter_upwards [h4, h5] with n a1 a2
      have a3 := sq_nonneg
        (covP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n)))
      rw [sigP]
      obtain ⟨b1, b2⟩ := abs_le.mp a1
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [Real.sqrt_sq hσ.le] at h6
    filter_upwards [h6] with n h7
    rw [Real.dist_eq]
    exact h7.trans_lt hεe
  exact (key.pow 2).congr fun n => dev_sq n

end OracleCount.CLT
