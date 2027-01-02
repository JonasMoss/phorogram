module
public import Penalised.FastOuterGain
public import Penalised.FastOuterLocal
import Mathlib.Tactic

/-! Common constants for the two exterior shifts and the interior scan.
Y bounds the length of the empirical window in units of h. R bounds the
local spacing, so both empirical anchors lie at distance at most 3R from
the tile origin. The choices do not depend on the tile or sample. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventBounds
open Real Set Filter Topology ScanSampleRate
open OracleCount.Penalised.Local

variable {n : ℕ} {w h L ε α b U C τ Y T M β d R a₀ hi J H K : ℝ}

/-- One local comparison allowance for both scans. -/
def allowance (ε L hi K d : ℝ) := max ε (ScanProxyLimit.bound L hi K d)

structure Ready (n : ℕ) (w h L ε α b U C τ Y T M β d R a₀ hi J H K : ℝ) : Prop where
  density : b ≤ U
  window : 0 < C
  span : 0 ≤ Y
  holder : 0 ≤ M
  exponent : 0 < β
  floor : 0 < d
  slope : 0 < a₀
  width : w = h*ScanBlocks.width L
  min_width : w ≤ d*h
  short : h/L^6 ≤ d*h
  trend : ShapeTrend.Ready n L h w β (ShapeHeight.coeff b U 6) α b U C Y (M*Y^(1+β)) T
  residual : ShapeResidual.Ready n w (ShapeHeight.coeff b U 6) α b (T*Y) h L
  unit : 1/b^α ≤ J
  block : ShapeSpacing.coeff b U C Y M T β + C + 6 ≤ J
  height : OuterNoise.height τ b U C (3*R) M β ≤ H
  balance : ShapeBalance.coeff a₀ d J (2*(3*R)) ≤ K
  diameter : 2*(3*R) ≤ K
  noise : 4*(H+1) ≤ K
  err : 0 ≤ ε
  loss : ∀ v ≥ b, OuterTile.loss α v U C L ε ≤ OuterUniform.factor α b U C * log L
  positive : 0 < ScanProxyLimit.bound L hi K d
  envelope : H*√(log L)+H*√(log L) ≤ 2*H*√(log L)
  cubic : OuterGain.Ready L a₀ d (OuterUniform.factor α b U C) (2*H)
    (ScanProxyLimit.bound L hi K d) (OuterGain.delta L)
  quartic : OuterGain.Ready L a₀ d (OuterUniform.factor α b U C) (2*H)
    (ScanProxyLimit.bound L hi K d) (ScanMargin.delta L)

section Limits
variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V h₀ W err : ι → ℝ}

theorem allowance_zero (hL : Tendsto V u atTop) (he : Tendsto err u (𝓝 0)) (hi K d : ℝ) :
    Tendsto (fun i => allowance (err i) (V i) hi K d) u (𝓝 0) := by
  simpa only [allowance,max_self] using he.max (OuterGain.variation_zero hL hi K d)

theorem allowance_small {tol η : ℝ} (hL : Tendsto V u atTop) (he : Tendsto err u (𝓝 0))
    (htol : tol < η) (hi K d : ℝ) :
    ∀ᶠ i in u, tol + 3 * allowance (err i) (V i) hi K d < η := by
  have h := ((allowance_zero hL he hi K d).const_mul 3).const_add tol
  rw [mul_zero,add_zero] at h
  exact h.eventually (gt_mem_nhds htol)

/-- Choose the empirical coefficient J, motion envelope H and variation
constant K once, after the constant C in the window event is fixed. -/
theorem prepare (reg : Regime u N V h₀ W)
    (he : Tendsto err u (𝓝 0)) (he' : ∀ᶠ i in u, 0 ≤ err i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hc : 0 < C)
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hβ : 0 < β) (hd : 0 < d) (ha₀ : 0 < a₀)
    (τ T R hi : ℝ) :
    ∃ J H K : ℝ, 0 < J ∧ 0 < H ∧ 0 < K ∧
      Tendsto (fun i => allowance (err i) (V i) hi K d) u (𝓝 0) ∧
      ∀ᶠ i in u, Ready (N i) (W i) (h₀ i) (V i) (err i) α b U C τ Y T M β d R a₀ hi J H K := by
  let J := max (1/b^α) (ShapeSpacing.coeff b U C Y M T β + C + 6)
  let H := OuterNoise.height τ b U C (3*R) M β
  let K := max (ShapeBalance.coeff a₀ d J (2*(3*R))) (max (2*(3*R)) (4*(H+1)))
  have hJ : 0 < J := lt_of_lt_of_le (by positivity : 0 < 1/b^α) (le_max_left ..)
  have hH : 0 < H := OuterNoise.height_pos ..
  have hn : 4*(H+1) ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hK := lt_of_lt_of_le (by positivity) hn
  have hk := (ShapeHeight.coeff_pos hb (hb.trans_le hu) 6).le
  refine ⟨J,H,K,hJ,hH,hK,allowance_zero reg.level he hi K d,?_⟩
  filter_upwards [reg.width_eq,ShapeSpacing.widths reg 0 hd,he',
    ShapeTrend.eventually_ready reg hβ hb hk α U C Y (M*Y^(1+β)) T,
    ShapeResidual.eventually_ready reg hb hk (T*Y) α,
    OuterGain.prepare reg.level he ha₀ hd hK ha hb hu C H hi]
    with i heq hw he₀ ht hr hgain
  obtain ⟨hloss,hpos,hadd,h₁,h₂⟩ := hgain
  rw [abs_of_nonneg he₀] at hloss
  norm_num at hw
  exact ⟨hu,hc,hY,hM,hβ,hd,ha₀,heq,hw.1,hw.2,ht,hr,le_max_left ..,le_max_right ..,
    le_rfl,le_max_left ..,(le_max_left ..).trans (le_max_right ..),hn,he₀,hloss,hpos,hadd,h₁,h₂⟩

end Limits

variable {X : Fin n → ℝ} {D : Bins} {f g F : ℝ → ℝ} {W : Path}
  {p q y σ z ρ v a ξ η δ B Q P : ℝ}

/-- All common sample bounds for an arbitrary selected cut in the tile. -/
structure Bounds (X : Fin n → ℝ) (W : Path)
    (w y h τ ρ α z v σ a ξ L p q d R a₀ hi J H K : ℝ) : Prop where
  est : ShapeBlock.Estimates X α z v p q y a h w L (J*√(L*log L))
  source : OuterNoise.Source X W y h τ v σ a ξ L d (3*R) H K
  slope : 0 < a₀
  lower : a₀ ≤ a
  upper : a ≤ hi
  floor : 0 < d
  spacing : d ≤ ρ/2
  min_width : w ≤ d*h
  short : h/L^6 ≤ d*h
  width : w = h*ScanBlocks.width L
  radius : 3*ρ ≤ 3*R
  left : p ≤ y-(3*R)*h
  right : y+(3*R)*h ≤ q
  unit : 1/v^α ≤ J
  balance : ShapeBalance.coeff a₀ d J (2*(3*R)) ≤ K
  diameter : 2*(3*R) ≤ K
  nonneg : 0 ≤ H
  noise : 4*(H+1) ≤ K

namespace Ready
variable (rd : Ready n w h L ε α b U C τ Y T M β d R a₀ hi J H K)
include rd

theorem estimates (st : ShapeIsolate.Setup f g X α z b U w h L p q Q B C)
    (hz : L ≤ z) (sm : ShapeSpacing.Smooth f F p q y b T M β) (hspan : q-p ≤ Y*h) :
    ShapeBlock.Estimates X α z (f y) p q y (|F y|/√(f y)) h w L (J*√(L*log L)) := by
  have he := ShapeSpacing.above st.dens st.slope st.power st.pos rd.density rd.holder
    rd.exponent rd.window rd.span st.left st.right hspan sm st.good rd.trend rd.residual
    rd.trend.linear.large ⟨hz,st.price.2⟩
  have hi := mul_le_mul_of_nonneg_right rd.block (sqrt_nonneg (L*log L))
  exact ⟨fun l r hl hr hw hs => (he.long l r hl hr hw hs).trans hi,
    fun l r hl hr hw hs => (he.tiny l r hl hr hw hs).trans (add_le_add_right hi _)⟩

open GeneralPilot HaarRisk ScanPhysical ScanPooled ScanHungarian MeasureTheory

/-- On the complement of the coupling and motion exceptions, the same
bounds apply to every fit on the successful empirical window. -/
theorem at_sample {κ c : ℝ} {s : ScanPooled.Setup f F y h τ σ κ c L n}
    {I : Finset (Fin n)} {μ : Measure (Input I.card)} {ω : Space I}
    (k : Coupled s I μ)
    (site : OuterTile.Site (ext f) g (readout f y h τ I ω) D w y h τ ρ α z (ext f y)
      L η δ B p q b U Q P C)
    (sm : ShapeSpacing.Smooth (ext f) F p q y b T M β)
    (hor : σ*F y = |F y|) (hspan : q-p ≤ Y*h)
    (hl : p ≤ y-(3*R)*h) (hr : y+(3*R)*h ≤ q)
    (hρ : ρ ≤ R) (hd : d ≤ ρ/2)
    (ha : a₀ ≤ |F y|/√(ext f y)) (ha' : |F y|/√(ext f y) ≤ hi)
    (hω : ω ∉ miss s I) (he : ω ∉ OuterNoise.extra s I) :
    let v := ext f y
    let ξ := ScanTransfer.fluct I.card σ (n*h*v) (n*ScanDensityClock.mass (ext f) y h τ)
    Bounds (readout f y h τ I ω) (ScanTransfer.pair s.mesh τ ω.2).1
      w y h τ ρ α z v σ (|F y|/√v) ξ L p q d R a₀ hi J H K := by
  have src := OuterNoise.source k rd.trend.linear site.setup sm hor rd.holder rd.exponent
    hl hr rd.short hω he rd.height rd.noise
  have hunit := div_le_div_of_nonneg_left zero_le_one
    (rpow_pos_of_pos site.setup.pos α) (rpow_le_rpow site.setup.pos.le sm.pos site.setup.power)
  exact ⟨rd.estimates site.setup site.price sm hspan,src,rd.slope,ha,ha',rd.floor,hd,
    rd.min_width,rd.short,rd.width,by linarith only [hρ],hl,hr,hunit.trans rd.unit,rd.balance,
    rd.diameter,(OuterNoise.height_pos ..).le.trans rd.height,rd.noise⟩

end Ready

/-- The spacing identity itself gives uniform lower and upper bounds
on the normalized slope, using only d and R. -/
theorem slope_bounds {m : ℝ} (hv : 0 < v) (hd : 0 < d) (hρ : d ≤ ρ/2) (hr : ρ ≤ R)
    (he : m^2/v*ρ^3 = 6) :
    √(6/R^3) ≤ |m|/√v ∧ |m|/√v ≤ √(6/(2*d)^3) := by
  have hp : 0 < ρ := by linarith only [hd,hρ]
  have hR := hp.trans_le hr
  have ha : (|m|/√v)^2 = 6/ρ^3 := by
    rw [div_pow,sq_abs,sq_sqrt hv.le,eq_div_iff (by positivity : ρ^3 ≠ 0)]
    exact he
  have he' := congrArg Real.sqrt ha
  rw [sqrt_sq (by positivity)] at he'
  rw [he']
  have hh : 2*d ≤ ρ := by linarith only [hρ]
  constructor <;> gcongr

/-- A single physical tolerance works for every tile without using the
individual height to choose the local failure event. -/
theorem tolerance {tol : ℝ} (ha : 0 ≤ α) (hb : 0 < b) (hv : b ≤ v) (ht : 0 ≤ tol) :
    tol*b^α/v^α ≤ tol :=
  (div_le_iff₀ (rpow_pos_of_pos (hb.trans_le hv) α)).mpr
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hb.le hv ha) ht)

end OracleCount.Penalised.Extreme.Fast.EventBounds
