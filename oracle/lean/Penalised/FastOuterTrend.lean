module
public import Penalised.FastOuterTable
public import Penalised.FastShapeSpacing
public import Penalised.FastScanGood
import Mathlib.Tactic

/-! Uniform control of the two observed exterior anchor values.
Subtracting the quadratic drift before squaring reduces their increments
to the same residual as in the long-bin comparison. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterTrend
open Real Set ScanPower ScanObserved ScanWinShift ShapeLinear

variable {n : ℕ} {X : Fin n → ℝ} {f g F W : ℝ → ℝ}
  {b U y v D M T C h β L R l r s t K J A B p q w τ ρ α σ z a ξ H E : ℝ}

/-- The anchor envelope and the error envelope over the tile can be
verified separately. The same two bounds work for every feasible row. -/
theorem of_bounds (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ ρ/2) (hR : 3*ρ ≤ R)
    (he : ∀ u, r ≤ |u| → |u| ≤ R →
      |deviation (observed X v σ y h) a L u| ≤ E)
    (hw : ∀ u ∈ Icc 0 τ, |W u+(ξ-W τ)/τ*u| ≤ J) (hh : E+J ≤ H)
    (w α z : ℝ) :
    ∀ u ∈ Icc 0 τ, trend (OuterTable.full X w y h τ ρ α z v σ a L ξ) W u r H := by
  intro u hu
  refine ⟨mul_nonneg ha (sqrt_nonneg _),?_⟩
  rintro _ ⟨A,B,F,hf,rfl⟩
  have hl : r ≤ -A := by linarith only [hr',hf.before]
  have hb : r ≤ B := by linarith only [hr',hu.1,hu.2,hf.after]
  have ha' := he A (hl.trans (neg_le_abs _)) (by
    rw [abs_of_nonpos (by linarith only [hl,hr])]
    linarith only [hf.left,hR])
  have hb' := he B (hb.trans (le_abs_self _)) (by
    rw [abs_of_nonneg (hr.trans hb)]
    exact hf.right.trans hR)
  have hw' := hw _ hu
  refine ⟨show r ≤ u-A by linarith only [hu.1,hl],show r ≤ B-u by
    linarith only [hu.2,hf.after,hr'],?_,?_⟩
  · exact (abs_sub ..).trans ((add_le_add hw' ha').trans (by rwa [add_comm]))
  exact (abs_sub ..).trans ((add_le_add hb' hw').trans hh)

/-- A uniform bound on the path and its prescribed endpoint controls
the entire linear correction. -/
theorem bridge (hτ : 0 < τ) (hw : ∀ t ∈ Icc 0 τ, |W t| ≤ K * √(log L))
    (hx : |ξ| ≤ J * √(log L)) :
    ∀ t ∈ Icc 0 τ, |W t+(ξ-W τ)/τ*t| ≤ (2*K+J)*√(log L) := by
  intro t ht
  have ht' := hw τ (right_mem_Icc.mpr hτ.le)
  have h : |(ξ-W τ)/τ*t| ≤ J*√(log L)+K*√(log L) := by
    rw [abs_mul,abs_div,abs_of_pos hτ,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (div_nonneg (abs_nonneg _) hτ.le)).trans
      ((div_mul_cancel₀ _ hτ.ne').le.trans ((abs_sub ..).trans (add_le_add hx ht')))
  exact (abs_add_le ..).trans ((add_le_add (hw _ ht) h).trans_eq (by ring))

private theorem scale (hn : 0 < (n:ℝ)) (hh : 0 < h) (hv : 0 < v)
    (hc : (n:ℝ)*h^3 = L) :
    √L / √v = n/√(n*h*v)*h^2 := by
  rw [← hc,← sqrt_div (by positivity)]
  refine (congrArg Real.sqrt ?_).trans (sqrt_sq (by positivity : 0 ≤ n/√(n*h*v)*h^2))
  rw [mul_pow,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem increment_eq (hn : 0 < (n:ℝ)) (hh : 0 < h) (hv : 0 < v)
    (hc : (n:ℝ)*h^3 = L) (hor : σ*D = |D|) (he : l < r)
    (hl : l = y+h*s) (hr : r = y+h*t) (X : Fin n → ℝ) :
    deviation (observed X v σ y h) (|D|/√v) L t -
      deviation (observed X v σ y h) (|D|/√v) L s =
      σ*((n:ℝ)*(r-l)*(sampleHeight X l r - v - slopeMean D y l r))/√(n*h*v) := by
  have hs : (r-l)*sampleHeight X l r = leftCDF X r-leftCDF X l := by
    rw [sampleHeight,mul_div_cancel₀ _ (sub_pos.mpr he).ne',sampleMass_eq X he.le]
  have hv' : |D|/√v*√L = σ*D*(n/√(n*h*v)*h^2) := by
    rw [← scale hn hh hv hc,hor]
    ring
  rw [deviation,deviation,observed,observed,hv',
    show (n:ℝ)*(r-l)*(sampleHeight X l r-v-slopeMean D y l r) =
      n*((r-l)*sampleHeight X l r-(r-l)*(v+slopeMean D y l r)) by ring,
    hs,slopeMean,hl,hr]
  ring

theorem increment_sq (hn : 0 < (n:ℝ)) (hh : 0 < h) (hv : 0 < v)
    (hc : (n:ℝ)*h^3 = L) (hor : σ*D = |D|) (hσ : |σ| = 1)
    (he : l < r) (hl : l = y+h*s) (hr : r = y+h*t) (X : Fin n → ℝ) :
    (deviation (observed X v σ y h) (|D|/√v) L t -
      deviation (observed X v σ y h) (|D|/√v) L s)^2 =
      ((n:ℝ)*(r-l)*(sampleHeight X l r - v - slopeMean D y l r)^2) * ((r-l)/(h*v)) := by
  rw [increment_eq hn hh hv hc hor he hl hr,div_pow,mul_pow,← sq_abs σ,hσ,
    sq_sqrt (by positivity)]
  field_simp

/-- Uniform coefficient independent of the tile position, sample, level
and actual exterior partition. -/
def coeff (b U C R M β : ℝ) :=
  √(errorCoeff U C R (M*R^(1+β)) * (2*R/b))

theorem residual_bound (ready : ShapeLinear.Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hM : 0 ≤ M) (hβ : 0 < β) (hp : 0 ≤ p) (hq : q ≤ 1)
    (sm : ShapeSpacing.Smooth f F p q y b T M β)
    (hg : ShapeWindow.Good f X α b U w h L p q B C)
    (hor : σ*F y = |F y|) (hσ : |σ| = 1)
    (h₁ : |s| ≤ R) (h₂ : |t| ≤ R) (hl : p ≤ y-R*h) (hr : y+R*h ≤ q)
    (hd : 1/L^6 ≤ t-s) :
    |deviation (observed X (f y) σ y h) (|F y|/√(f y)) L t -
      deviation (observed X (f y) σ y h) (|F y|/√(f y)) L s| ≤
      coeff b U C R M β * √(log L) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ready.size
  have hh := ready.pos
  have hL := zero_lt_one.trans_le ready.level
  have hv := hb.trans_le sm.pos
  have hlog := zero_lt_one.trans_le ready.large
  have hR := (abs_nonneg _).trans h₁
  have h₁' : |y+h*s-y| ≤ R*h := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hh,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ hh.le
  have h₂' : |y+h*t-y| ≤ R*h := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hh,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ hh.le
  have hl' : p ≤ y+h*s := by linarith only [hl,(abs_le.mp h₁').1]
  have hr' : y+h*t ≤ q := by linarith only [hr,(abs_le.mp h₂').2]
  have hd' : h/L^6 ≤ y+h*t-(y+h*s) := by
    simpa only [mul_one_div,mul_sub,add_sub_add_left_eq_sub] using mul_le_mul_of_nonneg_left hd hh.le
  have he := sub_pos.mp ((by positivity : 0 < h/L^6).trans_le hd')
  have hw : y+h*t-(y+h*s) ≤ 2*R*h := by
    linarith only [(abs_le.mp h₁').1,(abs_le.mp h₂').2]
  have ha := ShapeLinear.residual ready hf hs hb (hp.trans hl') he (hr'.trans hq) hR hw
    (ShapeLinear.taylor hf.cont.continuousOn sm.deriv sm.holder sm.base hM hβ hh
      h₁' h₂' hl' hr') (hg.long _ _ hl' hr' hd')
  have hu : (y+h*t-(y+h*s))/(h*f y) ≤ 2*R/b := by
    rw [div_mul_eq_div_div]
    exact div_le_div₀ (by positivity) ((div_le_iff₀ hh).mpr hw) hb sm.pos
  have hcoef : 0 ≤ errorCoeff U C R (M*R^(1+β)) :=
    nonneg_of_mul_nonneg_left ((mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr he.le))
      (sq_nonneg _)).trans ha) hlog
  apply le_of_sq_le_sq _ (by unfold coeff; positivity)
  rw [sq_abs,increment_sq hn hh hv ready.cube hor hσ he rfl rfl,coeff,mul_pow,
    sq_sqrt (by positivity),sq_sqrt hlog.le]
  exact (mul_le_mul ha hu (div_nonneg (sub_nonneg.mpr he.le) (by positivity)) (by positivity)).trans_eq
    (by ring)

/-- Both signs of the exterior coordinate are allowed. The only width
floor used here is the empirical long-interval floor. -/
theorem exterior (ready : ShapeLinear.Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hM : 0 ≤ M) (hβ : 0 < β) (hp : 0 ≤ p) (hq : q ≤ 1)
    (sm : ShapeSpacing.Smooth f F p q y b T M β)
    (hg : ShapeWindow.Good f X α b U w h L p q B C)
    (hor : σ*F y = |F y|) (hσ : |σ| = 1) (hl : p ≤ y-R*h) (hr : y+R*h ≤ q)
    (hd : 1/L^6 ≤ |t|) (ht : |t| ≤ R) :
    |deviation (observed X (f y) σ y h) (|F y|/√(f y)) L t| ≤
      coeff b U C R M β * √(log L) := by
  have h₀ : |(0:ℝ)| ≤ R := (abs_zero.le.trans (abs_nonneg _)).trans ht
  have he : deviation (observed X (f y) σ y h) (|F y|/√(f y)) L 0 = 0 := by
    simp [deviation,observed]
  rcases le_total 0 t with hx | hx
  · rw [abs_of_nonneg hx] at hd
    have hres := residual_bound ready hf hs hb hM hβ hp hq sm hg hor hσ
      h₀ ht hl hr (by rwa [sub_zero])
    rwa [he,sub_zero] at hres
  rw [abs_of_nonpos hx] at hd
  have hres := residual_bound ready hf hs hb hM hβ hp hq sm hg hor hσ
    ht h₀ hl hr (by rwa [zero_sub])
  rwa [he,zero_sub,abs_neg] at hres

/-- The motion envelope for the exchanged path on the simultaneous
coupling event. It includes the small path perturbation in every cell. -/
def motionCoeff (τ : ℝ) := 2*√72 + √48*√τ

theorem motion {m : ℕ} {u : ScanHungarian.Input m} {η C₀ x : ℝ} {hη : 0 < η}
    (hτ : 0 < τ) (hL : 1 ≤ L) (hm : η ≤ 1) (hg : ScanGood.Good hη τ C₀ L x u) :
    ∀ t ∈ Icc 0 τ, |(ScanTransfer.pair hη τ u).1 t| ≤ motionCoeff τ * √(log L) := by
  intro t ht
  have hv := (ScanMeshSwap.on_tile hη hτ hg.mesh).1 t ht
  have hs := sqrt_le_sqrt (mul_le_of_le_one_left (log_nonneg hL) hm)
  have he := hg.bound t ht
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 48)] at he
  rw [ScanTransfer.pair]
  have hdiff := (abs_sub_abs_le_abs_sub _ _).trans hv
  have hsm := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2*√72 by positivity)
  unfold motionCoeff
  linarith only [hdiff,he,hsm]

/-- The required trend height is a constant times the square root of
log L. K bounds the path and J bounds the normalized count fluctuation. -/
def heightCoeff (b U C R M β K J : ℝ) :=
  coeff b U C R M β + (2*K+J)

theorem empirical (ready : ShapeLinear.Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hM : 0 ≤ M) (hβ : 0 < β) (hp : 0 ≤ p) (hq : q ≤ 1)
    (sm : ShapeSpacing.Smooth f F p q y b T M β)
    (hg : ShapeWindow.Good f X α b U w h L p q B C)
    (hor : σ*F y = |F y|) (hσ : |σ| = 1) (hl : p ≤ y-R*h) (hr : y+R*h ≤ q)
    (hd : 1/L^6 ≤ r) (hr' : r ≤ ρ/2) (hR : 3*ρ ≤ R)
    (hτ : 0 < τ) (hw : ∀ t ∈ Icc 0 τ, |W t| ≤ K * √(log L))
    (hx : |ξ| ≤ J * √(log L)) (z : ℝ) :
    ∀ t ∈ Icc 0 τ, trend
      (OuterTable.full X w y h τ ρ α z (f y) σ (|F y|/√(f y)) L ξ) W t r
      (heightCoeff b U C R M β K J * √(log L)) := by
  refine of_bounds (by positivity) ((by positivity : 0 ≤ 1/L^6).trans hd) hr' hR
    (E := coeff b U C R M β * √(log L)) ?_ (bridge hτ hw hx) ?_ w α z
  · exact fun _ ht h => exterior ready hf hs hb hM hβ hp hq sm hg hor hσ hl hr (hd.trans ht) h
  exact le_of_eq (add_mul _ _ _).symm

theorem good {m : ℕ} {u : ScanHungarian.Input m} {C₀ x : ℝ} {hη : 0 < 1/L^3}
    (ready : ShapeLinear.Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hM : 0 ≤ M) (hβ : 0 < β) (hp : 0 ≤ p) (hq : q ≤ 1)
    (sm : ShapeSpacing.Smooth f F p q y b T M β)
    (hg : ShapeWindow.Good f X α b U w h L p q B C)
    (hor : σ*F y = |F y|) (hσ : |σ| = 1) (hl : p ≤ y-R*h) (hr : y+R*h ≤ q)
    (hd : 1/L^6 ≤ r) (hr' : r ≤ ρ/2) (hR : 3*ρ ≤ R)
    (hτ : 0 < τ) (hw : ScanGood.Good hη τ C₀ L x u)
    (hx : |ξ| ≤ J * √(log L)) (z : ℝ) :
    ∀ t ∈ Icc 0 τ, trend
      (OuterTable.full X w y h τ ρ α z (f y) σ (|F y|/√(f y)) L ξ)
      (ScanTransfer.pair hη τ u).1 t r
      (heightCoeff b U C R M β (motionCoeff τ) J * √(log L)) :=
  empirical ready hf hs hb hM hβ hp hq sm hg hor hσ hl hr hd hr' hR hτ
    (motion hτ ready.level (div_le_self zero_le_one (one_le_pow₀ ready.level)) hw) hx z

end OracleCount.Penalised.Extreme.Fast.OuterTrend
