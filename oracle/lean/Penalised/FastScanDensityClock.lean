module
public import Penalised.FastScanTransfer
public import H1Counts.Density
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The conditional probability clock on a positive smooth tile.
Only this tile needs a continuous derivative. We extend the derivative
of the weight constantly past its endpoints and integrate it to obtain
the required weight on the whole line. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanDensityClock
open Real Set ScanClock MeasureTheory

variable {f F : ℝ → ℝ} {y h τ σ t s M : ℝ}

/-- F is the derivative of f on the physical tile. -/
structure Tile (f F : ℝ → ℝ) (y h τ : ℝ) : Prop where
  scale : 0 < h
  length : 0 < τ
  cont : Continuous f
  pos : ∀ x ∈ Icc y (y+h*τ), 0 < f x
  deriv : ∀ x ∈ Icc y (y+h*τ), HasDerivAt f (F x) x
  smooth : ContinuousOn F (Icc y (y+h*τ))

def mass (f : ℝ → ℝ) (y h τ : ℝ) := ∫ x in y..y+h*τ, f x

theorem Tile.mem (H : Tile f F y h τ) (ht : t ∈ Icc 0 τ) :
    y+h*t ∈ Icc y (y+h*τ) :=
  ⟨le_add_of_nonneg_right (mul_nonneg H.scale.le ht.1),
    add_le_add_right (mul_le_mul_of_nonneg_left ht.2 H.scale.le) _⟩

theorem Tile.start (H : Tile f F y h τ) : 0 < f y :=
  H.pos _ ⟨le_rfl,le_add_of_nonneg_right (mul_nonneg H.scale.le H.length.le)⟩

theorem Tile.mass_eq (H : Tile f F y h τ) :
    mass f y h τ = prim f (y+h*τ) - prim f y := (prim_sub H.cont _ _).symm

theorem Tile.mean (H : Tile f F y h τ) :
    ∃ z ∈ Icc y (y+h*τ), mass f y h τ = h*τ*f z := by
  have hl := lt_add_of_pos_right y (mul_pos H.scale H.length)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (prim f) f hl
    (prim_cont H.cont).continuousOn fun x _ => prim_deriv H.cont x
  refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
  rw [H.mass_eq]
  linarith only [(eq_div_iff (sub_pos.mpr hl).ne').mp he]

theorem Tile.mass_pos (H : Tile f F y h τ) : 0 < mass f y h τ := by
  obtain ⟨z,hz,he⟩ := H.mean
  exact he.symm ▸ mul_pos (mul_pos H.scale H.length) (H.pos z hz)

def speed (f : ℝ → ℝ) (y h τ t : ℝ) := h*f (y+h*t)/mass f y h τ
def root (f : ℝ → ℝ) (y h τ σ t : ℝ) := σ * √(speed f y h τ t)
def rate (f F : ℝ → ℝ) (y h τ σ t : ℝ) :=
  σ * ((h*(F (y+h*t)*h)/mass f y h τ) / (2*√(speed f y h τ t)))

theorem Tile.speed_pos (H : Tile f F y h τ) (ht : t ∈ Icc 0 τ) :
    0 < speed f y h τ t :=
  div_pos (mul_pos H.scale (H.pos _ (H.mem ht))) H.mass_pos

theorem Tile.root_deriv (H : Tile f F y h τ) (σ : ℝ) (ht : t ∈ Icc 0 τ) :
    HasDerivAt (root f y h τ σ) (rate f F y h τ σ t) t := by
  have hi : HasDerivAt (fun x : ℝ => y+h*x) h t := by
    simpa using (((hasDerivAt_id' t).const_mul h).const_add y)
  have hd := ((H.deriv _ (H.mem ht)).comp t hi).const_mul h
  exact ((hd.div_const (mass f y h τ)).sqrt (H.speed_pos ht).ne').const_mul σ

theorem Tile.rate_cont (H : Tile f F y h τ) (σ : ℝ) :
    ContinuousOn (rate f F y h τ σ) (Icc 0 τ) := by
  have hv : Continuous (speed f y h τ) := by
    unfold speed
    have := H.cont
    fun_prop
  have hd : ContinuousOn (fun t => F (y+h*t)) (Icc 0 τ) :=
    H.smooth.comp (f := fun t => y+h*t) (by fun_prop) (fun _ => H.mem)
  exact continuousOn_const.mul (((continuousOn_const.mul
    (hd.mul continuousOn_const)).div_const _).div
      (continuousOn_const.mul hv.sqrt.continuousOn)
      (fun t ht => (mul_pos (by norm_num) (sqrt_pos.mpr (H.speed_pos ht))).ne'))

def clip (τ t : ℝ) := max 0 (min t τ)

theorem clip_eq (ht : t ∈ Icc 0 τ) : clip τ t = t := by
  rw [clip,min_eq_left ht.2,max_eq_right ht.1]

theorem Tile.ext_cont (H : Tile f F y h τ) (σ : ℝ) :
    Continuous (fun t => rate f F y h τ σ (clip τ t)) :=
  (H.rate_cont σ).comp_continuous (f := clip τ) (by unfold clip; fun_prop)
    (fun _ => ⟨le_max_left ..,max_le H.length.le (min_le_right ..)⟩)

def weight (H : Tile f F y h τ) (σ : ℝ) : ScanClock.Weight where
  g := fun t => root f y h τ σ 0 + ∫ s in (0:ℝ)..t, rate f F y h τ σ (clip τ s)
  d := fun t => rate f F y h τ σ (clip τ t)
  deriv := fun t => (primitive (H.ext_cont σ) t).const_add _
  cont := H.ext_cont σ

theorem weight_d (H : Tile f F y h τ) (σ : ℝ) (ht : t ∈ Icc 0 τ) :
    (weight H σ).d t = rate f F y h τ σ t := by
  simp only [weight,clip_eq ht]

theorem weight_g (H : Tile f F y h τ) (σ : ℝ) (ht : t ∈ Icc 0 τ) :
    (weight H σ).g t = σ * √(h*f (y+h*t)/mass f y h τ) := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (root f y h τ σ) (rate f F y h τ σ (clip τ s)) s := by
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 τ := ⟨hs.1,hs.2.trans ht.2⟩
    rw [clip_eq hs']
    exact H.root_deriv σ hs'
  change root f y h τ σ 0 + _ = root f y h τ σ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((H.ext_cont σ).intervalIntegrable _ _),add_sub_cancel]

theorem weight_sq (H : Tile f F y h τ) (hσ : |σ| = 1) (ht : t ∈ Icc 0 τ) :
    (weight H σ).g t ^ 2 = h*f (y+h*t)/mass f y h τ := by
  rw [weight_g H σ ht,mul_pow,← sq_abs σ,hσ,one_pow,one_mul]
  exact sq_sqrt (H.speed_pos ht).le

theorem time_eq (H : Tile f F y h τ) (hσ : |σ| = 1) (ht : t ∈ Icc 0 τ) :
    time (weight H σ) t = (prim f (y+h*t) - prim f y)/mass f y h τ := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun u => prim f (y+h*u)/mass f y h τ) ((weight H σ).g s ^ 2) s := by
    rw [uIcc_of_le ht.1] at hs
    have hi : HasDerivAt (fun u : ℝ => y+h*u) h s := by
      simpa using (((hasDerivAt_id' s).const_mul h).const_add y)
    rw [weight_sq H hσ ⟨hs.1,hs.2.trans ht.2⟩,mul_comm h (f _)]
    exact ((prim_deriv H.cont _).comp s hi).div_const _
  rw [time,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((weight H σ).cont_g.pow 2).intervalIntegrable _ _),mul_zero,add_zero,sub_div]

theorem time_one (H : Tile f F y h τ) (hσ : |σ| = 1) :
    time (weight H σ) τ = 1 := by
  rw [time_eq H hσ ⟨H.length.le,le_rfl⟩,← H.mass_eq,div_self H.mass_pos.ne']

variable {a n : ℝ}

/-- Integrating the local oscillation of the derivative against the
distance to y gives the sharp quadratic factor. Taking a = 0 instead
of F y will also give an increment bound for shorts. -/
theorem Tile.linear (H : Tile f F y h τ)
    (ho : ∀ x ∈ Icc y (y+h*τ), |F x-a| ≤ M)
    {x : ℝ} (hx : x ∈ Icc y (y+h*τ)) :
    |f x - f y - a*(x-y)| ≤ M*(x-y) := by
  rcases hx.1.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f F hl
    H.cont.continuousOn (fun z hz => H.deriv z ⟨hz.1.le,hz.2.le.trans hx.2⟩)
  have hp := sub_pos.mpr hl
  rw [← (eq_div_iff hp.ne').mp hz',← sub_mul,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (ho z ⟨hz.1.le,hz.2.le.trans hx.2⟩) hp.le

theorem Tile.integrated (H : Tile f F y h τ)
    (ho : ∀ x ∈ Icc y (y+h*τ), |F x-a| ≤ M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    |prim f (y+h*t) - prim f (y+h*s) - h*(t-s)*f y - a*h^2*(t^2-s^2)/2| ≤
      M*h^2*(t^2-s^2)/2 := by
  have hd (z : ℝ) : HasDerivAt (fun x => prim f x - (x-y)*f y - a*(x-y)^2/2)
      (f z - f y - a*(z-y)) z := by
    have hi := (hasDerivAt_id' z).sub_const y
    convert ((prim_deriv H.cont z).sub (hi.mul_const (f y))).sub
      (((hi.pow 2).const_mul a).div_const 2) using 1
    ring
  have hm (z : ℝ) : HasDerivAt (fun x => M*(x-y)^2/2) (M*(z-y)) z := by
    convert ((((hasDerivAt_id' z).sub_const y).pow 2).const_mul M).div_const 2 using 1
    ring
  have h₁ : Continuous (fun z => f z - f y - a*(z-y)) := by have := H.cont; fun_prop
  have h₂ : Continuous (fun z => M*(z-y)) := by fun_prop
  have hst' : y+h*s ≤ y+h*t := add_le_add_right (mul_le_mul_of_nonneg_left hst H.scale.le) _
  have hi := intervalIntegral.integral_mono_on hst'
    (h₁.intervalIntegrable (μ := volume) _ _).abs (h₂.intervalIntegrable _ _)
    (fun z hz => H.linear ho (x := z) ⟨(H.mem ⟨hs,hst.trans ht⟩).1.trans hz.1,
      hz.2.trans (H.mem ⟨hs.trans hst,ht⟩).2⟩)
  have hh := (intervalIntegral.abs_integral_le_integral_abs hst').trans hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (h₁.intervalIntegrable _ _),intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hm z) (h₂.intervalIntegrable _ _)] at hh
  convert hh using 2 <;> ring

def drift (f : ℝ → ℝ) (n y h σ t : ℝ) :=
  σ*n*(prim f (y+h*t)-prim f y - h*t*f y)/√(n*h*f y)

theorem drift_eq (H : Tile f F y h τ) (hσ : |σ| = 1) (ht : t ∈ Icc 0 τ) (n : ℝ) :
    σ*(n*mass f y h τ*time (weight H σ) t - n*h*f y*t)/√(n*h*f y) =
      drift f n y h σ t := by
  rw [time_eq H hσ ht,mul_assoc n (mass f y h τ),mul_div_cancel₀ _ H.mass_pos.ne',drift]
  ring

theorem scale_eq (H : Tile f F y h τ) (hn : 0 < n) :
    n/√(n*h*f y)*h^2 = √(n*h^3/f y) := by
  have hf := H.start
  have hh := H.scale
  refine (sqrt_sq (by positivity : 0 ≤ n/√(n*h*f y)*h^2)).symm.trans ?_
  apply congrArg Real.sqrt
  rw [mul_pow,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem drift_increment (H : Tile f F y h τ) (hn : 0 < n) (hσ : |σ| = 1)
    (ho : ∀ x ∈ Icc y (y+h*τ), |F x-a| ≤ M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    |drift f n y h σ t - drift f n y h σ s - σ*√(n*h^3/f y)*a*(t^2-s^2)/2| ≤
      √(n*h^3/f y)*M*(t^2-s^2)/2 := by
  have hp : 0 ≤ n/√(n*h*f y) := div_nonneg hn.le (sqrt_nonneg _)
  have hb := mul_le_mul_of_nonneg_left (H.integrated ho hs hst ht) hp
  rw [← scale_eq H hn,drift,drift]
  rw [show σ*n*(prim f (y+h*t)-prim f y-h*t*f y)/√(n*h*f y) -
      σ*n*(prim f (y+h*s)-prim f y-h*s*f y)/√(n*h*f y) -
      σ*(n/√(n*h*f y)*h^2)*a*(t^2-s^2)/2 =
      σ*((n/√(n*h*f y))*(prim f (y+h*t) - prim f (y+h*s) - h*(t-s)*f y -
        a*h^2*(t^2-s^2)/2)) by ring,
    abs_mul,hσ,one_mul,abs_mul,abs_of_nonneg hp]
  exact hb.trans_eq (by ring)

/-- The quadratic drift on a positive tile. Its pointwise error
depends on the oscillation of F around the left reference point. -/
theorem drift_error (H : Tile f F y h τ) (hn : 0 < n) (hσ : |σ| = 1)
    (ho : ∀ x ∈ Icc y (y+h*τ), |F x-F y| ≤ M) (ht : t ∈ Icc 0 τ) :
    |drift f n y h σ t - σ*√(n*h^3/f y)*F y*t^2/2| ≤ √(n*h^3/f y)*M*t^2/2 := by
  have hz : drift f n y h σ 0 = 0 := by simp [drift]
  simpa only [hz,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    using drift_increment H hn hσ ho (le_refl 0) ht.1 ht.2

theorem drift_lipschitz (H : Tile f F y h τ) (hn : 0 < n) (hσ : |σ| = 1)
    (ho : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    |drift f n y h σ t - drift f n y h σ s| ≤ √(n*h^3/f y)*M*τ*(t-s) := by
  have hh := drift_increment H hn hσ (a := 0) (M := M) (by simpa using ho) hs hst ht
  rw [mul_zero,zero_mul,zero_div,sub_zero] at hh
  have hM := (abs_nonneg _).trans (ho _ (H.mem ⟨hs.trans hst,ht⟩))
  have hb : (t^2-s^2)/2 ≤ τ*(t-s) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*τ-t-s) (sub_nonneg.mpr hst)]
  have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg (sqrt_nonneg (n*h^3/f y)) hM)
  exact hh.trans (by linarith only [hm])

/-- Directly in the form used by the long approximation in the
empirical transfer. N = n h f(y), and P there is n times the mass. -/
theorem transfer_long (H : Tile f F y h τ) (hn : 0 < n) (hσ : |σ| = 1)
    (horient : σ*F y = |F y|) (ho : ∀ x ∈ Icc y (y+h*τ), |F x-F y| ≤ M)
    (ht : t ∈ Icc 0 τ) :
    |ScanTransfer.drift (weight H σ) σ (n*h*f y) (n*mass f y h τ) t -
      (|F y| / √(f y))*√(n*h^3)*t^2/2| ≤ √(n*h^3/f y)*M*τ^2/2 := by
  have hM := (abs_nonneg _).trans (ho _ (H.mem ht))
  have hh := H.scale
  have he : |F y| / √(f y) * √(n*h^3) = σ*√(n*h^3/f y)*F y := by
    rw [← horient,sqrt_div (by positivity)]
    ring
  rw [ScanTransfer.drift,drift_eq H hσ ht,he]
  exact (drift_error H hn hσ ho ht).trans (by gcongr; exact ht.1; exact ht.2)

theorem transfer_short (H : Tile f F y h τ) (hn : 0 < n) (hσ : |σ| = 1)
    (ho : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    |ScanTransfer.drift (weight H σ) σ (n*h*f y) (n*mass f y h τ) t -
      ScanTransfer.drift (weight H σ) σ (n*h*f y) (n*mass f y h τ) s| ≤
      √(n*h^3/f y)*M*τ*(t-s) := by
  rw [ScanTransfer.drift,ScanTransfer.drift,drift_eq H hσ ⟨hs.trans hst,ht⟩,
    drift_eq H hσ ⟨hs,hst.trans ht⟩]
  exact drift_lipschitz H hn hσ ho hs hst ht

variable {b k ε R z : ℝ}

theorem Tile.oscillation (H : Tile f F y h τ)
    (hd : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M)
    {x z : ℝ} (hx : x ∈ Icc y (y+h*τ)) (hz : z ∈ Icc y (y+h*τ)) :
    |f x-f z| ≤ M*(h*τ) := by
  have hM := (abs_nonneg _).trans (hd x hx)
  have hdiff : |x-z| ≤ h*τ := abs_le.mpr
    ⟨by linarith [hx.1,hz.2],by linarith [hx.2,hz.1]⟩
  have hsub := uIcc_subset_Icc hx hz
  have hi := (convex_uIcc x z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (H.deriv u (hsub hu)).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hd u (hsub hu))
    right_mem_uIcc left_mem_uIcc
  simp only [Real.norm_eq_abs] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hdiff hM)

theorem clock_error (H : Tile f F y h τ) (hσ : |σ| = 1) (hb : 0 < b)
    (hf : ∀ x ∈ Icc y (y+h*τ), b ≤ f x)
    (hd : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M) (ht : t ∈ Icc 0 τ) :
    |(weight H σ).g t ^ 2 - 1/τ| ≤ M*h/b := by
  obtain ⟨z,hz,hm⟩ := H.mean
  have hp := H.pos _ hz
  have hh := H.scale
  have hτ := H.length
  have hM := (abs_nonneg _).trans (hd z hz)
  rw [weight_sq H hσ ht,hm,
    show h*f (y+h*t)/(h*τ*f z) - 1/τ = (f (y+h*t)-f z)/(τ*f z) by field_simp,
    abs_div,abs_of_pos (mul_pos hτ hp)]
  have hi := H.oscillation hd (H.mem ht) hz
  exact (div_le_div₀ (by positivity) hi (mul_pos hτ hb)
    (mul_le_mul_of_nonneg_left (hf z hz) hτ.le)).trans_eq (by field_simp)

theorem clock_time (H : Tile f F y h τ) (hσ : |σ| = 1) (hb : 0 < b)
    (hf : ∀ x ∈ Icc y (y+h*τ), b ≤ f x)
    (hd : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M) (ht : t ∈ Icc 0 τ) :
    |time (weight H σ) t - t/τ| ≤ M*h/b*t :=
  ScanFreeze.time_error _ ht (fun _ hu => clock_error H hσ hb hf hd hu)

theorem frozen_close (H : Tile f F y h τ) (hσ : |σ| = 1) (hb : 0 < b)
    (hf : ∀ x ∈ Icc y (y+h*τ), b ≤ f x)
    (hd : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M)
    (hk : 0 ≤ k) (hz : |k^2*h*f y / mass f y h τ - 1| ≤ z) (ht : t ∈ Icc 0 τ) :
    |σ*k*(weight H σ).g t - 1| ≤ z+(1+z)*(M*(h*τ)/b) := by
  let c := k^2*h*f y / mass f y h τ
  have hh := H.scale
  have hm := H.mass_pos
  have hfy := H.start
  have hc : 0 ≤ c := by unfold c; positivity
  have hfy' : b ≤ f y := hf _ ⟨le_rfl,le_add_of_nonneg_right (mul_nonneg hh.le H.length.le)⟩
  have hratio : |f (y+h*t)/f y - 1| ≤ M*(h*τ)/b := by
    have hi := H.oscillation hd (H.mem ht)
      (left_mem_Icc.mpr (le_add_of_nonneg_right (mul_nonneg hh.le H.length.le)))
    rw [show f (y+h*t)/f y - 1 = (f (y+h*t)-f y)/f y by field_simp,
      abs_div,abs_of_pos hfy]
    exact div_le_div₀ ((abs_nonneg _).trans hi) hi hb hfy'
  have hv : σ*k*(weight H σ).g t = k * √(h*f (y+h*t)/mass f y h τ) := by
    rw [weight_g H σ ht]
    have hs : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    linear_combination k * √(h*f (y+h*t)/mass f y h τ) * hs
  let u := σ*k*(weight H σ).g t
  have hu : 0 ≤ u := by unfold u; rw [hv]; positivity
  have h₁ : |u - 1| ≤ |u^2 - 1| := by
    rw [show u^2 - 1 = (u-1)*(u+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ u+1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have he : u^2 - 1 = (c-1) + c*(f (y+h*t)/f y - 1) := by
    unfold u c
    rw [mul_pow,mul_pow,weight_sq H hσ ht,← sq_abs σ,hσ]
    field_simp
    ring
  refine h₁.trans ?_
  rw [he]
  refine (abs_add_le ..).trans (add_le_add hz ?_)
  rw [abs_mul,abs_of_nonneg hc]
  have hhi : c ≤ 1+z := by unfold c; linarith only [(abs_le.mp hz).2]
  exact mul_le_mul hhi hratio (abs_nonneg _) (hc.trans hhi)

theorem weight_rate (H : Tile f F y h τ) (σ : ℝ) (ht : t ∈ Icc 0 τ) :
    (weight H σ).d t * (2*f (y+h*t)) = (weight H σ).g t * (h*F (y+h*t)) := by
  have hv := H.speed_pos ht
  have hm := H.mass_pos
  rw [weight_d H σ ht,weight_g H σ ht,rate]
  change σ * (h * (F (y+h*t) * h) / mass f y h τ / (2 * √(speed f y h τ t))) *
    (2*f (y+h*t)) = σ * √(speed f y h τ t) * (h*F (y+h*t))
  field_simp
  rw [sq_sqrt hv.le,speed]
  field_simp

theorem frozen_slow (H : Tile f F y h τ) (hσ : |σ| = 1) (hb : 0 < b)
    (hf : ∀ x ∈ Icc y (y+h*τ), b ≤ f x)
    (hd : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M)
    (ht : t ∈ Icc 0 τ) (hc : |σ*k*(weight H σ).g t - 1| ≤ ε) :
    |k*(weight H σ).d t| ≤ (1+ε)*(h*M)/(2*b) := by
  have he := (abs_nonneg _).trans hc
  have hh := H.scale
  have hm := H.pos _ (H.mem ht)
  have hg : |k*(weight H σ).g t| ≤ 1+ε := by
    have hi := (abs_sub_abs_le_abs_sub _ _).trans hc
    rw [mul_assoc,abs_mul,hσ,one_mul,abs_one] at hi
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hf _ (H.mem ht)) (by norm_num : (0:ℝ) ≤ 2))
      (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (by positivity : 0 < 2*f (y+h*t)),← abs_mul,mul_assoc,
    weight_rate H σ ht,← mul_assoc,abs_mul]
  exact mul_le_mul hg (by rw [abs_mul,abs_of_pos hh]
                          exact mul_le_mul_of_nonneg_left (hd _ (H.mem ht)) hh.le)
    (abs_nonneg _) (by positivity)

/-- Sufficient conditions for the deterministic bridge bounds. Here
z bounds the relative tile count error. -/
theorem freeze (H : Tile f F y h τ) (hσ : |σ| = 1) (hb : 0 < b)
    (hf : ∀ x ∈ Icc y (y+h*τ), b ≤ f x)
    (hd : ∀ x ∈ Icc y (y+h*τ), |F x| ≤ M) (hk : 0 ≤ k)
    (hz : |k^2*h*f y / mass f y h τ - 1| ≤ z)
    (hc : z+(1+z)*(M*(h*τ)/b) ≤ ε) (hs : (1+ε)*(h*M)/(2*b) ≤ ε)
    {W : OracleCount.Penalised.Local.Path} (hw : W 0 = 0) (hW : ∀ t ∈ Icc 0 τ, |W t| ≤ R) :
    ScanFreeze.Bounds (weight H σ) W τ σ k ε R := by
  have h (t) (ht : t ∈ Icc 0 τ) := (frozen_close H hσ hb hf hd hk hz ht).trans hc
  exact ⟨H.length,hw,hσ,h,fun t ht => (frozen_slow H hσ hb hf hd ht (h t ht)).trans hs,hW⟩

theorem count_ratio (H : Tile f F y h τ) (hn : 0 < n) {m : ℝ} (hm : 0 ≤ m) :
    (√m / √(n*h*f y))^2*h*f y / mass f y h τ = m/(n*mass f y h τ) := by
  have hh := H.scale
  have hf := H.start
  have hp := H.mass_pos
  rw [div_pow,sq_sqrt hm,sq_sqrt (by positivity)]
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanDensityClock
