module
public import Penalised.FastScanPower
public import Penalised.FastScanWinShift
import Mathlib.Tactic

/-! From cumulative counts and a short scan to the fixed-anchor power
scores. All coordinates except the origin y and scale h are local.
The short and long approximations may use different motions. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanObserved
open Real Set ScanBlocks ScanPower ScanTest ScanOutside
open OracleCount.Penalised.Local

variable {A B t d D r e Z δ v : ℝ} {Y : ℝ → ℝ}

def standardized (Y : ℝ → ℝ) (l u : ℝ) := (Y u-Y l)/√(u-l)

theorem recover (Y : ℝ → ℝ) {l u : ℝ} (h : l < u) :
    standardized Y l u * √(u-l) = Y u-Y l :=
  div_mul_cancel₀ _ (sqrt_pos.mpr (sub_pos.mpr h)).ne'

/-- Removing the short affects both the numerator and the square root
in the denominator. Each change costs at most Z times √D before dividing
by the original square root. -/
theorem move (hr : 0 < r) (hd : d ∈ Ioc 0 D) (hb : r ≤ B-(t+d))
    (hs : |standardized Y t (t+d)| ≤ Z)
    (hl : |standardized Y (t+d) B| ≤ Z) :
    |standardized Y (t+d) B - standardized Y t B| ≤ 2*Z*√D/√r := by
  have hz := (abs_nonneg _).trans hs
  have h₁ : t < t+d := lt_add_of_pos_right _ hd.1
  have h₂ : t+d < B := sub_pos.mp (hr.trans_le hb)
  have h₃ := h₁.trans h₂
  have ha : 0 ≤ √(B-t) - √(B-(t+d)) :=
    sub_nonneg.mpr (sqrt_le_sqrt (by linarith))
  have hc : √(B-t) - √(B-(t+d)) ≤ √D := by
    refine sub_le_iff_le_add.mpr ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (sub_nonneg.mpr h₃.le),add_sq,sq_sqrt (hd.1.le.trans hd.2),
      sq_sqrt (sub_nonneg.mpr h₂.le)]
    linarith [hd.2,show 0 ≤ 2*√D*√(B-(t+d)) by positivity]
  have he : (standardized Y (t+d) B - standardized Y t B)*√(B-t) =
      standardized Y (t+d) B * (√(B-t)-√(B-(t+d))) - standardized Y t (t+d)*√d := by
    have hs' := recover Y h₁
    rw [add_sub_cancel_left] at hs'
    linarith only [recover Y h₂,recover Y h₃,hs']
  have hm : |(standardized Y (t+d) B - standardized Y t B)*√(B-t)| ≤ 2*Z*√D := by
    rw [he]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sqrt_nonneg _)]
    exact (add_le_add (mul_le_mul hl hc ha hz)
      (mul_le_mul hs (sqrt_le_sqrt hd.2) (sqrt_nonneg _) hz)).trans_eq (by ring)
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hm
  exact (le_div_iff₀ (sqrt_pos.mpr hr)).mpr
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : r ≤ B-t)) (abs_nonneg _)).trans hm)

/-- The long bound follows from an envelope for the cumulative
counts. No bound on increments below the long floor is needed here. -/
theorem long_bound {l u M : ℝ} (hr : 0 < r) (hZ : 0 ≤ Z) (hm : 2*M ≤ Z*√r)
    (hl : |Y l| ≤ M) (hu : |Y u| ≤ M) (hw : r ≤ u-l) :
    |standardized Y l u| ≤ Z := by
  rw [standardized,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  refine (div_le_iff₀ (sqrt_pos.mpr (hr.trans_le hw))).mpr ?_
  exact (abs_sub ..).trans ((show |Y u| + |Y l| ≤ 2*M by linarith).trans
    (hm.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hw) hZ)))

theorem cumulative {l u E : ℝ} (hr : 0 < r) (hw : r ≤ u-l)
    (h : |Y u - Y l - E| ≤ e) :
    |standardized Y l u - E / √(u-l)| ≤ e / √r := by
  rw [standardized,← sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div₀ ((abs_nonneg _).trans h) h (sqrt_pos.mpr hr) (sqrt_le_sqrt hw)

variable {n : ℕ} {X : Fin n → ℝ} {a p f σ y h ρ q l u : ℝ}

/-- One lower bound on the frozen expected count at the minimum
physical width h q suffices for every replacement. -/
theorem accurate (hn : 0 < n) (hf : 0 < f) (hσ : |σ| = 1) (hh : 0 < h)
    (hρ : 0 ≤ ρ) (hq : 0 < q) (hw : q ≤ u-l)
    (hZ : Z ≤ ρ * √((n:ℝ)*(h*q)*f))
    (hz : |standardized (observed X f σ y h) l u| ≤ Z)
    (hc : |standardized (observed X f σ y h) l u - v| ≤ δ) :
    Accurate f ρ Z δ X (y+h*l) (y+h*u) v := by
  have hl : l < u := sub_pos.mp (hq.trans_le hw)
  have hs : standardized (observed X f σ y h) l u =
      σ * increment f X (y+h*l) (y+h*u) := observed_inc X hl.le hh.le hf.le σ y
  rw [hs,abs_mul,hσ,one_mul] at hz
  rw [hs] at hc
  refine accurate_of_oriented hn hf (by nlinarith) hz (hZ.trans ?_) hσ hc
  apply mul_le_mul_of_nonneg_left _ hρ
  apply sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg n)) hf.le

variable {T L o g j M x ε : ℝ} {W U : Path}

def deviation (Y : ℝ → ℝ) (g L t : ℝ) := Y t - g*√L*t^2/2

def left (Y : ℝ → ℝ) (W : Path) (A o g L j : ℝ) (t : Time T) :=
  ScanPower.long A (o+t.val) (g*√L) (deviation Y g L A)
    (ScanTest.noise (ScanOutside.core o T W) o (W o) j t)

def right (Y : ℝ → ℝ) (W : Path) (B o g L j : ℝ) (t : Time T) :=
  ScanPower.long (o+t.val) B (g*√L) (ScanTest.noise (ScanOutside.core o T W) o (W o) j t)
    (deviation Y g L B)

theorem noise_eq (W : Path) (o j : ℝ) (t : Time T) :
    ScanTest.noise (ScanOutside.core o T W) o (W o) j t = W (o+t.val) + j*(o+t.val) := by
  unfold ScanTest.noise
  change ScanGaussian.advance o W t.val + _ + _ = _
  simp [ScanGaussian.advance,max_eq_left t.property.1]

theorem left_error (hr : 0 < r) {t : Time T} (hl : r ≤ o+t.val-A)
    (hc : |deviation Y g L (o+t.val) - (W (o+t.val) + j*(o+t.val))| ≤ e) :
    |standardized Y A (o+t.val) - left Y W A o g L j t| ≤ e / √r := by
  rw [left,ScanPower.long,noise_eq]
  apply cumulative hr hl
  convert hc using 2
  unfold deviation
  ring

theorem right_error (hr : 0 < r) {t : Time T} (hu : r ≤ B-(o+t.val))
    (hc : |deviation Y g L (o+t.val) - (W (o+t.val) + j*(o+t.val))| ≤ e) :
    |standardized Y (o+t.val) B - right Y W B o g L j t| ≤ e / √r := by
  rw [right,ScanPower.long,noise_eq]
  apply cumulative hr hu
  rw [← abs_neg]
  convert hc using 2
  unfold deviation
  ring

/-- The three relevant classes of intervals are the two long
neighbours, shorts starting in the core, and the core points at which
cumulative counts are approximated. The outside anchors use the actual
observed cumulative values. -/
structure Control (Y : ℝ → ℝ) (W U : Path) (A B o T g j L r Z e δ : ℝ) : Prop where
  long : ∀ l u, A ≤ l → u ≤ B → r ≤ u-l → |standardized Y l u| ≤ Z
  atCut : ∀ t ∈ Icc o (o+T), |deviation Y g L t - (W t + j*t)| ≤ e
  short : ∀ t ∈ Icc o (o+T), ∀ d ∈ Icc (width L) (1/L^6),
    |standardized Y t (t+d)| ≤ Z ∧
    |standardized Y t (t+d) - (U (t+d)-U t)/√d| ≤ δ

def tolerance (L r Z e δ : ℝ) :=
  max δ (2*Z*√(1/L^6)/√r + e/√r)

theorem long_tol (L r e δ : ℝ) (hZ : 0 ≤ Z) :
    e/√r ≤ tolerance L r Z e δ :=
  (le_add_of_nonneg_left (by positivity : 0 ≤ 2*Z*√(1/L^6)/√r)).trans (le_max_right ..)

theorem right_shift (hr : 0 < r) {t : Time T} (hd : d ∈ Icc (width L) (1/L^6))
    (hb : r ≤ B-(o+t.val+d)) (hs : |standardized Y (o+t.val) (o+t.val+d)| ≤ Z)
    (hl : |standardized Y (o+t.val+d) B| ≤ Z)
    (hc : |deviation Y g L (o+t.val) - (W (o+t.val) + j*(o+t.val))| ≤ e) :
    |standardized Y (o+t.val+d) B - right Y W B o g L j t| ≤ tolerance L r Z e δ := by
  have hd' : 0 < d := (exp_pos _).trans_le hd.1
  have hm := move hr (show d ∈ Ioc 0 (1/L^6) from ⟨hd',hd.2⟩) hb hs hl
  have hq := right_error hr (by linarith : r ≤ B-(o+t.val)) hc
  exact (abs_sub_le _ (standardized Y (o+t.val) B) _).trans
    ((add_le_add hm hq).trans (le_max_right ..))

/-- Actual scores with the anchor locations mapped to physical
coordinates. C is the scaled common exterior score. -/
def table (X : Fin n → ℝ) (W : Path) (T a p f σ y h A B o g j L C : ℝ) : Scores T :=
  let Y := observed X f σ y h
  scores a p f C (y+h*A) (y+h*B) X
    (fun t => y+h*(o+t.val)) (fun t d => y+h*(o+t.val+d))
    (left Y W A o g L j) (right Y W B o g L j)

theorem proxy_eq (X : Fin n → ℝ) (W : Path) (T a p f σ y h A B o g j L C : ℝ)
    (hA : A ≤ o) (hB : o+T ≤ B) :
    (table X W T a p f σ y h A B o g j L C).proxy =
      anchored (ScanOutside.core o T W) o (W o) j
        (C + affine a p f X (y+h*A) (y+h*B) - 2*p) A B g L
        (deviation (observed X f σ y h) g L A) (deviation (observed X f σ y h) g L B) :=
  ScanPower.proxy_eq a p f C (y+h*A) (y+h*B) X
    (fun t => y+h*(o+t.val)) (fun t d => y+h*(o+t.val+d))
    (ScanOutside.core o T W) o (W o) j A B g L _ _ hA hB

/-- The empirical score approximation for every replacement in the
core. The right anchor allows a full short of maximum width, measured
from the right edge of the core, before the long floor r begins. -/
theorem approx (hn : 0 < n) (ha : 0 ≤ a) (hf : 0 < f) (hσ : |σ| = 1)
    (hh : 0 < h) (hρ : ρ ∈ Icc 0 (1/2:ℝ)) (hr : 0 < r) (hq : width L ≤ r)
    (hA : A+r ≤ o) (hB : o+T+1/L^6+r ≤ B)
    (hZ : 0 ≤ Z) (hcount : Z ≤ ρ * √((n:ℝ)*(h*width L)*f))
    (hc : Control (observed X f σ y h) W U A B o T g j L r Z e δ)
    (he : 3 * ScanPower.budget a (ScanBlocks.threshold L x 0) ρ Z (tolerance L r Z e δ) ≤ ε)
    (C : ℝ) :
    Approx (table X W T a (ScanBlocks.threshold L x 0) f σ y h A B o g j L C) L x o ε U := by
  let Y := observed X f σ y h
  have hqp : 0 < width L := exp_pos _
  have hdmax : 0 ≤ 1/L^6 := by positivity
  have cut (t : Time T) : o+t.val ∈ Icc o (o+T) :=
    ⟨le_add_of_nonneg_right t.property.1,add_le_add_right t.property.2 _⟩
  have hl (t : Time T) : r ≤ o+t.val-A := by linarith only [hA,t.property.1]
  have hu (t : Time T) : r ≤ B-(o+t.val) := by linarith only [hB,hdmax,t.property.2]
  have hs (t : Time T) : A ≤ o+t.val := by linarith only [hl t,hr]
  have hb (t : Time T) : o+t.val ≤ B := by linarith only [hu t,hr]
  have htol := long_tol L r e δ hZ
  refine ScanPower.approx (s := fun t : Time T => y+h*(o+t.val))
    (e := fun t d => y+h*(o+t.val+d)) (P := left Y W A o g L j)
    (Q := right Y W B o g L j) hn ha hf hρ.2 ?_ ?_ ?_ ?_ he C
  · intro t
    exact accurate hn hf hσ hh hρ.1 hqp (hq.trans (hl t)) hcount
      (hc.long A _ le_rfl (hb t) (hl t)) ((left_error hr (hl t) (hc.atCut _ (cut t))).trans htol)
  · intro t
    exact accurate hn hf hσ hh hρ.1 hqp (hq.trans (hu t)) hcount
      (hc.long _ B (hs t) le_rfl (hu t)) ((right_error hr (hu t) (hc.atCut _ (cut t))).trans htol)
  · intro t d hd
    obtain ⟨h₁,h₂⟩ := hc.short _ (cut t) _ hd
    exact accurate hn hf hσ hh hρ.1 hqp
      (by linarith only [hd.1] : width L ≤ o+t.val+d-(o+t.val)) hcount h₁
      (h₂.trans (le_max_left ..))
  intro t d hd
  have hstart : A ≤ o+t.val+d := (hs t).trans (le_add_of_nonneg_right (hqp.le.trans hd.1))
  have hend : r ≤ B-(o+t.val+d) := by linarith only [hB,t.property.2,hd.2]
  have hp := hc.long _ _ hstart le_rfl hend
  exact accurate hn hf hσ hh hρ.1 hqp (hq.trans hend) hcount hp
    (right_shift hr hd hend (hc.short _ (cut t) _ hd).1 hp (hc.atCut _ (cut t)))

/-- The cumulative and short assumptions may be verified once for
the whole tile. Only the cumulative envelope uses the enlargement.
The short cap can be imposed on U. -/
theorem control_of_tile {τ : ℝ} (ho : 0 ≤ o) (hT : o+T+1/L^6 ≤ τ)
    (hr : 0 < r) (hZ : 0 ≤ Z) (hm : 2*M ≤ Z*√r)
    (henv : ∀ t ∈ Icc A B, |Y t| ≤ M)
    (hc : ∀ t ∈ Icc 0 τ, |Y t - (g*√L*t^2/2 + W t + j*t)| ≤ e)
    (hs : ∀ t ∈ Icc 0 τ, ∀ d ∈ Icc (width L) (1/L^6), t+d ≤ τ →
      |(U (t+d)-U t)/√d| + δ ≤ Z ∧
      |(Y (t+d)-Y t)/√d - (U (t+d)-U t)/√d| ≤ δ) :
    Control Y W U A B o T g j L r Z e δ := by
  have hw : 0 ≤ 1/L^6 := by positivity
  have ht (t) (h : t ∈ Icc o (o+T)) : t ∈ Icc 0 τ :=
    ⟨ho.trans h.1,by linarith [h.2]⟩
  constructor
  · intro l u hl hu hlr
    have h := sub_nonneg.mp (hr.le.trans hlr)
    exact long_bound hr hZ hm (henv _ ⟨hl,h.trans hu⟩) (henv _ ⟨hl.trans h,hu⟩) hlr
  · intro t h
    unfold deviation
    rw [show Y t - g*√L*t^2/2 - (W t + j*t) = Y t - (g*√L*t^2/2 + W t + j*t) by ring]
    exact hc t (ht t h)
  intro t h d hd
  obtain ⟨h₁,h₂⟩ := hs t (ht t h) d hd (by linarith [h.2,hd.2])
  rw [standardized,add_sub_cancel_left]
  refine ⟨?_,h₂⟩
  linarith [(abs_sub_abs_le_abs_sub _ _).trans h₂]

/-- Physical anchor data in the exterior comparison. C is in local
units, so only the inserted affine contribution and prices remain. -/
def anchor (X : Fin n → ℝ) (a p f σ y h A B g L C : ℝ) : ScanWinShift.Anchor :=
  ⟨A,B,deviation (observed X f σ y h) g L A,deviation (observed X f σ y h) g L B,
    C + affine a p f X (y+h*A) (y+h*B) - 2*p⟩

theorem proxy_value (X : Fin n → ℝ) (W : Path) {D : ScanWinShift.Table}
    (a p f σ y h C : ℝ) (hA : A ≤ o) (hB : o+T ≤ B) (hg : D.g = g*√L)
    (hj : j = (D.ξ-W D.τ)/D.τ) (t : Time T) :
    (table X W T a p f σ y h A B o g j L C).proxy t =
      ScanWinShift.value D W (o+t.val) (anchor X a p f σ y h A B g L C) := by
  rw [proxy_eq X W T a p f σ y h A B o g j L C hA hB,anchored,noise_eq,
    ScanWinShift.value,ScanWinShift.error,hj,hg]
  rfl

/-- With a scan envelope M√L, the endpoint displacement costs at
most 2M/(L²√r) in the error multiplied by √L. -/
theorem scaled_tolerance (hL : 0 < L) (hz : Z ≤ M*√L) (r e δ : ℝ) :
    √L * tolerance L r Z e δ ≤ max (√L*δ) ((2*M/L^2 + √L*e)/√r) := by
  rw [tolerance,mul_max_of_nonneg _ _ (sqrt_nonneg _)]
  refine max_le_max le_rfl ?_
  rw [← add_div,← mul_div_assoc,mul_add]
  refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) (sqrt_nonneg _)
  calc
    √L * (2*Z*√(1/L^6)) ≤ √L * (2*(M*√L)*√(1/L^6)) := by gcongr
    _ = 2*M/L^2 := by
      rw [sqrt_div (by norm_num),sqrt_one,
        show L^6 = (L^3)^2 by ring,sqrt_sq (by positivity),
        show √L * (2*(M*√L)*(1/L^3)) = 2*M*(√L)^2/L^3 by ring,
        sq_sqrt hL.le]
      field_simp

open Filter Topology

theorem scaled_tolerance_zero {L Z e δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hz : ∀ᶠ n in atTop, Z n ≤ M*√(L n))
    (he : Tendsto (fun n => √(L n)*e n) atTop (𝓝 0))
    (hc : Tendsto (fun n => √(L n)*δ n) atTop (𝓝 0))
    (hδ : ∀ᶠ n in atTop, 0 ≤ δ n) (r : ℝ) :
    Tendsto (fun n => √(L n) * tolerance (L n) r (Z n) (e n) (δ n)) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun n => 2*M/L n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hL)
  have h := hc.max ((hsmall.add he).div_const (√r))
  simp only [add_zero,zero_div,max_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hδ] with n hn
    exact mul_nonneg (sqrt_nonneg _) (hn.trans (le_max_left ..))
  filter_upwards [hz,hL.eventually (eventually_gt_atTop 0)] with n hn hL'
  exact scaled_tolerance hL' hn r _ _

/-- In the critical regime the deterministic score allowance in
`approx` tends to zero at the envelope Z = M√L. -/
theorem budget_zero {L p ρ e δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hp : Tendsto (fun n => p n / L n) atTop (𝓝 1))
    (hρ : Tendsto (fun n => ρ n * L n) atTop (𝓝 0))
    (he : Tendsto (fun n => √(L n)*e n) atTop (𝓝 0))
    (hc : Tendsto (fun n => √(L n)*δ n) atTop (𝓝 0))
    (hδ : ∀ᶠ n in atTop, 0 ≤ δ n) (a r M : ℝ) :
    Tendsto (fun n => 3 * ScanPower.budget a (p n) (ρ n) (M*√(L n))
      (tolerance (L n) r (M*√(L n)) (e n) (δ n))) atTop (𝓝 0) := by
  have hs := scaled_tolerance_zero (Z := fun n => M*√(L n)) (M := M)
    hL (Eventually.of_forall fun _ => le_rfl) he hc hδ r
  have hl := hL.eventually (eventually_gt_atTop 0)
  rw [← mul_zero (3:ℝ)]
  apply Tendsto.const_mul
  apply ScanPower.budget_zero
  · simpa only [mul_zero] using ((hρ.const_mul (M^2)).congr' (show _ =ᶠ[atTop]
      (fun n => ρ n * (M*√(L n))^2) from by
        filter_upwards [hl] with n hn
        rw [mul_pow,sq_sqrt hn.le]
        ring))
  · have h := hp.abs.mul hρ
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hl] with n hn
    rw [abs_div,abs_of_pos hn]
    field_simp
  · have h := hs.const_mul M
    rw [mul_zero] at h
    exact h.congr (fun n => by ring)
  have h := hs.div_atTop (tendsto_sqrt_atTop.comp hL)
  refine h.congr' ?_
  filter_upwards [hl] with n hn
  exact mul_div_cancel_left₀ _ (sqrt_pos.mpr hn).ne'

end OracleCount.Penalised.Extreme.Fast.ScanObserved
