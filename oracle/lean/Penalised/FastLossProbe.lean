module
public import Penalised.FastPriceLocalisation
public import Penalised.FastScale
import Mathlib.Tactic

/-! Localisation of prices using only a qualitative long-weight
limit. The comparison probe is chosen after bounding the long-weight
error uniformly over its admissible range. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LossProbe
open Filter Topology Set Real

def floorRate (L : ℝ) := L^(-(1/4:ℝ))
def center (L : ℝ) := L + 5/3*log L
def probe (L t : ℝ) := center L - 2*log t

variable {L r : ℕ → ℝ} {T A : ℝ}

theorem floor_limit (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => floorRate (L n)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hL

theorem floor_pos (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, 0 < floorRate (L n) := by
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n h
  unfold floorRate
  positivity

theorem probe_bounds {l t : ℝ} (hl : 1 ≤ l) (ht : t ∈ Icc (floorRate l) 1) :
    probe l t ∈ Icc l (l+3*log l) := by
  have ha : 0 < l := by linarith
  have hf : 0 < floorRate l := by unfold floorRate; positivity
  have h := log_le_log hf ht.1
  rw [floorRate,log_rpow ha] at h
  have hi := log_nonpos (hf.le.trans ht.1) ht.2
  have hj := log_nonneg hl
  unfold probe center
  constructor <;> linarith

theorem probe_ratio (hL : Tendsto L atTop atTop)
    (hr : ∀ᶠ n in atTop, r n ∈ Icc (floorRate (L n)) 1) :
    Tendsto (fun n => probe (L n) (r n)/L n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 + 3*(log (L n)/L n)) atTop (𝓝 1) := by
    simpa using ((log_ratio hL).const_mul 3).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hr,hL.eventually (eventually_ge_atTop 1)] with n hn h
    rw [le_div_iff₀ (by linarith : 0 < L n),one_mul]
    exact (probe_bounds h hn).1
  filter_upwards [hr,hL.eventually (eventually_ge_atTop 1)] with n hn h
  have hp : 0 < L n := by linarith
  refine (div_le_div_of_nonneg_right (probe_bounds h hn).2 hp.le).trans_eq ?_
  field_simp

/-- The clipping at one lets us choose approximate worst cases without a
boundedness assumption at fixed n. The bound eventually lies below one. -/
theorem uniform_error {floor : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (hf : Tendsto floor atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < floor n)
    (h : ∀ t : ℕ → ℝ, (∀ᶠ n in atTop, t n ∈ Icc (floor n) 1) →
      Tendsto (fun n => f n (t n)) atTop (𝓝 T)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u ∈ Icc (floor n) 1, |f n u - T| ≤ e n := by
  let J := fun n => Icc (floor n) 1
  let D := fun n u => min |f n u - T| 1
  have pick (n : ℕ) : ∃ t, floor n ∈ Ioc 0 1 →
      t ∈ J n ∧ ∀ u ∈ J n, D n u ≤ |f n t - T| + floor n := by
    by_cases h₁ : floor n ∈ Ioc 0 1
    · have hne : (D n '' J n).Nonempty := ⟨_,floor n,⟨le_rfl,h₁.2⟩,rfl⟩
      have hb : BddAbove (D n '' J n) := ⟨1,by rintro _ ⟨u,_,rfl⟩; exact min_le_right ..⟩
      obtain ⟨_,⟨t,ht,rfl⟩,hw⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ h₁.1)
      refine ⟨t,fun _ => ⟨ht,fun u hu => ?_⟩⟩
      have he : D n u ≤ sSup (D n '' J n) := le_csSup hb (mem_image_of_mem (D n) hu)
      have hmin : D n t ≤ |f n t - T| := min_le_left ..
      linarith
    exact ⟨0,fun h' => (h₁ h').elim⟩
  choose t ht using pick
  have hw : ∀ᶠ n in atTop, floor n ∈ Ioc 0 1 := by
    filter_upwards [hp,hf.eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂
    exact ⟨h₁,h₂.le⟩
  let e := fun n => |f n (t n)-T| + floor n
  have he : Tendsto e atTop (𝓝 0) := by
    have h₁ := h t (hw.mono fun n hn => (ht n hn).1)
    simpa [e] using ((h₁.sub_const T).abs.add hf)
  refine ⟨e,he,?_⟩
  filter_upwards [hw,he.eventually (gt_mem_nhds zero_lt_one)] with n hn hsmall u hu
  have h₂ : min |f n u-T| 1 ≤ e n := (ht n hn).2 u hu
  exact (min_le_iff.mp h₂).resolve_right (not_le.mpr hsmall)


theorem probe_rare {t l : ℝ} (ht : 0 < t) :
    exp (-(probe l t - center l)/2) = t := by
  unfold probe
  rw [show -(center l-2*log t-center l)/2 = log t by ring,exp_log ht]

theorem probe_diverges (hL : Tendsto L atTop atTop)
    (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ᶠ n in atTop, floorRate (L n) ≤ r n) :
    Tendsto (fun n => probe (L n) (r n) - center (L n)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hr₀,floor_pos hL,hr.eventually (gt_mem_nhds (exp_pos (-a/2)))] with n hn hl hh
  have he := (log_lt_iff_lt_exp (hl.trans_le hn)).mpr hh
  unfold probe
  linarith

/-- The ratio-one limit of the long weight can be arbitrarily slow.
Only a lower bound on the short weight at slowly diverging offsets is
needed. The comparison allowance e includes the one-unit slack. -/
theorem localise {price e : ℕ → ℝ} {W long short : ℕ → ℝ → ℝ}
    (hL : Tendsto L atTop atTop) (ha : 0 < A)
    (hw : Tendsto (fun n => W n (price n)) atTop (𝓝 T))
    (he : Tendsto e atTop (𝓝 0))
    (hlong : ∀ q : ℕ → ℝ, Tendsto (fun n => q n / L n) atTop (𝓝 1) →
      Tendsto (fun n => long n (q n)) atTop (𝓝 T))
    (hrare : ∀ q : ℕ → ℝ, Tendsto (fun n => q n / L n) atTop (𝓝 1) →
      Tendsto (fun n => q n - center (L n)) atTop atTop →
      (∀ᶠ n in atTop, q n ≤ center (L n) + log (L n)/2) →
      Tendsto (fun n => short n (q n) / exp (-(q n-center (L n))/2)) atTop (𝓝 A))
    (hparts : ∀ᶠ n in atTop, ∀ p ∈ Icc (L n) (L n+3*log (L n)), long n p + short n p ≤ W n p)
    (hcomp : ∀ᶠ n in atTop, ∀ p, price n + 1 ≤ p → W n p ≤ W n (price n) + e n) :
    Tendsto (fun n => price n - center (L n)) atTop atTop := by
  have hf := floor_limit hL
  have hp := floor_pos hL
  obtain ⟨u,hu,hbound⟩ := uniform_error (f := fun n t => long n (probe (L n) t))
    hf hp (T := T) (fun t ht => hlong _ (probe_ratio hL ht))
  have he' : Tendsto (fun n => e n + u n) atTop (𝓝 0) := by simpa using he.add hu
  apply offset_localisation (show 0 < A/2 by positivity) hw he' hf hp
  intro r hr hr₀
  have hr' : ∀ᶠ n in atTop, r n ∈ Icc (floorRate (L n)) 1 := by
    filter_upwards [hr₀,hr.eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂
    exact ⟨h₁,h₂.le⟩
  have hupper : ∀ᶠ n in atTop, probe (L n) (r n) ≤ center (L n) + log (L n)/2 := by
    filter_upwards [hp,hr₀,hL.eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃
    have h := log_le_log h₁ h₂
    rw [floorRate,log_rpow h₃] at h
    unfold probe
    linarith
  have h := hrare (fun n => probe (L n) (r n)) (probe_ratio hL hr')
    (probe_diverges hL hr hr₀) hupper
  filter_upwards [hL.eventually (eventually_ge_atTop 1),hp,hr',hbound,hparts,hcomp,
    h.eventually (lt_mem_nhds (show A/2 < A by linarith))] with n hn hf₀ hr₁ hb hm hc hs hprice
  have hrpos := hf₀.trans_le hr₁.1
  rw [probe_rare hrpos,lt_div_iff₀ hrpos] at hs
  have hlong' := (abs_le.mp (hb _ hr₁)).1
  have hparts' := hm _ (probe_bounds hn hr₁)
  have hc' := hc (probe (L n) (r n)) (by unfold probe; linarith)
  linarith

end OracleCount.Penalised.Extreme.Fast.LossProbe
