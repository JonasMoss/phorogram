module
public import Penalised.FastStationaryMean
import Mathlib.Tactic

/-! The full empirical loss near a zero of the derivative, including both crossing bins. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryCore
open Real Set MeasureTheory Filter Topology ScanSampleRate StationaryGeometry StationaryWindow StationaryRisk Polynomial StationaryMean
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

variable {k : ℕ} {x t : ℝ} {u : ℕ → ℝ} {P : Polynomial ℝ}

def band (x t : ℝ) : ℝ × ℝ := (max 0 (x-t), min 1 (x+t))
def rate (k : ℕ) (t : ℝ) := (t^(2*k))^((↑(3:ℕ) : ℝ)⁻¹)
def span (k : ℕ) (t L : ℝ) := min L (rate k t)⁻¹

theorem inside (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) : Bias.Inside (band x t) := by
  refine ⟨le_max_left ..,max_lt (lt_min zero_lt_one (by linarith [hx.1]))
    (lt_min (by linarith [hx.2]) (by linarith)),min_le_left ..⟩

theorem power_zero {j : ℕ} (hj : j ≠ 0) (hu : ∀ᶠ i in atTop, 0 ≤ u i)
    (hz : Tendsto (fun i => u i ^ j) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  have hp : 0 < (j:ℝ)⁻¹ := by positivity
  have ht := hz.rpow_const (Or.inr hp.le)
  rw [zero_rpow hp.ne'] at ht
  exact ht.congr' (hu.mono fun _ hi => pow_rpow_inv_natCast hi hj)

theorem rates (hV : Tendsto V atTop atTop) (hu : ∀ᶠ i in atTop, 0 < u i)
    (hz : Tendsto (fun i => V i ^ 3 * u i ^ (2*k+3)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) ∧
    Tendsto (fun i => V i * u i * rate k (u i)) atTop (𝓝 0) := by
  constructor
  · refine power_zero (j := 2*k+3) (by omega) (hu.mono fun _ h => h.le) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (hu.mono fun _ h => pow_nonneg h.le _) ?_
    filter_upwards [hu,hV.eventually (eventually_ge_atTop 1)] with i hi hL
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)
  refine power_zero (j := 3) (by decide) ?_ (hz.congr' ?_)
  · filter_upwards [hu,hV.eventually (eventually_gt_atTop 0)] with i hi hL
    unfold rate; positivity
  filter_upwards [hu] with i hi
  rw [mul_pow,mul_pow,rate,rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ) ≠ 0),
    pow_add]
  ring

theorem scale (hx : x ∈ Icc (0:ℝ) 1) (hV : Tendsto V atTop atTop)
    (hu : ∀ᶠ i in atTop, 0 < u i)
    (hz : Tendsto (fun i => V i ^ 3 * u i ^ (2*k+3)) atTop (𝓝 0)) :
    Tendsto (fun i => V i*((band x (u i)).2-(band x (u i)).1)/span k (u i) (V i))
      atTop (𝓝 0) := by
  obtain ⟨h₀,h₁⟩ := rates hV hu hz
  have ht := (h₀.add h₁).const_mul 2
  rw [add_zero,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hu,hV.eventually (eventually_gt_atTop 0)] with i hi hL
    have := sub_pos.mpr (inside hx hi).2.1
    unfold span rate
    positivity
  filter_upwards [hu,hV.eventually (eventually_gt_atTop 0)] with i hi hL
  have hr : 0 < rate k (u i) := by unfold rate; positivity
  have hw : (band x (u i)).2-(band x (u i)).1 ≤ 2*u i := by
    change min (1:ℝ) (x+u i)-max 0 (x-u i) ≤ _
    linarith [min_le_right (1:ℝ) (x+u i),le_max_right (0:ℝ) (x-u i)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hL.le)
    (show 0 ≤ span k (u i) (V i) by unfold span;positivity)).trans ?_
  unfold span
  rcases le_total (V i) (rate k (u i))⁻¹ with h|h
  · rw [min_eq_left h,mul_div_cancel_left₀ _ hL.ne']
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) zero_le_two
  rw [min_eq_right h,div_inv_eq_mul]
  linarith only [hi]

theorem windows (hf : ∀ y ∈ Icc (0:ℝ) 1, f y = P.eval y)
    (hx : x ∈ Icc (0:ℝ) 1) (hd : (X-Polynomial.C x)^k ∣ P.derivative) :
    ∃ T ≥ (0:ℝ), ∀ L ≥ (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 1,
      Window f (band x t) T L (span k t L) (T*t^k) := by
  obtain ⟨Q,hQ⟩ := hd
  obtain ⟨z,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    Q.continuous.abs.continuousOn
  let T := |Q.eval z|
  have hT : 0 ≤ T := abs_nonneg _
  refine ⟨T,hT,?_⟩
  intro L hL t ht
  have ht' := ht.1
  have hi := inside hx ht'
  have hr : 0 < rate k t := by unfold rate; positivity
  have hu : rate k t ≤ 1 := rpow_le_one (by positivity) (pow_le_one₀ ht'.le ht.2) (by positivity)
  refine ⟨hi,⟨le_min hL (by rwa [one_le_inv₀ hr]),
    (min_le_left ..).trans (le_self_pow₀ hL (by decide : (3:ℕ) ≠ 0))⟩,
    by positivity,StationaryGeometry.lip hf hi.1 hi.2.2 ?_,?_⟩
  · intro y hy
    have hy₀ := Icc_subset_Icc hi.1 hi.2.2 hy
    have hy' : |y-x| ≤ t := by
      change max 0 (x-t) ≤ y ∧ y ≤ min 1 (x+t) at hy
      rw [abs_le]
      constructor <;> linarith [(max_le_iff.mp hy.1).2,(le_min_iff.mp hy.2).2]
    rw [hQ,eval_mul,eval_pow,eval_sub,eval_X,eval_C,abs_mul,abs_pow,mul_comm T]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy' _) (hmax hy₀) (abs_nonneg _)
      (by positivity)
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hspan : 0 ≤ span k t L := by unfold span; positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hspan (min_le_right ..) 3)
    (sq_nonneg _)).trans_eq ?_
  rw [inv_pow,rate,rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ) ≠ 0),
    mul_comm 2 k,pow_mul,mul_pow]
  field_simp

variable {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins} {Z : ℕ → ℝ}

/-- The whole loss on bins meeting a stationary neighbourhood vanishes at the
price resolution, including when the neighbourhood contains many fitted bins. -/
theorem negligible (r : LocateBudget.Row N V W A Z f α fit) (hf : H1Density f)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y)
    (hP : ∀ y ∈ Icc (0:ℝ) 1, f y = P.eval y) (hg : 0 ≤ γ)
    (hx : x ∈ Icc (0:ℝ) 1) (hd : (X-Polynomial.C x)^k ∣ P.derivative)
    (hu : ∀ᶠ i in atTop, 0 < u i)
    (hz : Tendsto (fun i => V i ^ 3 * u i ^ (2*k+3)) atTop (𝓝 0)) :
    Tendsto (fun i => StationaryMean.mean f γ (W i) (fit i) (band x (u i))) atTop (𝓝 0) := by
  obtain ⟨T,_,hT⟩ := windows hP hx hd
  refine StationaryMean.vanish (T := T) (S₀ := fun i => T*u i^k)
    (R₀ := fun i => span k (u i) (V i)) r hf hp hP hg ?_ (scale hx r.reg.level hu hz)
  filter_upwards [r.reg.level.eventually (eventually_ge_atTop 1),hu,
    (rates r.reg.level hu hz).1.eventually (gt_mem_nhds zero_lt_one)] with i hL hi h₁
  exact hT _ hL _ ⟨hi,h₁.le⟩

theorem power (r : LocateBudget.Row N V W A Z f α fit) (hf : H1Density f)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y)
    (hP : ∀ y ∈ Icc (0:ℝ) 1, f y = P.eval y) (hg : 0 ≤ γ)
    (hx : x ∈ Icc (0:ℝ) 1) (hd : (X-Polynomial.C x)^k ∣ P.derivative)
    {β : ℝ} (hβ : 3 < β*((2*k+3:ℕ):ℝ)) :
    Tendsto (fun i => StationaryMean.mean f γ (W i) (fit i) (band x ((V i)^(-β)))) atTop (𝓝 0) := by
  refine negligible (u:=fun i => (V i)^(-β)) r hf hp hP hg hx hd ?_ ?_
  · filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
    positivity
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp r.reg.level).congr' ?_
  filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
  change (V i)^(-(β*((2*k+3:ℕ):ℝ)-3)) = _
  rw [← Real.rpow_mul_natCast hi.le, ← Real.rpow_natCast (V i) 3, ← Real.rpow_add hi]
  congr 1
  push_cast
  ring

theorem stationary (r : LocateBudget.Row N V W A Z f α fit) (hf : H1Density f)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y)
    (hP : ∀ y ∈ Icc (0:ℝ) 1, f y = P.eval y) (hg : 0 ≤ γ)
    (hx : x ∈ Icc (0:ℝ) 1) (hd : P.derivative.eval x = 0) :
    Tendsto (fun i => StationaryMean.mean f γ (W i) (fit i) (band x ((V i)^(-(1:ℝ))))) atTop (𝓝 0) := by
  exact power (k:=1) (β:=1) r hf hp hP hg hx
    (by rw [pow_one];exact Polynomial.dvd_iff_isRoot.mpr hd) (by norm_num)

end OracleCount.Penalised.Extreme.Fast.StationaryCore
