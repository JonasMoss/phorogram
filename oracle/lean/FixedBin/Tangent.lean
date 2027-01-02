module

public import FixedBin.Comparison
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic

/-! Local deterministic limits in the probability clock for
oracle/note/fixed-bin/README.md, “Different orders at the winning cut”.
The continuous divided difference of the distribution function handles a trial
at the center itself, including when the empirical mass error is nonzero. -/

open Set Filter Topology Real
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- The factor left after removing the root at the chosen center. -/
def coefficient (s t : ℝ) : ℝ :=
  quotient (√11) (2*t-1) * (if s = first then (t-second)^2 else (t-first)^4)

/-- Leading population loss per power of the probability increment. -/
def drift (s : ℝ) : ℝ := coefficient s s / f s ^ order s

/-- Displacements of the cut and the two population heights in clock time. -/
def tangent (s u : ℝ) : ℝ × ℝ × ℝ :=
  (u/f s, ((f s - F s/s)/s * (u/f s), ((1-F s)/(1-s) - f s)/(1-s) * (u/f s)))

/-- The fitted pair of heights and cut, centered and divided by their common scale. -/
def scaled (n : ℕ) (s p t : ℝ) : ℝ × ℝ × ℝ :=
  ((t-s)/radius n s,
    ((p/t - F s/s)/radius n s, ((1-p)/(1-t) - (1-F s)/(1-s))/radius n s))

theorem drift_pos {s : ℝ} (hs : s = first ∨ s = second) : 0 < drift s := by
  have ht := cuts_unit (center_mem hs)
  have hq : 0 < quotient (√11) (2*s-1) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/25)
      (quotient_bounds (y := 2*s-1) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])).1
  refine div_pos (mul_pos hq ?_) (pow_pos (f_pos s ht) _)
  rcases hs with rfl | rfl <;> norm_num [first, second]

@[fun_prop] theorem continuous_tangent (s : ℝ) : Continuous (tangent s) := by
  unfold tangent
  fun_prop

private theorem coefficient_factor {s t : ℝ} (hs : s = first ∨ s = second) (ht : t ∈ cuts) :
    65/64 - M t = coefficient s t * (t-s) ^ order s := by
  rw [gap_eq (by linarith [ht.1]) (by linarith [ht.2])]
  rcases hs with rfl | rfl <;>
    simp only [coefficient, order, show second ≠ first by norm_num [first, second], ↓reduceIte]
  ring

private theorem coefficient_continuous (s : ℝ) : Continuous (coefficient s) := by
  unfold coefficient quotient
  by_cases h : s = first <;> simp only [h, ↓reduceIte] <;> fun_prop

/-- In the variables t, q = (p - F t)/r and u = (F t - F s)/r,
there is no division by the vanishing radius. -/
private def profile (s t q u : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let v := u / dslope F s t
  (coefficient s t * v ^ order s,
    v, (q+u - F s/s*v)/t, ((1-F s)/(1-s)*v - (q+u))/(1-t))

private theorem profile_center {s : ℝ} (hs : s = first ∨ s = second) (u : ℝ) :
    profile s s 0 u = (drift s * u ^ order s, tangent s u) := by
  have ht := center_mem hs
  have h₀ : 0 < s := by linarith [ht.1]
  have h₁ : 0 < 1-s := by linarith [ht.2]
  have hf := f_pos s (cuts_unit ht)
  simp only [profile, dslope_same, (hasDerivAt_F s).deriv, drift, tangent, Prod.mk.injEq,
    true_and, div_pow]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem divided_ne {s t : ℝ} (hs : s ∈ cuts) (ht : t ∈ cuts) : dslope F s t ≠ 0 := by
  intro hz
  have h := sub_smul_dslope F s t
  rw [hz, smul_zero] at h
  have he := F_strictMonoOn.injOn (cuts_unit ht) (cuts_unit hs) (sub_eq_zero.mp h.symm)
  rw [he, dslope_same, (hasDerivAt_F s).deriv] at hz
  exact (f_pos s (cuts_unit hs)).ne' hz

private theorem profile_scaled {n : ℕ} (hn : 1 ≤ n) {s t u : ℝ}
    (hs : s = first ∨ s = second) (ht : t ∈ cuts) (p : ℝ)
    (hu : F t - F s = radius n s * u) :
    profile s t ((p-F t)/radius n s) u =
      (√(n:ℝ)*(65/64-M t)/√(radius n s), scaled n s p t) := by
  have hr : 0 < radius n s := scale_pos hn _
  have hd := divided_ne (center_mem hs) ht
  have hv : u / dslope F s t = (t-s)/radius n s := by
    rw [div_eq_div_iff hd hr.ne', mul_comm u]
    rw [← hu]
    exact (sub_smul_dslope F s t).symm
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht₁ : 0 < 1-t := by linarith [ht.2]
  have hs₀ : 0 < s := by linarith [(center_mem hs).1]
  have hs₁ : 0 < 1-s := by linarith [(center_mem hs).2]
  have hbal : √(n:ℝ) * radius n s ^ order s = √(radius n s) := balance hn (order_ge s)
  simp only [profile, hv, scaled, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [coefficient_factor hs ht, ← hbal, div_pow]
    have hn' : 0 < (n:ℝ) := by positivity
    field_simp
  · rw [show u = (F t - F s)/radius n s from (eq_div_iff hr.ne').mpr (by rw [hu, mul_comm])]
    field_simp
    ring
  · rw [show u = (F t - F s)/radius n s from (eq_div_iff hr.ne').mpr (by rw [hu, mul_comm])]
    field_simp
    ring

private theorem profile_continuousAt {s : ℝ} (hs : s = first ∨ s = second) (u : ℝ) :
    ContinuousAt (fun z : (ℝ × ℝ) × ℝ => profile s z.1.1 z.1.2 z.2) ((s,0),u) := by
  have ht := center_mem hs
  have h₀ : s ≠ 0 := by linarith [ht.1]
  have h₁ : 1-s ≠ 0 := by linarith [ht.2]
  have hd := continuousAt_dslope_same.mpr (hasDerivAt_F s).differentiableAt
  have hne := divided_ne ht ht
  have hc := coefficient_continuous s
  unfold profile
  fun_prop (disch := first | exact hne | exact h₀ | exact h₁)

/-- Compactness in u makes the local comparison uniform. -/
private theorem profile_uniform {s : ℝ} (hs : s = first ∨ s = second)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (s,0), ∀ u ∈ Icc (-R) R,
      dist (profile s x.1 x.2 u) (drift s * u ^ order s, tangent s u) ≤ ε := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u _
  have ha := (profile_continuousAt hs u).tendsto
  have hb : Continuous (fun z : (ℝ × ℝ) × ℝ => (drift s * z.2 ^ order s, tangent s z.2)) := by
    fun_prop
  have h := ha.dist hb.continuousAt.tendsto
  have hl : dist (profile s s 0 u) (drift s * u ^ order s, tangent s u) < ε := by
    rw [profile_center hs, dist_self]; exact hε
  exact (h.eventually (gt_mem_nhds hl)).mono fun _ he => he.le

theorem local_tangent {s : ℝ} (hs : s = first ∨ s = second)
    {R K ε : ℝ} (hR : 0 < R) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ cuts, ∀ p : ℝ, |p - F t| ≤ K / √(n:ℝ) →
      ∀ u : ℝ, |u| ≤ R → F t - F s = radius n s * u →
      |√(n:ℝ) * (65/64 - M t) / √(radius n s) - drift s * u ^ order s| ≤ ε ∧
        dist (scaled n s p t) (tangent s u) ≤ ε := by
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.mp (profile_uniform hs R hε)
  have hz : Tendsto (fun n => radius n s) atTop (𝓝 0) := scale_zero (order_ge s)
  filter_upwards [hz.eventually (gt_mem_nhds (show 0 < δ/(2*R) by positivity)),
    small_log (order_ge s) 0 (2*K) hδ, eventually_ge_atTop 1] with n hr hk hn t ht p hp u hu hf
  have hr₀ : 0 < radius n s := scale_pos hn _
  have h₁ : |t-s| < δ := by
    have h := (F_sub_bounds (cuts_unit (center_mem hs)) (cuts_unit ht)).1
    rw [hf, abs_mul, abs_of_pos hr₀] at h
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*R)).mp hr,
      mul_le_mul_of_nonneg_left hu hr₀.le]
  have h₂ : |(p-F t)/radius n s| < δ := by
    rw [abs_div, abs_of_pos hr₀, div_lt_iff₀ hr₀]
    refine hp.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    change 0 * log n + 2*K ≤ δ * radius n s * √(n:ℝ) at hk
    linarith
  have hd : dist (t, (p-F t)/radius n s) (s, (0:ℝ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨h₁, h₂⟩
  have h := hc hd u (abs_le.mp hu)
  change dist (profile s t ((p-F t)/radius n s) u) _ ≤ ε at h
  rw [profile_scaled hn hs ht p hf, Prod.dist_eq, max_le_iff, Real.dist_eq] at h
  exact h

theorem local_trial {s : ℝ} (hs : s = first ∨ s = second) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ R → ∃ t ∈ cuts, F t - F s = radius n s * u := by
  have hz : Tendsto (fun n => radius n s) atTop (𝓝 0) := scale_zero (order_ge s)
  have ht := cuts_unit (center_mem hs)
  have hl : 1/10 < s := by rcases hs with rfl | rfl <;> norm_num [first, second]
  have hr : s < 9/10 := by rcases hs with rfl | rfl <;> norm_num [first, second]
  have hl' := F_strictMonoOn (show 1/10 ∈ Icc (0:ℝ) 1 by norm_num) ht hl
  have hr' := F_strictMonoOn ht (show 9/10 ∈ Icc (0:ℝ) 1 by norm_num) hr
  filter_upwards [hz.eventually (gt_mem_nhds (div_pos (sub_pos.mpr hl') hR)),
    hz.eventually (gt_mem_nhds (div_pos (sub_pos.mpr hr') hR)), eventually_ge_atTop 1]
    with n hn₁ hn₂ hn u hu
  have hp : 0 < radius n s := scale_pos hn _
  have hub : |radius n s*u| ≤ radius n s*R := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hu hp.le
  have hmem : F s + radius n s*u ∈ Icc (F (1/10)) (F (9/10)) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hub
    constructor <;> linarith [(lt_div_iff₀ hR).mp hn₁, (lt_div_iff₀ hR).mp hn₂]
  obtain ⟨t, ht', he⟩ := intermediate_value_Icc (by norm_num) continuous_F.continuousOn hmem
  exact ⟨t, ht', by linarith⟩

end OracleCount.FixedBin
