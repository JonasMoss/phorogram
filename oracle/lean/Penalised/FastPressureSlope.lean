module
public import Penalised.FastResponseProfile
public import Penalised.FastMarkedBase
import Mathlib.Tactic

/-! Control a moving supporting slope from unit price increments. No derivative at a selected price is needed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureSlope
open Real MeasureTheory Set Filter Topology MarkedBase LongResponse
open scoped Classical

variable {F j : ℝ → ℝ} {L p r q x : ℕ → ℝ} {u K : ℝ}

def pos (p : ℝ) := 1/√p
def span (p r : ℝ) := 1 + |p-r|

/-- F is the concave pressure cost in Brownian amplitude, j is a chosen
supporting slope at inverse square root price. Extend j constantly below one. -/
structure Shape (F j : ℝ → ℝ) : Prop where
  cont : Continuous F
  origin : F 0 = 3/2
  mono : Monotone j
  bounded : ∃ M > (0:ℝ), ∀ p ≥ 1, |j p| ≤ M
  supports : ∀ p ≥ 1, ∀ q ≥ 1, F (pos q) ≤ F (pos p) + j p * (pos q - pos p)
  unit : Tendsto (fun p => √p * (j (p+1) - j p)) atTop (𝓝 0)

theorem span_pos (x y : ℝ) : 0 < span x y := by unfold span; positivity

theorem zero_bounded {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hv : ∀ᶠ i in atTop, |v i| ≤ K) : Tendsto (fun i => u i*v i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := hu.abs.mul_const K
  rw [abs_zero,zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hv] with i hi
  rw [Function.comp_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

theorem unit_bound (H : Shape F j) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ t ≥ B, ∀ a ≥ t/2, ∀ b ≥ t/2,
      √t * |j a - j b| ≤ span a b * ε := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (H.unit.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨max 1 (2*m),fun t ht => ?_⟩
  have h₁ := (le_max_left _ _).trans ht
  have h₂ := (le_max_right _ _).trans ht
  have ht' : 0 < t := by linarith
  have hs := sqrt_pos_of_pos ht'
  have ordered (a b : ℝ) (ha : t/2 ≤ a) (hab : a ≤ b) :
      √t * (j b-j a) ≤ (1+(b-a))*ε := by
    have hu (z : ℝ) (hz : z ∈ Icc a b) : j (z+1)-j z ≤ ε/√t := by
      have hzt : t/2 ≤ z := ha.trans hz.1
      have hsq : √t ≤ 2*√z := by
        rw [sqrt_le_iff, mul_pow,sq_sqrt (by linarith : 0 ≤ z)]
        constructor <;> nlinarith [sqrt_nonneg z]
      have hi := hm z (by linarith)
      have hn := sub_nonneg.mpr (H.mono (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) :
        z ≤ z+1))
      rw [le_div_iff₀ hs]
      linarith only [hi,mul_le_mul_of_nonneg_right hsq hn]
    have h := unit_control H.mono hab (div_nonneg he.le hs.le) hu
    rw [← mul_div_assoc,le_div_iff₀ hs,mul_comm] at h
    exact h
  intro a ha b hb
  unfold span
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (H.mono h)),
      neg_sub,neg_sub]
    exact ordered a b ha h
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (H.mono h))]
  exact ordered b a hb h


structure Near (L p : ℕ → ℝ) : Prop where
  top : Tendsto L atTop atTop
  ratio : Tendsto (fun i => p i/L i) atTop (𝓝 1)

theorem Near.half (h : Near L p) : ∀ᶠ i in atTop, L i/2 ≤ p i := by
  filter_upwards [h.top.eventually (eventually_gt_atTop 0),
    h.ratio.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i hi he
  linarith [(lt_div_iff₀ hi).mp he]

theorem Near.large (h : Near L p) : Tendsto p atTop atTop :=
  tendsto_atTop_mono' atTop h.half (h.top.atTop_div_const (by norm_num))

theorem Near.one (h : Near L p) : ∀ᶠ i in atTop, 1 ≤ p i :=
  h.large.eventually (eventually_ge_atTop _)

theorem Near.shift (h : Near L p) (hx : Tendsto x atTop (𝓝 u)) :
    Near L (fun i => p i * (1 + x i/L i)) := by
  have ht := h.ratio.mul ((hx.div_atTop h.top).const_add 1)
  rw [add_zero,mul_one] at ht
  exact ⟨h.top,ht.congr fun i => by ring⟩

theorem moving (H : Shape F j) (hq : Near L q) (hr : Near L r)
    (hb : ∀ᶠ i in atTop, |q i-p i| ≤ K) :
    Tendsto (fun i => √(L i)*(j (q i)-j (r i))/span (p i) (r i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  let a := (ε/2)/(1+|K|)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨B,hB⟩ := unit_bound H ha
  filter_upwards [hq.top.eventually (eventually_ge_atTop B),hq.half,hr.half,hb]
    with i hi hq' hr' hki
  have hs := span_pos (p i) (r i)
  have hcmp : span (q i) (r i) ≤ span (p i) (r i)*(1+|K|) := by
    unfold span
    linarith only [abs_sub_le (q i) (p i) (r i),hki,le_abs_self K,
      mul_nonneg (abs_nonneg (p i-r i)) (abs_nonneg K)]
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ((hB _ hi _ hq' _ hr').trans
    (mul_le_mul_of_nonneg_right hcmp ha.le)) hs.le) ?_
  unfold a
  field_simp
  linarith

end OracleCount.Penalised.Extreme.Fast.PressureSlope
