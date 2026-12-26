module

public import TwoNormal.HalfLimit
public import TwoNormal.Interface
public import TameBins.FlatEdge
import Mathlib.Tactic

/-!
# The crossings of a line by a uniform sample

`halfMoments`: the first two moments of the number of crossings, for all lines to `d` with
`|d - k| ≤ A √k` at once. The number of crossings and the number of meetings differ by at most 3.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw)
open TameBins.FlatPiece (uniformLaw ups line Nice ups_le cell_meets knots_le_ups rank_lt ae_nice)
open FreeCuts (below upto Knot)

/-! ### Crossings and meetings -/

theorem ups_le_hit {k : ℕ} {Y : Fin k → ℝ} (hY : Nice Y) (d : ℝ) :
    ups (line 0 d) Y (Ioc 0 1) ≤ hitNo d Y + 1 := by
  obtain ⟨Z, h1, h2⟩ := cell_meets (I := Ioc (0 : ℝ) 1) hY.inj 0 d ordConnected_Ioc
  refine h1.trans (Nat.add_le_add_right (Finset.card_le_card fun κ hκ => ?_) 1)
  obtain ⟨hd, ⟨x, hx, h3, h4⟩, ⟨i, -, h5⟩, i', -, h6⟩ := h2 κ hκ
  have h7 : d * x = κ := by rw [← h4]; unfold line; ring
  have h8 : x = κ / d := by rw [eq_div_iff hd.ne', ← h7]; ring
  refine mem_hits.2 ⟨⟨by omega, h6.trans (rank_lt Y i').le⟩, ?_, by rw [← h8, h3]⟩
  rw [← h7]; exact mul_le_of_le_one_right hd.le hx.2

theorem hit_le_ups {k : ℕ} {Y : Fin k → ℝ} (hY : Nice Y) {d : ℝ} (hd : 0 < d) :
    hitNo d Y ≤ ups (line 0 d) Y (Ioc 0 1) + 3 := by
  classical
  let W : Finset Knot := (hits d Y k).image fun j : ℕ => ((j : ℝ) / d, j)
  have h1 := knots_le_ups (c := 0) (d := d) (I := Ioc 0 1) (W := W) hY.inj
    (fun i => Ioo_subset_Ioc_self (hY.mem i)) fun z hz => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      have h2 := (mem_hits.mp hj).2.2
      exact ⟨h2.le, h2.ge.trans (FreeCuts.below_le_upto _ _), by unfold line; field_simp; simp⟩
  have h2 : W.image Prod.snd = hits d Y k := by
    rw [Finset.image_image]; exact Finset.image_id
  have h3 := hY.grid 0 d hd.ne'
  rw [h2] at h1
  change (hits d Y k).card ≤ _
  omega

/-- The crossings are measurable in the sample. -/
theorem measurable_ups {k : ℕ} {v : (Fin k → ℝ) → ℝ → ℝ}
    (hv : ∀ i, Measurable fun Y : Fin k → ℝ => v Y (Y i)) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable fun Y : Fin k → ℝ => ups (v Y) Y I := by
  classical
  have hb (i : Fin k) : Measurable fun Y : Fin k → ℝ => (below Y (Y i) : ℝ) := by
    simp only [below, Finset.card_filter]
    push_cast
    exact Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  have e (Y : Fin k → ℝ) : ups (v Y) Y I = ∑ i, if Y i ∈ I ∧ (below Y (Y i) : ℝ) - v Y (Y i) ∈
      Ioc (-1 : ℝ) 0 then 1 else 0 := by
    rw [← Finset.card_filter, ups, ← Set.ncard_coe_finset]
    congr 1; ext i; simp
  simp_rw [e]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact ((measurable_pi_apply i) hI).inter (((hb i).sub (hv i)) measurableSet_Ioc)

theorem measurable_line_ups (k : ℕ) (c d : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable fun Y : Fin k → ℝ => ups (line c d) Y I :=
  measurable_ups (v := fun _ => line c d) (fun i => by unfold line; fun_prop) hI

/-- A bounded count is integrable, with all its powers. -/
theorem integrable_count {k : ℕ} {N : (Fin k → ℝ) → ℕ} {μ : Measure (Fin k → ℝ)}
    [IsFiniteMeasure μ] (hN : Measurable N) {b : ℕ} (hb : ∀ Y, N Y ≤ b) (j : ℕ) :
    Integrable (fun Y => (N Y : ℝ) ^ j) μ :=
  Integrable.of_bound (((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp hN).pow_const
    j).aestronglyMeasurable ((b : ℝ) ^ j) (.of_forall fun Y => by
      rw [Real.norm_of_nonneg (by positivity)]
      have : (N Y : ℝ) ≤ b := by exact_mod_cast hb Y
      gcongr)

/-! ### The constants -/

theorem div_root (z : ℝ) : z / √2 = √2 * z / 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp; rw [h2]

theorem limit_mean (y : ℝ) : 0 + ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2 + x * |y|)) • (1 : ℝ) =
    √2 * halfMean (|y| / √2) := by
  have h := integral_comp_mul_left_Ioi (fun x => Real.exp (-(x ^ 2 / 2 + x * |y|))) 0
    (show 0 < √2 by positivity)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [mul_zero, smul_eq_mul] at h
  have e : halfMean (|y| / √2) = ∫ x in Ioi (0 : ℝ), Real.exp (-((√2 * x) ^ 2 / 2 + √2 * x * |y|)) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; congr 1
    rw [mul_pow, h2, div_root]; ring
  rw [e, h, ← mul_assoc, mul_inv_cancel₀ (by positivity)]; simp

theorem limit_second (y : ℝ) : 0 ^ 2 + ∫ x in Ioi (0 : ℝ),
    Real.exp (-(x ^ 2 / 2 + x * |y|)) • (2 * x) = 2 * halfSecond (|y| / √2) := by
  have h := integral_comp_mul_left_Ioi (fun x => Real.exp (-(x ^ 2 / 2 + x * |y|)) * (2 * x)) 0
    (show 0 < √2 by positivity)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [mul_zero, smul_eq_mul] at h
  have e : 2 * halfSecond (|y| / √2) = √2 * ∫ x in Ioi (0 : ℝ),
      Real.exp (-((√2 * x) ^ 2 / 2 + √2 * x * |y|)) * (2 * (√2 * x)) := by
    rw [halfSecond, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e1 : -x ^ 2 - 2 * x * (|y| / √2) = -((√2 * x) ^ 2 / 2 + √2 * x * |y|) := by
      rw [mul_pow, h2, div_root]; ring
    simp only [e1]
    linear_combination -2 * x * Real.exp (-((√2 * x) ^ 2 / 2 + √2 * x * |y|)) * h2
  rw [e, h, ← mul_assoc, mul_inv_cancel₀ (by positivity)]; simp

/-! ### The limit along a sequence -/

theorem ups_limit {κ : ℕ → ℕ} {d : ℕ → ℝ} {D : ℝ} (hκ : Tendsto κ atTop atTop)
    (hD : Tendsto (fun i => (d i - κ i) / √(κ i)) atTop (𝓝 D)) :
    Tendsto (fun i => (∫ Y, (ups (line 0 (d i)) Y (Ioc 0 1) : ℝ) ∂iidLaw uniformLaw (κ i)) /
      √(κ i)) atTop (𝓝 (√2 * halfMean (|D| / √2))) ∧
    Tendsto (fun i => (∫ Y, (ups (line 0 (d i)) Y (Ioc 0 1) : ℝ) ^ 2 ∂iidLaw uniformLaw (κ i)) /
      κ i) atTop (𝓝 (2 * halfSecond (|D| / √2))) := by
  have m1 := hit_tendsto hκ hD (g := fun x => x) (g' := fun _ => 1) (fun x => hasDerivAt_id x)
    continuous_const (C := 1) (fun x hx => by simp; linarith)
  have m2 := hit_tendsto hκ hD (g := fun x => x ^ 2) (g' := fun x => 2 * x)
    (fun x => by simpa using hasDerivAt_pow 2 x) (by fun_prop) (C := 2)
    (fun x hx => by rw [Real.norm_of_nonneg (by positivity)]; linarith)
  rw [limit_mean] at m1
  rw [limit_second] at m2
  have hev : ∀ᶠ i in atTop, 0 < κ i ∧ 0 < d i := by
    filter_upwards [hκ.eventually_gt_atTop 0, (dist_small hκ hD).eventually
      (gt_mem_nhds one_pos)] with i h1 h2
    rw [div_lt_one (by exact_mod_cast h1)] at h2
    exact ⟨h1, by have := (abs_lt.1 h2).1; linarith⟩
  have s0 := tendsto_inv_atTop_zero.comp (sqrt_top hκ)
  let H (i : ℕ) (j : ℕ) := ∫ Y, (hitNo (d i) Y : ℝ) ^ j ∂iidLaw uniformLaw (κ i)
  let U (i : ℕ) (j : ℕ) := ∫ Y, (ups (line 0 (d i)) Y (Ioc 0 1) : ℝ) ^ j ∂iidLaw uniformLaw (κ i)
  have m1' : Tendsto (fun i => H i 1 / √(κ i)) atTop (𝓝 (√2 * halfMean (|D| / √2))) :=
    m1.congr fun i => by simp only [H, pow_one, integral_div]
  have m2' : Tendsto (fun i => H i 2 / κ i) atTop (𝓝 (2 * halfSecond (|D| / √2))) :=
    m2.congr fun i => by simp only [H, div_pow, integral_div, Real.sq_sqrt (Nat.cast_nonneg _)]
  have iH (i j : ℕ) : Integrable (fun Y => (hitNo (d i) Y : ℝ) ^ j) (iidLaw uniformLaw (κ i)) :=
    integrable_count (measurable_hitNo _) (hitNo_le _) j
  have iU (i j : ℕ) : Integrable (fun Y => (ups (line 0 (d i)) Y (Ioc 0 1) : ℝ) ^ j)
      (iidLaw uniformLaw (κ i)) :=
    integrable_count (measurable_line_ups _ _ _ measurableSet_Ioc) (ups_le _ · _) j
  have near : ∀ᶠ i in atTop, ∀ᵐ Y ∂iidLaw uniformLaw (κ i),
      |(ups (line 0 (d i)) Y (Ioc 0 1) : ℝ) - hitNo (d i) Y| ≤ 3 := by
    filter_upwards [hev] with i h
    filter_upwards [ae_nice (κ i)] with Y hY
    have a : (ups (line 0 (d i)) Y (Ioc 0 1) : ℝ) ≤ hitNo (d i) Y + 1 := by
      exact_mod_cast ups_le_hit hY (d i)
    have b : (hitNo (d i) Y : ℝ) ≤ ups (line 0 (d i)) Y (Ioc 0 1) + 3 := by
      exact_mod_cast hit_le_ups hY h.2
    rw [abs_le]; constructor <;> linarith
  have c1 : Tendsto (fun i => U i 1 / √(κ i) - H i 1 / √(κ i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using s0.const_mul 3)
    filter_upwards [near] with i h
    rw [← sub_div, ← integral_sub (iU i 1) (iH i 1), Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← div_eq_mul_inv]
    gcongr
    have h5 : ∀ᵐ Y ∂iidLaw uniformLaw (κ i), ‖(ups (line 0 (d i)) Y (Ioc 0 1) : ℝ) ^ 1 -
        (hitNo (d i) Y : ℝ) ^ 1‖ ≤ 3 := h.mono fun Y hY => by rwa [pow_one, pow_one]
    have h6 := norm_integral_le_of_norm_le_const h5
    rwa [probReal_univ, mul_one] at h6
  have c2 : Tendsto (fun i => U i 2 / κ i - H i 2 / κ i) atTop (𝓝 0) := by
    have h0 := ((m1'.mul s0).const_mul 6).add ((s0.pow 2).const_mul 9)
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [near, hev] with i h h2
    have hi : (0 : ℝ) < κ i := by exact_mod_cast h2.1
    have hs := Real.sqrt_pos.2 hi
    have e2 : √(κ i : ℝ) ^ 2 = κ i := Real.sq_sqrt hi.le
    have e3 : 6 * (H i 1 / √(κ i) * (√(κ i))⁻¹) + 9 * (√(κ i))⁻¹ ^ 2 = (6 * H i 1 + 9) / κ i := by
      field_simp; rw [e2]; ring
    simp only [Function.comp]
    rw [e3, ← sub_div, ← integral_sub (iU i 2) (iH i 2), Real.norm_eq_abs, abs_div, abs_of_pos hi]
    gcongr
    have e4 : 6 * H i 1 + 9 = ∫ Y, (6 * (hitNo (d i) Y : ℝ) ^ 1 + 9) ∂iidLaw uniformLaw (κ i) := by
      rw [integral_add ((iH i 1).const_mul 6) (integrable_const _), integral_const_mul]; simp [H]
    rw [e4]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((iU i 2).sub (iH i 2)).norm (((iH i 1).const_mul 6).add (integrable_const _)) ?_)
    filter_upwards [h] with Y hY
    set a : ℝ := (ups (line 0 (d i)) Y (Ioc 0 1) : ℝ)
    set b : ℝ := (hitNo (d i) Y : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hb : 0 ≤ b := Nat.cast_nonneg _
    rw [abs_le] at hY
    change |a ^ 2 - b ^ 2| ≤ 6 * b ^ 1 + 9
    rw [pow_one, abs_le]; constructor <;> nlinarith [hY.1, hY.2]
  constructor
  · have := c1.add m1'
    simp only [sub_add_cancel, zero_add] at this
    exact this.congr fun i => by simp only [U, pow_one]
  · have := c2.add m2'
    simp only [sub_add_cancel, zero_add] at this
    exact this

/-- **The crossings of a line by a uniform sample.** -/
theorem halfMoments : HalfMoments := by
  intro A η hη
  by_contra hc
  obtain ⟨κ, hκ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
  push Not at h
  choose d hd h using h
  have hb (i : ℕ) : (d i - κ i) / √(κ i) ∈ Icc (-|A|) |A| := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (abs_nonneg A) ((hd i).trans ?_)
    gcongr; exact le_abs_self A
  obtain ⟨D, -, ψ, hψ, hD⟩ := isCompact_Icc.tendsto_subseq hb
  have hκψ : Tendsto (κ ∘ ψ) atTop atTop := hκ.tendsto_atTop.comp hψ.tendsto_atTop
  obtain ⟨h1, h2⟩ := ups_limit (κ := κ ∘ ψ) (d := d ∘ ψ) hκψ hD
  have h3 : Tendsto (fun i => |d (ψ i) - κ (ψ i)| / √(2 * κ (ψ i))) atTop (𝓝 (|D| / √2)) := by
    refine (hD.abs.div_const √2).congr fun i => ?_
    simp only [Function.comp]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_div, Real.sqrt_mul zero_le_two, mul_comm √2]
  have g1 := h1.sub (((continuous_halfMean.tendsto _).comp h3).const_mul √2)
  have g2 := h2.sub (((continuous_halfSecond.tendsto _).comp h3).const_mul 2)
  rw [sub_self] at g1 g2
  have e1 := g1.abs.eventually (gt_mem_nhds (by simpa using hη))
  have e2 := g2.abs.eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨i, e1, e2⟩ := (e1.and e2).exists
  exact absurd e2 (not_lt.2 (h (ψ i) e1.le).le)

end TwoNormal
