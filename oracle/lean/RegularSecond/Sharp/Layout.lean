module

public import RegularSecond.Sharp.Bump

/-! # A density with bumps at powers of two

Bump j has mass p j, width w j and its left end at 2 ^ e j. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- Masses, widths and places of the bumps. -/
structure Layout where
  p : ℕ → ℝ
  w : ℕ → ℝ
  e : ℕ → ℕ
  p_pos : ∀ j, 0 < p j
  w_pos : ∀ j, 0 < w j
  w_le : ∀ j, w j ≤ 1
  p_le : ∀ j, p j ≤ w j ^ 2
  mass : HasSum p 1
  e_zero : 1 ≤ e 0
  e_mono : StrictMono e
  slope : Summable fun j => p j ^ 2 / w j ^ 3

namespace Layout
variable (L : Layout)

def x (j : ℕ) : ℝ := 2 ^ L.e j

/-- The place of bump j. -/
def S (j : ℕ) : Set ℝ := Icc (L.x j) (L.x j + L.w j)

def bump (j : ℕ) (y : ℝ) : ℝ := L.p j / L.w j * psi ((y - L.x j) / L.w j)

def bump' (j : ℕ) (y : ℝ) : ℝ := L.p j / L.w j ^ 2 * psi' ((y - L.x j) / L.w j)

def f (y : ℝ) : ℝ := ∑' j, L.bump j y

def f' (y : ℝ) : ℝ := ∑' j, L.bump' j y

theorem two_le_x (j : ℕ) : 2 ≤ L.x j := by
  have : 1 ≤ L.e j := L.e_zero.trans (L.e_mono.monotone (Nat.zero_le j))
  have h := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) this
  rw [pow_one] at h
  exact h

theorem x_step {i j : ℕ} (hij : i < j) : 2 * L.x i ≤ L.x j := by
  have := L.e_mono hij
  calc 2 * L.x i = 2 ^ (L.e i + 1) := by rw [x, pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ one_le_two this

theorem lt_x (j : ℕ) : (j:ℝ) < L.x j := by
  have h1 : j ≤ L.e j := L.e_mono.id_le j
  calc (j:ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
    _ ≤ _ := pow_le_pow_right₀ one_le_two h1

theorem sep (i j : ℕ) (hij : i ≠ j) : ∀ x ∈ L.S i, ∀ y ∈ L.S j, 1 ≤ |x - y| := by
  have key : ∀ i j, i < j → ∀ x ∈ L.S i, ∀ y ∈ L.S j, 1 ≤ y - x := fun i j h x hx y hy => by
    linarith [L.x_step h, hx.2, hy.1, L.w_le i, L.two_le_x i]
  intro x hx y hy
  rcases lt_or_gt_of_ne hij with h | h
  · rw [abs_sub_comm]; exact (key i j h x hx y hy).trans (le_abs_self _)
  · exact (key j i h y hy x hx).trans (le_abs_self _)

theorem not_mem {i j : ℕ} (hij : i ≠ j) {y : ℝ} (hy : y ∈ L.S i) : y ∉ L.S j := fun h => by
  have := L.sep i j hij y hy y h
  simp at this
  linarith

theorem arg_not_mem {j : ℕ} {y : ℝ} (hy : y ∉ L.S j) : (y - L.x j) / L.w j ∉ Ioo (0:ℝ) 1 := by
  rintro ⟨h1, h2⟩
  have hw := L.w_pos j
  rw [div_lt_one hw] at h2
  have := (div_pos_iff_of_pos_right hw).mp h1
  exact hy ⟨by linarith, by linarith⟩

theorem bump_zero {j : ℕ} {y : ℝ} (hy : y ∉ L.S j) : L.bump j y = 0 := by
  rw [bump, psi_eq_zero (L.arg_not_mem hy), mul_zero]

theorem bump'_zero {j : ℕ} {y : ℝ} (hy : y ∉ L.S j) : L.bump' j y = 0 := by
  rw [bump', psi'_eq_zero (L.arg_not_mem hy), mul_zero]

theorem f_eq {j : ℕ} {y : ℝ} (hy : y ∈ L.S j) : L.f y = L.bump j y :=
  tsum_eq_single j fun _ hi => L.bump_zero (L.not_mem hi.symm hy)

theorem f'_eq {j : ℕ} {y : ℝ} (hy : y ∈ L.S j) : L.f' y = L.bump' j y :=
  tsum_eq_single j fun _ hi => L.bump'_zero (L.not_mem hi.symm hy)

theorem supp (y : ℝ) (hy : L.f y ≠ 0) : ∃ j, y ∈ L.S j := by
  by_contra h
  push Not at h
  exact hy (by simp [f, fun j => L.bump_zero (h j)])

theorem supp' (y : ℝ) (hy : L.f' y ≠ 0) : ∃ j, y ∈ L.S j := by
  by_contra h
  push Not at h
  exact hy (by simp [f', fun j => L.bump'_zero (h j)])

theorem f_sum {n : ℕ} {y : ℝ} (hy : y < n) : L.f y = ∑ j ∈ Finset.range n, L.bump j y :=
  tsum_eq_sum fun j hj => L.bump_zero fun h => by
    have : (n:ℝ) ≤ j := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hj)
    linarith [L.lt_x j, h.1]

theorem f'_sum {n : ℕ} {y : ℝ} (hy : y < n) : L.f' y = ∑ j ∈ Finset.range n, L.bump' j y :=
  tsum_eq_sum fun j hj => L.bump'_zero fun h => by
    have : (n:ℝ) ≤ j := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hj)
    linarith [L.lt_x j, h.1]

theorem bump_nonneg (j : ℕ) (y : ℝ) : 0 ≤ L.bump j y :=
  mul_nonneg (div_pos (L.p_pos j) (L.w_pos j)).le (psi_nonneg _)

theorem f_nonneg (y : ℝ) : 0 ≤ L.f y := tsum_nonneg fun j => L.bump_nonneg j y

theorem continuous_bump (j : ℕ) : Continuous (L.bump j) := by
  unfold bump; exact continuous_const.mul (continuous_psi.comp (by fun_prop))

theorem continuous_bump' (j : ℕ) : Continuous (L.bump' j) := by
  unfold bump'; exact continuous_const.mul (continuous_psi'.comp (by fun_prop))

theorem hasDerivAt_bump (j : ℕ) (y : ℝ) : HasDerivAt (L.bump j) (L.bump' j y) y := by
  have h1 : HasDerivAt (fun y => (y - L.x j) / L.w j) (1 / L.w j) y :=
    ((hasDerivAt_id y).sub_const _).div_const _
  have := L.w_pos j
  refine (((hasDerivAt_psi _).comp y h1).const_mul (L.p j / L.w j)).congr_deriv ?_
  rw [bump']; field_simp

theorem eventually_lt (y : ℝ) : ∃ n : ℕ, ∀ᶠ z : ℝ in 𝓝 y, z < n :=
  let ⟨n, hn⟩ := exists_nat_gt y
  ⟨n, Iio_mem_nhds hn⟩

theorem hasDerivAt_f (y : ℝ) : HasDerivAt L.f (L.f' y) y := by
  obtain ⟨n, hn⟩ := eventually_lt y
  rw [L.f'_sum hn.self_of_nhds]
  exact (HasDerivAt.fun_sum fun j _ => L.hasDerivAt_bump j y).congr_of_eventuallyEq
    (hn.mono fun z hz => L.f_sum hz)

theorem continuous_f : Continuous L.f :=
  continuous_iff_continuousAt.mpr fun y => (L.hasDerivAt_f y).continuousAt

theorem continuous_f' : Continuous L.f' := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨n, hn⟩ := eventually_lt y
  exact ((continuous_finsetSum _ fun j _ => L.continuous_bump' j).continuousAt).congr
    (hn.mono fun z hz => (L.f'_sum hz).symm)

/-- A countable sum of nonnegative functions with summable integrals. -/
theorem _root_.OracleCount.RegularSecond.integrable_tsum_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} (h0 : ∀ j x, 0 ≤ u j x) (hi : ∀ j, Integrable (u j) μ)
    (hs : Summable fun j => ∫ x, u j x ∂μ) (hm : AEStronglyMeasurable (fun x => ∑' j, u j x) μ) :
    Integrable (fun x => ∑' j, u j x) μ := by
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => tsum_nonneg fun j => h0 j x)]
  have h1 (x : α) : ENNReal.ofReal (∑' j, u j x) ≤ ∑' j, ENNReal.ofReal (u j x) := by
    by_cases h : Summable fun j => u j x
    · rw [ENNReal.ofReal_tsum_of_nonneg (fun j => h0 j x) h]
    · rw [tsum_eq_zero_of_not_summable h]; simp
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_tsum fun j => (hi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  have h2 (j : ℕ) : ∫⁻ x, ENNReal.ofReal (u j x) ∂μ = ENNReal.ofReal (∫ x, u j x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (h0 j))).symm
  simp only [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (h0 j)) hs]
  exact ENNReal.ofReal_lt_top

theorem integral_rescale (g : ℝ → ℝ) (x0 : ℝ) {w : ℝ} (hw : 0 < w) :
    ∫ y, g ((y - x0) / w) = w * ∫ t, g t := by
  rw [integral_sub_right_eq_self (fun y => g (y / w)) x0, Measure.integral_comp_div, abs_of_pos hw,
    smul_eq_mul]

theorem integrable_rescale {g : ℝ → ℝ} (hg : Integrable g) (x0 : ℝ) {w : ℝ} (hw : 0 < w) :
    Integrable fun y => g ((y - x0) / w) :=
  (hg.comp_div hw.ne').comp_sub_right x0

theorem integrable_bump (j : ℕ) : Integrable (L.bump j) :=
  (integrable_rescale integrable_psi _ (L.w_pos j)).const_mul _

theorem integral_bump (j : ℕ) : ∫ y, L.bump j y = L.p j := by
  have := L.w_pos j
  simp only [bump]
  rw [integral_const_mul, integral_rescale _ _ (L.w_pos j), integral_psi]
  field_simp

theorem integrable_f : Integrable L.f :=
  integrable_tsum_nonneg L.bump_nonneg L.integrable_bump
    (by simpa only [L.integral_bump] using L.mass.summable) L.continuous_f.aestronglyMeasurable

theorem integral_f : ∫ y, L.f y = 1 := by
  have h := hasSum_integral_of_summable_integral_norm L.integrable_bump (by
    simpa only [Real.norm_of_nonneg (L.bump_nonneg _ _), L.integral_bump] using L.mass.summable)
  simp only [L.integral_bump] at h
  exact h.unique L.mass

theorem p_div_le (j : ℕ) : L.p j / L.w j ≤ 1 := by
  have := L.w_pos j
  rw [div_le_one this]
  nlinarith [L.p_le j, L.w_le j]

theorem p_div_sq_le (j : ℕ) : L.p j / L.w j ^ 2 ≤ 1 := by
  rw [div_le_one (pow_pos (L.w_pos j) 2)]; exact L.p_le j

theorem f_le (y : ℝ) : L.f y ≤ 2 := by
  by_cases h : L.f y = 0
  · rw [h]; norm_num
  · obtain ⟨j, hj⟩ := L.supp y h
    rw [L.f_eq hj, bump]
    nlinarith [L.p_div_le j, psi_le ((y - L.x j) / L.w j), psi_nonneg ((y - L.x j) / L.w j),
      div_pos (L.p_pos j) (L.w_pos j)]

theorem f_zero {y : ℝ} (hy : y ≤ 0) : L.f y = 0 := by
  by_contra h
  obtain ⟨j, hj⟩ := L.supp y h
  linarith [hj.1, L.two_le_x j]

theorem memLp_f : MemLp L.f 2 volume := by
  rw [memLp_two_iff_integrable_sq L.continuous_f.aestronglyMeasurable]
  refine (L.integrable_f.const_mul 2).mono' (L.continuous_f.pow 2).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [L.f_le y, L.f_nonneg y]

theorem f'_sq (y : ℝ) : L.f' y ^ 2 = ∑' j, L.bump' j y ^ 2 := by
  by_cases h : ∃ j, y ∈ L.S j
  · obtain ⟨j, hj⟩ := h
    rw [L.f'_eq hj, tsum_eq_single j fun i hi => by rw [L.bump'_zero (L.not_mem hi.symm hj)]; ring]
  · push Not at h
    simp [f', fun j => L.bump'_zero (h j)]

theorem memLp_f' : MemLp L.f' 2 volume := by
  rw [memLp_two_iff_integrable_sq L.continuous_f'.aestronglyMeasurable]
  simp only [L.f'_sq]
  have h1 (j : ℕ) : (fun y => L.bump' j y ^ 2) = fun y =>
      (L.p j / L.w j ^ 2) ^ 2 * (fun t => psi' t ^ 2) ((y - L.x j) / L.w j) := by
    ext y; simp only [bump']; ring
  refine integrable_tsum_nonneg (fun j y => sq_nonneg _) (fun j => ?_) ?_ ?_
  · rw [h1]
    exact (integrable_rescale integrable_psi'_sq _ (L.w_pos j)).const_mul _
  · refine (L.slope.mul_right (∫ t, psi' t ^ 2)).congr fun j => ?_
    have := L.w_pos j
    rw [h1, integral_const_mul, integral_rescale (fun t => psi' t ^ 2) _ this]
    field_simp
  · simp only [← L.f'_sq]
    exact (L.continuous_f'.pow 2).aestronglyMeasurable

theorem density : Density L.f L.f' where
  nonneg := L.f_nonneg
  integrable := L.integrable_f
  mass := L.integral_f
  sq := L.memLp_f
  slope := L.memLp_f'
  ftc _ _ := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => L.hasDerivAt_f z)
    (L.continuous_f'.intervalIntegrable _ _)).symm

end Layout
end OracleCount.RegularSecond
