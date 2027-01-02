module

public import RegularSecond.LineSpline.Convert

/-! # The kernel of the projection onto the splines

Everything follows from the reproducing property and the inverse inequalities: symmetry,
$\int k(x,y)^2dx=k(y,y)\le4/\delta$, and $\int(k(z,x)-k(z,y))^2dz\le12|x-y|^2/\delta^3$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {s : ℝ → ℝ} {k k₀ : ℝ → ℝ → ℝ} {δ x y : ℝ} {j : ℤ}

/-- The reproducing kernel, zero off U×U. -/
structure Ker (U : Set ℝ) (δ : ℝ) (k : ℝ → ℝ → ℝ) : Prop where
  off : ∀ x y, y ∉ U → k x y = 0
  spl : ∀ y, Spl U δ fun x => k x y
  repr : ∀ s, Spl U δ s → ∀ y ∈ U, ∫ x, k x y * s x = s y

open Classical in
/-- The kernel set to zero off U×U. -/
def cut (U : Set ℝ) (k : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := if x ∈ U ∧ y ∈ U then k x y else 0

theorem cut_in (hx : x ∈ U) (hy : y ∈ U) : cut U k x y = k x y := by simp [cut, hx, hy]

theorem ker_cut (P : Pair Ω U) (hδ : 0 < δ) (H : SplineKernel Ω δ k) : Ker U δ (cut U k) where
  off x y hy := by simp [cut, hy]
  spl y := by
    by_cases hy : y ∈ U
    · have e : (fun x => cut U k x y) = U.indicator fun x => k x y := by
        ext x; by_cases hx : x ∈ U <;> simp [cut, hx, hy]
      rw [e]; exact to_spl P hδ (H.spline y (P.sub hy))
    · have e : (fun x => cut U k x y) = fun _ => 0 := by ext x; simp [cut, hy]
      rw [e]; exact .zero
  repr s hs y hy := by
    obtain ⟨s₀, h1, h2⟩ := of_spl P hδ hs
    rw [← h2 y hy, ← H.reproduces s₀ h1 y (P.sub hy)]
    refine integral_congr_ae ?_
    filter_upwards [P.ae] with x hx
    by_cases h : x ∈ U
    · rw [cut_in h hy, h2 x h]
    · rw [H1.off hs x h, h1.outside x fun h' => h (hx h'), mul_zero, mul_zero]

namespace Ker
variable (K : Ker U δ k)
include K

theorem offl (hx : x ∉ U) (y : ℝ) : k x y = 0 := H1.off (K.spl y) x hx

theorem symm (x y : ℝ) : k x y = k y x := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · rw [← K.repr _ (K.spl y) x hx, ← K.repr _ (K.spl x) y hy]
      congr 1; ext z; ring
    · rw [K.off x y hy, K.offl hy]
  · rw [K.off y x hx, K.offl hx]

theorem diag (y : ℝ) : ∫ x, k x y ^ 2 = k y y := by
  by_cases hy : y ∈ U
  · rw [← K.repr _ (K.spl y) y hy]; congr 1; ext z; ring
  · simp [K.off _ y hy]

variable (hU : IsDom U) (hδ : 0 < δ)
include hU hδ

theorem diag_le (y : ℝ) : ∫ x, k x y ^ 2 ≤ 4 / δ := by
  have h1 := (K.spl y).sup hU hδ y
  have h0 : 0 ≤ ∫ x, k x y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [← K.diag] at h1
  rcases h0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right (by rwa [pow_two] at h1) h

theorem sup (x y : ℝ) : |k x y| ≤ 4 / δ := by
  refine abs_le_of_sq_le_sq (((K.spl y).sup hU hδ x).trans ?_) (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (K.diag_le hU hδ y) (by positivity)

theorem slo_sup (y : ℝ) (j : ℤ) : |slo δ (fun x => k x y) j| ≤ 7 / δ ^ 2 := by
  have h1 := (K.spl y).sl_sup hU hδ ((j + 1) * δ)
  rw [sl, (bin_eq_iff hδ).mpr (node_mem hδ j).1] at h1
  refine abs_le_of_sq_le_sq (h1.trans ?_) (by positivity)
  calc _ ≤ 12 / δ ^ 3 * (4 / δ) := mul_le_mul_of_nonneg_left (K.diag_le hU hδ y) (by positivity)
    _ = 48 / δ ^ 4 := by field_simp; norm_num
    _ ≤ 49 / δ ^ 4 := by gcongr; norm_num
    _ = _ := by field_simp; norm_num

theorem lip (hx : x ∈ U) (hy : y ∈ U) (z : ℝ) : |k x z - k y z| ≤ 7 / δ ^ 2 * |x - y| := by
  rw [H1.ftc (K.spl z) y hy x hx, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => K.slo_sup hU hδ z _

/-- **Squared distance of two sections.** -/
theorem dist (hx : x ∈ U) (hy : y ∈ U) :
    ∫ z, (k z x - k z y) ^ 2 = k x x - k x y - (k y x - k y y) ∧
    ∫ z, (k z x - k z y) ^ 2 ≤ 12 / δ ^ 3 * |x - y| ^ 2 := by
  have hs := (K.spl x).sub (K.spl y)
  have e : ∫ z, (k z x - k z y) ^ 2 = k x x - k x y - (k y x - k y y) := by
    have h1 := K.repr _ hs x hx
    have h2 := K.repr _ hs y hy
    have i1 : Integrable fun z => k z x * (k z x - k z y) := (H1.sq (K.spl x)).integrable_mul (H1.sq hs)
    have i2 : Integrable fun z => k z y * (k z x - k z y) := (H1.sq (K.spl y)).integrable_mul (H1.sq hs)
    rw [← h1, ← h2, ← integral_sub i1 i2]
    congr 1; ext z; ring
  refine ⟨e, ?_⟩
  have h3 := hs.lip hU hδ hy hx
  rw [← e, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h3
  set N := ∫ z, (k z x - k z y) ^ 2
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  rcases hN.eq_or_lt with h | h
  · rw [← h]; positivity
  · have h4 := pow_le_pow_left₀ hN h3 2
    rw [mul_pow, sq_sqrt (by positivity)] at h4
    exact le_of_mul_le_mul_right (by nlinarith) h

omit hδ in
theorem meas_right (x : ℝ) : Measurable fun y => k x y := by
  have : (fun y => k x y) = fun y => k y x := funext fun y => K.symm x y
  rw [this]; exact H1.meas (K.spl x) hU

omit hδ in
theorem slo_meas (j : ℤ) : Measurable fun y => slo δ (fun x => k x y) j :=
  ((K.meas_right hU _).sub (K.meas_right hU _)).div_const _

theorem meas : Measurable (Function.uncurry k) := by
  have h1 (F : ℤ → ℝ → ℝ) (hF : ∀ j, Measurable (F j)) :
      Measurable fun p : ℝ × ℝ => F (bin δ 0 p.1) p.2 := by
    have : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
    exact this.comp (((measurable_bin δ 0).comp measurable_fst).prodMk measurable_snd)
  have e : Function.uncurry k = fun p => k (((bin δ 0 p.1 : ℤ) + 1) * δ) p.2 -
      (((bin δ 0 p.1 : ℤ) + 1) * δ - p.1) * slo δ (fun x => k x p.2) (bin δ 0 p.1) := by
    ext ⟨x, y⟩
    have := (K.spl y).lin hU hδ (mem_bin hδ x) (node_mem hδ (bin δ 0 x)).1
    dsimp only [Function.uncurry]
    linarith
  rw [e]
  refine (h1 (fun j y => k (((j:ℤ) + 1) * δ) y) fun j => K.meas_right hU _).sub (.mul ?_
    (h1 (fun j y => slo δ (fun x => k x y) j) fun j => K.slo_meas hU j))
  exact ((measurable_step δ 0 fun j => ((j:ℝ) + 1) * δ).comp measurable_fst).sub measurable_fst

end Ker

end OracleCount.RegularSecond.LineSpline
