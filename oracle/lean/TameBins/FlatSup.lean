module

public import Count.FixedSample
public import H1Counts.Charge
public import H1Counts.Local
public import H1Counts.Public
public import TameBins.FlatTube
public import Greedy.Window32
import Mathlib.Tactic

/-!
# High moments of the largest count error of a uniform sample

`sup_moment`: the largest error of the counts of all intervals, divided by √n, has bounded 32nd
moments. This follows from the bound for one window in `Greedy.Window32`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open Filter
open OracleCount (iidLaw uniformLaw massErr sampleMass prim)
open OracleCount.GreedyWindow (window_pairs32)
open FreeCuts (below)

theorem prim_one' (x : ℝ) : prim (fun _ => 1) x = x := by simp [prim]

theorem mass_below {n : ℕ} (hn : 0 < n) (U : Fin n → ℝ) {l r : ℝ} (h : l ≤ r) :
    n * massErr (fun _ => 1) U l r = (below U r : ℝ) - below U l - n * (r - l) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [massErr, prim_one', prim_one', sampleMass_below U h]
  field_simp

/-- **The largest count error of a uniform sample has high moments.** -/
theorem sup_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ q : (Fin n → ℝ) → ℝ, Measurable q ∧
    (∀ U, 0 ≤ q U) ∧ Integrable (fun U => q U ^ 32) (iidLaw uniformLaw n) ∧
    ∫ U, q U ^ 32 ∂iidLaw uniformLaw n ≤ C ∧ ∀ᵐ U ∂iidLaw uniformLaw n, ∀ l r, 0 ≤ l → l ≤ r →
      r ≤ 1 → |(below U r : ℝ) - below U l - n * (r - l)| ≤ √n * q U := by
  obtain ⟨M, hM, H⟩ := window_pairs32
  refine ⟨2^33 * M, by positivity, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := sqrt_pos.2 (by linarith)
  have hs2 : √(n:ℝ)^32 = (n:ℝ)^16 := by
    rw [show 32 = 2*16 by decide, pow_mul, sq_sqrt (by linarith)]
  obtain ⟨K₁, m1, p1, i1, e1, h1⟩ := H _ _ dens_one' n hn 0 (1/2) le_rfl (by norm_num) (by norm_num)
    (by rw [prim_one', prim_one']; norm_num)
  obtain ⟨K₂, m2, p2, i2, e2, h2⟩ := H _ _ dens_one' n hn (1/2) 1 (by norm_num) (by norm_num) le_rfl
    (by rw [prim_one', prim_one']; norm_num)
  rw [dens_one] at i1 e1 h1 i2 e2 h2
  simp only [prim_one'] at e1 e2
  have hb : (n * ((1:ℝ)/2 - 0) + 1)^16 ≤ (n:ℝ)^16 := pow_le_pow_left₀ (by positivity) (by linarith) 16
  have hb' : (n * ((1:ℝ) - 1/2) + 1)^16 ≤ (n:ℝ)^16 := pow_le_pow_left₀
    (by have : (0:ℝ) ≤ 1 - 1/2 := by norm_num
        positivity) (by linarith) 16
  let W (U : Fin n → ℝ) : ℝ := 2^32 * (K₁ U + K₂ U) / n^16
  have hW (U) : 0 ≤ W U := div_nonneg (mul_nonneg (by positivity) (add_nonneg (p1 U) (p2 U)))
    (by positivity)
  have hq (U) : (W U ^ ((32:ℕ):ℝ)⁻¹)^32 = W U := Real.rpow_inv_natCast_pow (hW U) (by decide)
  have hWi : Integrable W (iidLaw uniformLaw n) := ((i1.add i2).const_mul _).div_const _
  refine ⟨fun U => W U ^ ((32:ℕ):ℝ)⁻¹, (((m1.add m2).const_mul _).div_const _).pow_const _,
    fun U => Real.rpow_nonneg (hW U) _, by simpa only [hq] using hWi, ?_, ?_⟩
  · simp only [hq]
    simp only [W]
    rw [integral_div, integral_const_mul, integral_add i1 i2, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ M)
    have := mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ M)
    linarith
  filter_upwards [h1, h2] with U h1 h2 l r hl hlr hr
  have root {x : ℝ} {K : ℝ} (h : x^32 ≤ K) (hK : K ≤ K₁ U + K₂ U) :
      |x| ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ / 2 := by
    rw [le_div_iff₀ two_pos]
    refine le_of_pow_le_pow_left₀ (n := 32) (by decide)
      (mul_nonneg hs.le (Real.rpow_nonneg (hW U) _)) ?_
    rw [mul_pow, mul_pow, hq, hs2, show |x|^32 = x^32 by
      rw [show 32 = 2*16 by decide, pow_mul, pow_mul, sq_abs]]
    simp only [W]
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  have a1 {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1/2) :
      |(below U r : ℝ) - below U l - n * (r - l)| ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ / 2 := by
    rw [← mass_below hn0 U hlr]
    exact root (h1 l r hl hlr hr) (by linarith [p2 U])
  have a2 {l r : ℝ} (hl : 1/2 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      |(below U r : ℝ) - below U l - n * (r - l)| ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ / 2 := by
    rw [← mass_below hn0 U hlr]
    exact root (h2 l r hl hlr hr) (by linarith [p1 U])
  have h0 : 0 ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ := mul_nonneg hs.le (Real.rpow_nonneg (hW U) _)
  rcases le_total r (1/2) with h3 | h3
  · linarith [a1 hl hlr h3]
  rcases le_total (1/2) l with h4 | h4
  · linarith [a2 h4 hlr hr]
  have b1 := abs_le.1 (a1 hl h4 le_rfl)
  have b2 := abs_le.1 (a2 le_rfl h3 hr)
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end TameBins.FlatPiece
