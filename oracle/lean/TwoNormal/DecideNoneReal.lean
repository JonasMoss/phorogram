module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The error in the case without a knot in the zone

`phiN` is the error of `none_one`. `none_real` is the last step of its proof, on real numbers only.
-/

noncomputable section
@[expose] public section
namespace TwoNormal.Decide

/-- The error of `none_one`, for an interval of length `ℓ` and mass `p`. -/
def phiN (R ε₁ g ε₀ _δ ℓ p : ℝ) : ℝ :=
  2 * (8 * (ε₁ + 8 * ε₀ + R * g / ℓ) * (4 * R + (ε₁ + 8 * ε₀ + R * g / ℓ)) / ℓ +
    (32 * ε₀ / ℓ + 3 * ε₀ * ℓ / p + 192 * R ^ 2 * g / (ℓ * p)) +
    ε₀ + 24 * R * ε₀ / ℓ + 98 * R * ε₀ / g)

theorem phiN_nonneg {R ε₁ g ε₀ δ ℓ p : ℝ} (hR : 0 ≤ R) (h1 : 0 ≤ ε₁) (hg : 0 ≤ g) (h0 : 0 ≤ ε₀)
    (hℓ : 0 ≤ ℓ) (hp : 0 ≤ p) : 0 ≤ phiN R ε₁ g ε₀ δ ℓ p := by
  unfold phiN; positivity

/-- The main term against the tilt, in units of `√n`. -/
theorem none_tilt {R d M c ℓ L h g ε p ρ : ℝ} (hR : 0 ≤ R) (hd : |d| ≤ 2 * R) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hc' : c ≤ 3 / 2) (hp : p = c * ℓ) (hL : L = ℓ / 2 - h - g) (hL' : ℓ / 4 ≤ L)
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hρ : 0 ≤ ρ) (hM : M ≤ p + ρ) (hM' : p / 2 ≤ M)
    (h1 : 2 * R ^ 2 * ρ ≤ ε * p) (h2 : 72 * R ^ 2 * h ≤ ε * ℓ ^ 2) :
    2 * d ^ 2 / L ≤ 4 * c * (d ^ 2 / M) +
      (32 * ε / ℓ + 3 * ε * ℓ / p + 192 * R ^ 2 * g / (ℓ * p)) := by
  have p0 : 0 < p := hp ▸ mul_pos hc hℓ
  have L0 : 0 < L := by linarith
  have M0 : 0 < M := by linarith
  have hd2 : d ^ 2 ≤ 4 * R ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg d]
  set Y := 2 * ρ + 6 * h + 6 * g with hYd
  have Y0 : 0 ≤ Y := by positivity
  have hY : 2 * M - 4 * c * L ≤ Y := by
    have : c * (h + g) ≤ 3 / 2 * (h + g) := by gcongr
    have : 4 * c * L = 2 * p - 4 * (c * (h + g)) := by rw [hL, hp]; ring
    linarith
  have e1 : 2 * d ^ 2 / L - 4 * c * (d ^ 2 / M) = d ^ 2 * (2 * M - 4 * c * L) / (L * M) := by
    field_simp
  have e2 : d ^ 2 * (2 * M - 4 * c * L) / (L * M) ≤ 4 * R ^ 2 * Y / (ℓ / 4 * (p / 2)) := by
    have : d ^ 2 * (2 * M - 4 * c * L) ≤ 4 * R ^ 2 * Y :=
      (mul_le_mul_of_nonneg_left hY (sq_nonneg d)).trans (mul_le_mul_of_nonneg_right hd2 Y0)
    refine (div_le_div_of_nonneg_right this (by positivity)).trans ?_
    gcongr
  have e3 : 4 * R ^ 2 * Y / (ℓ / 4 * (p / 2)) = 32 * R ^ 2 * Y / (ℓ * p) := by
    field_simp; ring
  have e4 : 32 * ε / ℓ + 3 * ε * ℓ / p + 192 * R ^ 2 * g / (ℓ * p) =
      (32 * (ε * p) + 3 * (ε * ℓ ^ 2) + 192 * R ^ 2 * g) / (ℓ * p) := by
    field_simp
  have e5 : 32 * R ^ 2 * Y / (ℓ * p) ≤
      (32 * (ε * p) + 3 * (ε * ℓ ^ 2) + 192 * R ^ 2 * g) / (ℓ * p) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ R ^ 2 * h := by positivity
    have : 32 * R ^ 2 * Y = 32 * (2 * R ^ 2 * ρ) + 192 * (R ^ 2 * h) + 192 * R ^ 2 * g := by
      rw [hYd]; ring
    linarith
  rw [e4]; linarith

/-- The end of the proof, in units of `√n`: the bound of `none_alg` gives the error `phiN`. -/
theorem none_real {R d M c ℓ L h g ε₁ ε₀ δ p ρ q r T : ℝ} (hR : 0 ≤ R) (hd : |d| ≤ 2 * R)
    (hℓ : 0 < ℓ) (hc : 1 / 2 ≤ c) (hc' : c ≤ 3 / 2) (hp : p = c * ℓ) (hL : L = ℓ / 2 - h - g)
    (hL' : ℓ / 4 ≤ L) (hh : 0 ≤ h) (hg : 0 < g) (hρ : 0 ≤ ρ) (hM : M ≤ p + ρ) (hM' : p / 2 ≤ M)
    (h1 : 2 * R ^ 2 * ρ ≤ ε₀ * p) (h2 : 72 * R ^ 2 * h ≤ ε₀ * ℓ ^ 2) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hq : q = ε₁ + 8 * ε₀ + R * g / ℓ) (hT : T ≤ 98 * R * ε₀ / g)
    (H : c * r ≤ 2 * (|d| + q) ^ 2 / L + (3 * R) ^ 2 * (2 * h) / (ℓ / 2) ^ 2 +
      2 * (3 * R) * (2 * ε₀) / (ℓ / 2) + T) :
    r ≤ 4 * (d ^ 2 / M) + phiN R ε₁ g ε₀ δ ℓ p := by
  have c0 : 0 < c := by linarith
  have p0 : 0 < p := hp ▸ mul_pos c0 hℓ
  have L0 : 0 < L := by linarith
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have t1 := none_tilt hR hd hℓ c0 hc' hp hL hL' hh hg.le hρ hM hM' h1 h2
  have t2 : 2 * (|d| + q) ^ 2 / L ≤ 2 * d ^ 2 / L + 8 * q * (4 * R + q) / ℓ := by
    have e : 2 * (|d| + q) ^ 2 / L = 2 * d ^ 2 / L + 2 * q * (2 * |d| + q) / L := by
      rw [← sq_abs d]; ring
    have : 2 * q * (2 * |d| + q) / L ≤ 2 * q * (4 * R + q) / (ℓ / 4) := by
      have : 2 * |d| + q ≤ 4 * R + q := by linarith
      gcongr
    have e' : 2 * q * (4 * R + q) / (ℓ / 4) = 8 * q * (4 * R + q) / ℓ := by
      field_simp; ring
    linarith
  have t3 : (3 * R) ^ 2 * (2 * h) / (ℓ / 2) ^ 2 ≤ ε₀ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have t4 : 2 * (3 * R) * (2 * ε₀) / (ℓ / 2) = 24 * R * ε₀ / ℓ := by
    field_simp; ring
  set Φ := 8 * q * (4 * R + q) / ℓ +
    (32 * ε₀ / ℓ + 3 * ε₀ * ℓ / p + 192 * R ^ 2 * g / (ℓ * p)) +
    ε₀ + 24 * R * ε₀ / ℓ + 98 * R * ε₀ / g with hΦ
  have Φ0 : 0 ≤ Φ := by positivity
  have e : phiN R ε₁ g ε₀ δ ℓ p = 2 * Φ := by rw [phiN, hΦ, hq]
  rw [e]
  have k : c * r ≤ c * (4 * (d ^ 2 / M)) + Φ := by
    have : c * (4 * (d ^ 2 / M)) = 4 * c * (d ^ 2 / M) := by ring
    linarith
  have k' : Φ ≤ c * (2 * Φ) := by nlinarith
  exact le_of_mul_le_mul_left (by linarith [mul_add c (4 * (d ^ 2 / M)) (2 * Φ)]) c0

end TwoNormal.Decide
