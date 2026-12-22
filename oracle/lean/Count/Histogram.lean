module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Realized linear-density histogram losses

The density and CDF are used on [0,1]. Their polynomial extensions simplify
the algebra. A bin carries an arbitrary mass, so the identities apply pathwise
even when its endpoints depend on the sample. At a split, the left mass must
exclude any observation at the new knot.
-/

@[expose] public section
namespace OracleCount
noncomputable section

def density (x : ℝ) : ℝ := 1 / 2 + x

def cdf (x : ℝ) : ℝ := (x + x ^ 2) / 2

def binLoss (l r p : ℝ) : ℝ :=
  ∫ x in l..r, (density x - p / (r - l)) ^ 2

theorem integral_density (l r : ℝ) : (∫ x in l..r, density x) = cdf r - cdf l := by
  simp only [density, cdf, add_comm (1 / 2 : ℝ)]
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x), integral_id]
  ring

theorem density_mass : (∫ x in (0 : ℝ)..1, density x) = 1 := by
  rw [integral_density]
  norm_num [cdf]

theorem density_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ density x ∧ density x ≤ 3 / 2 := by
  unfold density
  constructor <;> linarith [hx.1, hx.2]

private theorem integrated_square (l r h : ℝ) :
    (∫ x in l..r, (density x - h) ^ 2) =
      (r - l) ^ 3 / 12 + (r - l) * (h - (1 + l + r) / 2) ^ 2 := by
  simp_rw [show ∀ x, density x - h = x + (1 / 2 - h) by intro x; unfold density; ring]
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ 2), integral_pow]
  norm_num
  ring

/-- Squared error on a bin equals the linear approximation error plus the
charge for discrepancy between its empirical and population masses. -/
theorem binLoss_eq {l r : ℝ} (hlr : l < r) (p : ℝ) :
    binLoss l r p =
      (r - l) ^ 3 / 12 + (p - (cdf r - cdf l)) ^ 2 / (r - l) := by
  rw [binLoss, integrated_square]
  have hw := sub_pos.mpr hlr
  unfold cdf
  field_simp
  ring

theorem binLoss_eq_integral {l r : ℝ} (hlr : l < r) (p : ℝ) :
    binLoss l r p =
      (r - l) ^ 3 / 12 + (p - ∫ x in l..r, density x) ^ 2 / (r - l) := by
  rw [integral_density, binLoss_eq hlr]

/-- In the scaled empirical process, ΔZ is the increment across a bin. -/
theorem scaled_binLoss {l r p T n ΔZ : ℝ} (hlr : l < r) (hT : 0 < T)
    (hn : n = T ^ 3) (hZ : ΔZ = T ^ 2 * (p - (cdf r - cdf l))) :
    n * binLoss l r p = n * (r - l) ^ 3 / 12 + ΔZ ^ 2 / (T * (r - l)) := by
  rw [binLoss_eq hlr, hn, hZ]
  have hw := sub_pos.mpr hlr
  field_simp

/-- The edge cost used for grid optimization, with its additive offset. -/
theorem binLoss_expand {l r : ℝ} (hlr : l < r) (p : ℝ) :
    binLoss l r p =
      (∫ x in l..r, density x ^ 2) + p ^ 2 / (r - l) - p * (1 + l + r) := by
  have h0 := integrated_square l r 0
  simp only [sub_zero] at h0
  rw [binLoss, integrated_square, h0]
  have hw := sub_pos.mpr hlr
  field_simp
  ring

/-- At a split, a and b are the two lengths, p the original mass and q
the mass to the left. This is fitted minus empirical cumulative mass. -/
def splitGap (a b p q : ℝ) : ℝ := a * p / (a + b) - q

def gain (a b z : ℝ) : ℝ := (a + b) * z * (a * b - z) / (a * b)

theorem split_gain {l x r : ℝ} (hlx : l < x) (hxr : x < r) (p q : ℝ) :
    binLoss l r p - (binLoss l x q + binLoss x r (p - q)) =
      gain (x - l) (r - x) (splitGap (x - l) (r - x) p q) := by
  rw [binLoss_expand (hlx.trans hxr), binLoss_expand hlx, binLoss_expand hxr]
  have hc : Continuous (fun t => density t ^ 2) := by unfold density; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l x) (hc.intervalIntegrable x r)]
  have ha := sub_pos.mpr hlx
  have hb := sub_pos.mpr hxr
  have hw := sub_pos.mpr (hlx.trans hxr)
  unfold gain splitGap
  rw [show x - l + (r - x) = r - l by ring]
  field_simp
  ring

theorem gain_pos_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    0 < gain a b z ↔ 0 < z ∧ z < a * b := by
  have hw := add_pos ha hb
  have hp := mul_pos ha hb
  rw [gain, div_pos_iff_of_pos_right hp, mul_assoc,
    mul_pos_iff_of_pos_left hw, mul_pos_iff]
  constructor
  · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
    · exact ⟨hz, sub_pos.mp h⟩
    · linarith
  · exact fun h => Or.inl ⟨h.1, sub_pos.mpr h.2⟩

/-- The central half of the profitable band gives a uniform cubic gain. -/
theorem gain_central {a b z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : |z - a * b / 2| ≤ a * b / 4) :
    (a + b) * a * b / 8 ≤ gain a b z := by
  have hp := mul_pos ha hb
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  have hx : (a * b) ^ 2 / 8 ≤ z * (a * b - z) := by
    nlinarith [mul_nonneg (show 0 ≤ z - a * b / 4 by linarith)
      (show 0 ≤ 3 * (a * b) / 4 - z by linarith), sq_nonneg (a * b)]
  rw [gain, le_div_iff₀ hp]
  convert mul_le_mul_of_nonneg_left hx (add_pos ha hb).le using 1 <;> ring

/-- Discrepancy from the chord, interpolating in physical coordinates.
Here Fₙ is the left-limit empirical CDF. -/
def chordError (Fₙ : ℝ → ℝ) (T l x r : ℝ) : ℝ :=
  let Z := fun y => T ^ 2 * (Fₙ y - cdf y)
  Z x - ((r - x) * Z l + (x - l) * Z r) / (r - l)

theorem chordError_eq (Fₙ : ℝ → ℝ) (T x : ℝ) {l r : ℝ} (hlr : l < r) :
    chordError Fₙ T l x r =
      T ^ 2 * ((x - l) * (r - x) / 2 -
        splitGap (x - l) (r - x) (Fₙ r - Fₙ l) (Fₙ x - Fₙ l)) := by
  unfold chordError splitGap cdf
  rw [show x - l + (r - x) = r - l by ring]
  have hw := sub_pos.mpr hlr
  field_simp
  ring

theorem split_gain_chord {Fₙ : ℝ → ℝ} {T l x r : ℝ} (hT : 0 < T)
    (hlx : l < x) (hxr : x < r)
    (h : |chordError Fₙ T l x r| ≤ T ^ 2 * (x - l) * (r - x) / 4) :
    (r - l) * (x - l) * (r - x) / 8 ≤
      binLoss l r (Fₙ r - Fₙ l) -
        (binLoss l x (Fₙ x - Fₙ l) + binLoss x r (Fₙ r - Fₙ x)) := by
  rw [show Fₙ r - Fₙ x = Fₙ r - Fₙ l - (Fₙ x - Fₙ l) by ring,
    split_gain hlx hxr, show r - l = x - l + (r - x) by ring]
  apply gain_central (sub_pos.mpr hlx) (sub_pos.mpr hxr)
  rw [chordError_eq Fₙ T x (hlx.trans hxr), abs_mul, abs_of_nonneg (sq_nonneg T),
    abs_sub_comm] at h
  apply le_of_mul_le_mul_left _ (pow_pos hT 2)
  convert h using 1
  ring

theorem gain_of_le_half {a b z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : 0 ≤ z) (hsmall : 2 * z ≤ a * b) :
    (a + b) * z / 2 ≤ gain a b z := by
  rw [gain, le_div_iff₀ (mul_pos ha hb)]
  have h : a * b / 2 ≤ a * b - z := by linarith
  convert mul_le_mul_of_nonneg_left h (mul_nonneg (add_pos ha hb).le hz) using 1
  ring

/-- Quantitative gap used to separate robust crossings in near-minimizers. -/
theorem gain_robust {a b z β κ n : ℝ} (hn : 0 < n) (hβ : 0 < β) (hκ : 0 < κ)
    (hsize : 2 * κ ≤ β ^ 2 / 72)
    (ha : β / (6 * n) ≤ a) (hb : β / (6 * n) ≤ b)
    (hz : κ / n ^ 2 ≤ z) (hu : z ≤ 2 * κ / n ^ 2) :
    β * κ / (6 * n ^ 3) ≤ gain a b z := by
  have hbase : 0 < β / (6 * n) := by positivity
  have hlo : 0 < κ / n ^ 2 := by positivity
  have hsmall : 2 * z ≤ a * b := calc
    _ ≤ 2 * (2 * κ / n ^ 2) := by linarith
    _ ≤ 2 * (β ^ 2 / 72 / n ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsize (sq_nonneg n)) (by norm_num)
    _ = β / (6 * n) * (β / (6 * n)) := by field_simp; ring
    _ ≤ a * b := mul_le_mul ha hb hbase.le (hbase.le.trans ha)
  refine le_trans ?_ (gain_of_le_half (hbase.trans_le ha) (hbase.trans_le hb)
    (hlo.le.trans hz) hsmall)
  have h0 := mul_le_mul (add_le_add ha hb) hz hlo.le
    (add_nonneg (hbase.le.trans ha) (hbase.le.trans hb))
  calc
    _ = (β / (6 * n) + β / (6 * n)) * (κ / n ^ 2) / 2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right h0 (by norm_num)

end
end OracleCount
