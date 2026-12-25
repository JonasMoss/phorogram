module

public import TameBins.SureEnv
public import TameBins.SureGlue
public import TameBins.ZoneComp
public import TameBins.ZoneCuts
public import TameBins.LongMain
import Mathlib.Tactic

/-!
# Many blocks

The blocks are disjoint zones with at least `n ^ ρ` units each. There is a number `c` such that, off an
event with probability at most `n ^ (-2)`, the sum of the weights over the bins is at most `c` for all
best histograms, and nearly `c` for one of them, up to `θ n ^ (2/3)` and the number of bins that meet
the complement of the blocks (`blocks`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot)
open OracleCount (Batch draw poissonSample)
open OracleCount.CLT (countField countField_mono)
open Zone (IsZone Setting units unit few logs Envelops units_eight)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {ρ φ s a b : ℝ} {g : ℕ → ℝ}

/-- A block: a zone with many units that has a small part of all bins. -/
structure Blk (f : ℝ → ℝ) (n : ℕ) (ρ φ s a b : ℝ) : Prop where
  zone : IsZone f φ s a b
  mass : (law f).real (Icc a b) ≤ 1 / 2
  many : (n : ℝ) ^ ρ ≤ units n φ s a b
  log : logs n φ s ≤ n
  part : esize n φ (8 * s) a b ≤ (n : ℝ) ^ (-ρ) * scal n

/-- The numbers of a block. `H` is `few`, `N` is the number of observations in one unit. -/
theorem Blk.ends (h : Blk f n ρ φ s a b) (hn : 0 < n) (hρ : 256 ≤ (n : ℝ) ^ ρ) :
    (0 < few n φ s a b * unit n φ s ∧ 6 * (few n φ s a b * unit n φ s) ≤ b - a) ∧
    (∀ α, 1 ≤ (1 + units n φ (8 * s) α (α + 3 * (few n φ s a b * unit n φ s))) *
      (n * φ * (α + 3 * (few n φ s a b * unit n φ s) - α)) ∧
      esize n φ (8 * s) α (α + 3 * (few n φ s a b * unit n φ s)) ≤
        4 * ((n : ℝ) ^ ρ) ^ (-(7 / 8) : ℝ) * esize n φ (8 * s) a b) ∧
    1 ≤ (1 + units n φ (8 * s) a b) * (n * φ * (b - a)) ∧
    (n : ℝ) ^ ρ ≤ esize n φ (8 * s) a b ∧
    ((n : ℝ) ^ ρ) ^ (1 / 8 : ℝ) ≤ few n φ s a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := h.zone.pos
  have hs := h.zone.slope_pos
  have hK := hρ.trans h.many
  have N := h.zone.numbers hn hK
  have hl := N.unit_pos
  have h2 := N.two
  set H := few n φ s a b with hH
  set K := units n φ s a b with hKd
  set ℓ := unit n φ s with hℓ
  set Q := (n : ℝ) ^ ρ with hQ
  have Q0 : 0 < Q := by linarith
  have H0 : 0 < H := by linarith
  have K0 : 0 < K := by linarith
  have hN : K ^ 2 ≤ n * φ * ℓ := N.obs
  set O := n * φ * ℓ with hO
  have K1 : 1 ≤ K := by linarith
  have O1 : 1 ≤ O := (one_le_pow₀ K1).trans hN
  have eK : units n φ (8 * s) a b = 4 * K := units_eight hn hφ hs a b
  have eν : n * φ * (b - a) = K * O := by rw [N.length, hO]; ring
  have eH (α : ℝ) : units n φ (8 * s) α (α + 3 * (H * ℓ)) = 12 * H := by
    rw [units_eight hn hφ hs, units, add_sub_cancel_left, ← hℓ]; field_simp; ring
  have eν' (α : ℝ) : n * φ * (α + 3 * (H * ℓ) - α) = 3 * H * O := by rw [hO]; ring
  have hroom : 6 * (H * ℓ) ≤ b - a := by rw [N.length]; nlinarith [N.room]
  refine ⟨⟨by positivity, hroom⟩, fun α => ?_, ?_, ?_, ?_⟩
  · rw [esize, eH, eν']
    refine ⟨by nlinarith [mul_pos H0 (zero_lt_one.trans_le O1)], ?_⟩
    rw [esize, eK, eν]
    -- compare the squares
    have q1 : H ≤ K * Q ^ (-(7 / 8) : ℝ) := by
      have q2 : K ^ (1 / 8 : ℝ) = H := by rw [hH, few]
      have q3 : K = H * K ^ (7 / 8 : ℝ) := by
        rw [← q2, ← Real.rpow_add K0]; norm_num
      have q4 : Q ^ (7 / 8 : ℝ) ≤ K ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow Q0.le h.many (by norm_num)
      have q5 : 0 < Q ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos Q0 _
      rw [Real.rpow_neg Q0.le, ← div_eq_mul_inv, le_div_iff₀ q5]
      calc _ ≤ H * K ^ (7 / 8 : ℝ) := by gcongr
        _ = K := q3.symm
    have q0 : 0 < Q ^ (-(7 / 8) : ℝ) := Real.rpow_pos_of_pos Q0 _
    set q := Q ^ (-(7 / 8) : ℝ)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (1 + 12 * H) * (3 * H * O) ≤ (13 * H) * (3 * H * O) := by gcongr; linarith
      _ = 39 * H ^ 2 * O := by ring
      _ ≤ 64 * (K * q) ^ 2 * O := by gcongr; linarith
      _ = (4 * q) ^ 2 * ((4 * K) * (K * O)) := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [eK, eν]; nlinarith [mul_pos K0 (zero_lt_one.trans_le O1), mul_le_mul K1 O1 zero_le_one K0.le]
  · rw [esize, eK, eν]
    refine h.many.trans (Real.le_sqrt_of_sq_le ?_)
    calc K ^ 2 = K * (K * 1) := by ring
      _ ≤ (1 + 4 * K) * (K * O) := by gcongr; linarith
  · rw [hH, few]
    exact Real.rpow_le_rpow Q0.le h.many (by norm_num)

/-- An envelope on a part of a zone. -/
theorem zone_env {M : ℕ → ℝ} (hE : ∀ (f : ℝ → ℝ) (φ S a b : ℝ) (n : ℕ), 0 < n →
    Density f → a < b → 0 < φ → 0 < S → S * (b - a) ≤ 8 * φ →
    (∀ x ∈ Icc a b, φ / 4 ≤ f x ∧ f x ≤ φ) →
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|) →
    1 ≤ (1 + units n φ S a b) * (n * φ * (b - a)) →
      ∃ Z : Batch → ℝ, IsEnv f n a b Z ∧ Mom f n Z M (esize n φ S a b))
    (hf : Density f) (hn : 0 < n) (hZ : IsZone f φ s a b) {α β : ℝ} (h1 : a ≤ α) (h2 : α < β)
    (h3 : β ≤ b) (h4 : 1 ≤ (1 + units n φ (8 * s) α β) * (n * φ * (β - α))) :
    ∃ Z : Batch → ℝ, IsEnv f n α β Z ∧ Mom f n Z M (esize n φ (8 * s) α β) := by
  have hsub : Icc α β ⊆ Icc a b := Icc_subset_Icc h1 h3
  have hs := hZ.slope_pos
  exact hE f φ (8 * s) α β n hn hf h2 hZ.pos (by positivity)
    (by have := hZ.slope_le; nlinarith) (fun x hx => ⟨hZ.low x (hsub hx), hZ.top x (hsub hx)⟩)
    (fun x hx y hy => hZ.lip x (hsub hx) y (hsub hy)) h4

/-- What holds for a sample: all best sums are at most `c`, and one is nearly `c`. -/
def Central (f : ℝ → ℝ) (D : Set ℝ) (g : ℕ → ℝ) (U : Set ℝ) (c e : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    Prop :=
  ∀ y : ℝ, (∀ c' ∈ best f D X, (hits X Uᶜ c' : ℝ) ≤ y) →
    (∀ c' ∈ best f D X, tot g c' ≤ c + e + y) ∧
      ((best f D X).Nonempty → ∃ c' ∈ best f D X, c - e - y ≤ tot g c')

/-- The moments of the sum of the greatest value and the envelope. -/
theorem top_mom {M : ℕ → ℝ} {F : ℝ → ℝ} {Z : Batch → ℝ} {σ : ℝ} (hg : ∀ k, |g k| ≤ 1)
    (hn : 0 < n) (hab : a < b) (hF : Continuous F) (hFf : ∀ x ∈ Icc a b, f x = F x)
    (hZ : IsEnv f n a b Z) (hM : Mom f n Z M σ) :
    Measurable[countField (Ico a b)] (fun w => top g F n a b Z w + Z w) ∧
    (∀ w, 0 ≤ top g F n a b Z w + Z w) ∧
    Mom f n (fun w => top g F n a b Z w + Z w) (fun k => 2 ^ k * M k) σ := by
  have hm : Measurable[countField (Ico a b)] (fun w => top g F n a b Z w + Z w) :=
    (top_measurable hF hn hab hZ.meas).add hZ.meas
  have h0 (w) := abs_le.1 (top_abs hg (hZ.dom F hF hFf w))
  refine ⟨hm, fun w => by linarith [(h0 w).1], fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hM k hk
  have h3 (w) : (top g F n a b Z w + Z w) ^ k ≤ 2 ^ k * Z w ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [(h0 w).1]) (by linarith [(h0 w).2]) k
  have h4 : Integrable (fun w => (top g F n a b Z w + Z w) ^ k) (poissonSample (law f) n) := by
    refine (h1.const_mul (2 ^ k)).mono' ((field_meas hm).pow_const k).aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (by linarith [(h0 w).1]) k)]
    exact h3 w
  refine ⟨h4, (integral_mono h4 (h1.const_mul _) h3).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  gcongr

end TameBins.Sure
