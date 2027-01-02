module

public import RegularSecond.Counter.NoiseBound

/-! # Spline score versus realized loss on a short deterministic list

Only a Hölder bound with exponent 1/3 on the slope is needed here. The
diagonal is bounded absolutely at order n^(-5/6) on the close window,
which suffices at the larger scale of the hindsight gain. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

variable {f v : ℝ → ℝ} {C F : ℝ} {m n J : ℕ}

variable {ε c : ℝ}

private theorem power23 {x a K : ℝ} (hn : (0:ℝ) < n) (h : Ord n x K a) :
    Ord n (x ^ (2/3:ℝ)) (K ^ (2/3:ℝ)) (a * (2/3)) := by
  have hx := h.1
  refine ⟨by positivity, (rpow_le_rpow hx h.2 (show (0:ℝ) ≤ 2/3 by norm_num)).trans_eq ?_⟩
  rw [mul_rpow (h.coef hn) (by positivity), ← rpow_mul hn.le]

private theorem scale_absorb (hf : UnitH1 f v) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, Ord n b B (1/6) →
      6 * (n:ℝ) ^ (-(5/6):ℝ) + 16 * b / n ≤ ε * unitScale f v n := by
  have hA : 0 < slopeEnergy v := hf.nonuniform
  let a := (slopeEnergy v / 6) ^ (1/3:ℝ)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [small_scale hf ((6 + 16 * B) / √a) hε, eventually_ge_atTop 1] with n hi hn b hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : √(bestCount v n) = √a * (n:ℝ) ^ (1/6:ℝ) := by
    rw [bestCount_eq hA, sqrt_mul ha.le, sqrt_eq_rpow ((n:ℝ) ^ _), ← rpow_mul hn'.le]
    norm_num [a]
  refine le_trans ?_ hi
  rw [hq, show (-(5/6):ℝ) = 1/6 - 1 by norm_num, rpow_sub_one hn'.ne']
  calc _ ≤ 6 * ((n:ℝ) ^ (1/6:ℝ) / n) + 16 * (B * (n:ℝ) ^ (1/6:ℝ)) / n := by
          gcongr; exact hb.2
       _ = _ := by field_simp

theorem trend_tail (hf : UnitH1 f v) (hC : 0 ≤ C)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |v x - v y| ≤ C * |x-y|^(1/3:ℝ))
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m, CloseTo v n m →
      sampleLaw f n {X | ε * unitScale f v n < |discrepancy f (Spline.cells c n) m X|} ≤
        ENNReal.ofReal (K * (n:ℝ) ^ (-(1/6):ℝ)) := by
  obtain ⟨F, hF1, hF⟩ := hf.bounded
  have hA : 0 < slopeEnergy v := hf.nonuniform
  have hF0 : 0 ≤ F := by linarith
  let M := 2 * ((slopeEnergy v / 6) ^ (1/3 : ℝ))⁻¹
  let B := 7 * (c+1)^2 * M
  let A := slopeEnergy v
  obtain ⟨K, hK⟩ := cost_ord (Kb := B) (KR := F * (48 * (c+1)^3 * M^2))
    (KV := F * (12 * (c+1)^2 * A * M^4) + F * (98 * C^2 * c⁻¹ ^ (2/3:ℝ) * M^2))
    (Ks := B + √(A * M))
  refine ⟨K, ?_⟩
  filter_upwards [ords hA C hc, scale_absorb hf B hε] with n ho he m hm
  have hn : (0:ℝ) < n := by exact_mod_cast ho.one
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast ho.one
  obtain ⟨hmenu, hmi⟩ := ho.close m hm
  have hm0 := (ho.menu m hmenu).1
  set J := Spline.cells c n
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have ob : Ord n (7 * J ^ 2 / m : ℝ) B (1/6) := by
    rw [div_eq_mul_inv]
    exact (((k 7 (by norm_num)).mul hn (ho.J.pow hn 2)).mul hn hmi).mono hn1 (by norm_num)
  have oR : Ord n (F * (48 * J ^ 3 / m ^ 2) : ℝ) (F * (48 * (c+1)^3 * M^2)) (1/12) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact ((k F hF0).mul hn (((k 48 (by norm_num)).mul hn (ho.J.pow hn 3)).mul hn (hmi.pow hn 2))).mono
      hn1 (by norm_num)
  have oV₁ : Ord n (F * (12 * J ^ 2 * slopeEnergy v / m ^ 4)) (F * (12 * (c+1)^2 * A * M^4))
        (-(5/6)) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact ((k F hF0).mul hn ((((k 12 (by norm_num)).mul hn (ho.J.pow hn 2)).mul hn
      (k A hA.le)).mul hn (hmi.pow hn 4))).mono hn1 (by norm_num)
  have oV₂ : Ord n (F * (98 * C^2 * (J:ℝ)⁻¹ ^ (2/3:ℝ) / m ^ 2))
      (F * (98 * C^2 * c⁻¹ ^ (2/3:ℝ) * M^2)) (-(5/6)) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact ((k F hF0).mul hn (((k (98*C^2) (by positivity)).mul hn (power23 hn ho.Ji)).mul hn
      (hmi.pow hn 2))).mono hn1 (by norm_num [standard])
  have oA : Ord n (A / m : ℝ) (A * M) (-(1/3)) := by
    rw [div_eq_mul_inv]; exact ((k A hA.le).mul hn hmi).mono hn1 (by norm_num)
  have os := ob.add hn1 (oA.sqrt hn) (c := 1/6) le_rfl (by norm_num)
  have hcost := hK hn1 ob oR (oV₁.add hn1 oV₂ le_rfl le_rfl) os
  have ht : (0:ℝ) < (n:ℝ) ^ (-(5/6):ℝ) := by positivity
  have key := discrepancy_tail hf hF hC hv ho.cell hm0 ho.one ht rfl rfl rfl rfl
  exact (measure_mono (fun X hX => (he _ ob).trans_lt hX)).trans
    (key.trans (ENNReal.ofReal_le_ofReal hcost.2))

/-- On a short list the criterion after subtracting the deterministic trend
has the same fluctuations as realized loss up to oₚ(γₙ) and a common term. -/
theorem trend_likely (hf : UnitH1 f v) (hC : 0 ≤ C)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |v x - v y| ≤ C * |x-y|^(1/3:ℝ))
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ m ∈ S, CloseTo v n m) →
      (S.card:ℝ) ≤ (n:ℝ) ^ (1/40:ℝ) →
      sampleLaw f n {X | ∃ m ∈ S, ε * unitScale f v n <
        |splineCrit (Spline.cells c n) m X - Spline.base f (splinePilot (Spline.cells c n) X) X -
          trend f (Spline.cells c n) n m - (lossAt f m X - ((m:ℝ)/n + bias f (1/m) 0))|} ≤
      ENNReal.ofReal ε := by
  obtain ⟨K, hK⟩ := trend_tail hf hC hv hc hε
  filter_upwards [hK, eventually_ge_atTop 1, ord_small |K|
    (show (1/40:ℝ) + -(1/6) < 0 by norm_num) hε] with n hn hn1 hs S hS hcard
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  let E (m : ℕ) : Set (Fin n → ℝ) := {X | ε * unitScale f v n < |discrepancy f (Spline.cells c n) m X|}
  refine (measure_mono (t := ⋃ m ∈ S, E m) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro X ⟨m, hm, h⟩; exact mem_biUnion hm h
  refine (Finset.sum_le_sum fun m hm => (hn m (hS m hm)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hlim := hs (|K| * (n:ℝ) ^ ((1/40:ℝ) + -(1/6))) ⟨by positivity, le_rfl⟩
  rw [rpow_zero, mul_one] at hlim
  calc
    _ ≤ (n:ℝ) ^ (1/40:ℝ) * (|K| * (n:ℝ) ^ (-(1/6):ℝ)) := by gcongr
    _ = |K| * (n:ℝ) ^ ((1/40:ℝ) + -(1/6)) := by rw [rpow_add hn']; ring
    _ ≤ ε := hlim

end OracleCount.RegularSecond.Counter
