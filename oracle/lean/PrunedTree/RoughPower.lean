import PrunedTree.RoughMain

/-! # Roughness of order p > 2/3 bounds the one of order 2/3

Hölder's inequality: V_(2/3)(g) ≤ V_p(g)^(2/(3p)). -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open RoughRisk (Family rough RoughLE)

variable {g : ℝ → ℝ} {p W : ℝ}

theorem order_nonneg (h : RoughLE g p W) : 0 ≤ W := by simpa using h ∅ RoughRisk.family_empty

/-- The summand of order p from the one of order 2/3. -/
theorem summand_power {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (p : ℝ) :
    r * (b^(1/3:ℝ) / r)^(3*p/2) = (b / r)^(p/2) * r^(1-p) := by
  rw [Real.div_rpow (by positivity) hr.le, Real.div_rpow hb hr.le, ← Real.rpow_mul hb, Real.rpow_sub hr, Real.rpow_one,
    show 3*p/2 = p/2 + p by ring, Real.rpow_add hr, show 1/3*(p/2+p) = p/2 by ring]
  field_simp

/-- **Hölder's inequality.** -/
theorem rough_power (hp : 2/3 < p) (h : RoughLE g p W) : ∀ S, Family S → rough g S ≤ W^(2/(3*p)) := fun S hS => by
  have hp0 : 0 < p := by linarith
  have hr (I) (hI : I ∈ S) : 0 < I.2 - I.1 := sub_pos.mpr (hS.sub I hI).2.1
  have hb (I) (hI : I ∈ S) : 0 ≤ SharpRisk.bias g I.1 I.2 := SharpRisk.bias_nonneg (hS.sub I hI).2.1.le
  have hl : ∑ I ∈ S, (I.2 - I.1) ≤ 1 := by simpa using hS.sum_mono (w := id) fun _ _ _ _ h => h
  have hl0 : 0 ≤ ∑ I ∈ S, (I.2 - I.1) := sum_nonneg fun I hI => (hr I hI).le
  set w : ℝ × ℝ → ℝ := fun I => max 0 (I.2 - I.1) with hw
  have hwe (I) (hI : I ∈ S) : w I = I.2 - I.1 := max_eq_right (hr I hI).le
  set x : ℝ × ℝ → ℝ := fun I => max 0 (SharpRisk.bias g I.1 I.2 ^ (1/3:ℝ) / (I.2 - I.1)) with hx
  have hxe (I) (hI : I ∈ S) : x I = SharpRisk.bias g I.1 I.2 ^ (1/3:ℝ) / (I.2 - I.1) :=
    max_eq_right (div_nonneg (Real.rpow_nonneg (hb I hI) _) (hr I hI).le)
  have h1 := Real.inner_le_weight_mul_Lp_of_nonneg S (p := 3*p/2) (by linarith) w x
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
  have e1 : ∑ I ∈ S, w I * x I = rough g S := sum_congr rfl fun I hI => by
    rw [hwe I hI, hxe I hI, mul_div_cancel₀ _ (hr I hI).ne']
  have e2 : ∑ I ∈ S, w I = ∑ I ∈ S, (I.2 - I.1) := sum_congr rfl hwe
  have e3 : ∑ I ∈ S, w I * x I ^ (3*p/2) ≤ W := by
    refine (sum_congr rfl fun I hI => ?_).trans_le (h S hS)
    rw [hwe I hI, hxe I hI, summand_power (hb I hI) (hr I hI)]
  rw [e1, e2, show (3*p/2)⁻¹ = 2/(3*p) by field_simp] at h1
  have hq : 2/(3*p) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine h1.trans ?_
  calc _ ≤ 1 * W^(2/(3*p)) := by
        gcongr
        · exact Real.rpow_le_one hl0 hl (by linarith)
    _ = _ := one_mul _

end OracleCount.PrunedTree.Good
