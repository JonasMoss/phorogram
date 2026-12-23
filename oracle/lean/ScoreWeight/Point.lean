module

public import ScoreWeight.Base

/-! # The two bounds at one point

Let θ = (a²/b)^(1/3), w = b^(1/3) a^(2/3) and W = (b a)^(2/3). A mesh with s knots per length costs
θ b φ(s/θ).

* `point_low`: cost plus the price (κ/2) A³ per knot is at least C W + (3/2) κ A w, up to a factor
  that tends to 1 as A → 0. This is Young's inequality and replaces Hölder's inequality.
* `point_up`: if s ≥ β w and s ≥ σ, the cost is at most C W + κ w/√β + K a²/σ². -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk GeneralPilot
variable {a b s κ M K A β σ : ℝ}

/-- The parameters of a point in terms of θ and v = b^(1/3). -/
theorem point_scale (ha : 0 < a) (hb : 0 < b) : ∃ v, 0 < v ∧ b^(1/3:ℝ) = v ∧ b = v^3 ∧
    b^(1/3:ℝ) * a^(2/3:ℝ) = unitOf a b * v^2 ∧ (b*a)^(2/3:ℝ) = unitOf a b * v^3 ∧
    a^2 = (unitOf a b)^3 * v^3 := by
  have hv : 0 < b^(1/3:ℝ) := by positivity
  have hb3 : b = (b^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have e1 : unitOf a b * b^(1/3:ℝ) = a^(2/3:ℝ) := by
    rw [unitOf, ← Real.mul_rpow (by positivity) hb.le, div_mul_cancel₀ _ hb.ne',
      ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have e2 : (unitOf a b)^3 = a^2/b := by
    rw [unitOf, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨_, hv, rfl, hb3, ?_, ?_, ?_⟩
  · rw [← e1]; ring
  · rw [← hb3, unitOf_mul ha hb, mul_comm]
  · rw [← hb3, e2, div_mul_cancel₀ _ hb.ne']

theorem gridC_unit (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    gridC a b (1/s) = unitOf a b * (b * GridGeneral.phi (s/unitOf a b)) := by
  have hu := unitOf_pos ha hb
  have h1 := gridC_phi ha hb (div_pos hs hu)
  rwa [mul_div_cancel₀ _ hu.ne'] at h1

/-- Young's inequality for v³/y + (A y)² A/2. -/
theorem young {v y : ℝ} (hv : 0 < v) (hy : 0 < y) (hA : 0 < A) :
    3/2 * A * v^2 ≤ v^3/y + A^3/2 * y^2 := by
  have h : 0 ≤ (v - A*y)^2 * (2*v + A*y) := by positivity
  have e : v^3/y + A^3/2*y^2 - 3/2*A*v^2 = (v - A*y)^2 * (2*v + A*y) / (2*y) := by
    field_simp; ring
  have := div_nonneg h (by positivity : 0 ≤ 2*y)
  linarith

/-- Equality holds only if v = A y. -/
theorem young_eq {v y : ℝ} (hv : 0 < v) (hy : 0 < y) (hA : 0 < A)
    (h : v^3/y + A^3/2 * y^2 = 3/2 * A * v^2) : v = A*y := by
  have e : v^3/y + A^3/2*y^2 - 3/2*A*v^2 = (v - A*y)^2 * (2*v + A*y) / (2*y) := by
    field_simp; ring
  rw [h, sub_self, eq_comm, div_eq_zero_iff, mul_eq_zero] at e
  rcases e with (e | e) | e
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e)
  · nlinarith [mul_pos hA hy]
  · linarith

/-- The factor lost where b is small. -/
def cut (b A M : ℝ) : ℝ := max 0 (1 - A^2*M/(3*(b^(1/3:ℝ))^2))

theorem point_low (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) (h : ∀ r, 0 < r → κ/√(r+M) ≤ GridGeneral.phi r - sharpC)
    (hA : 0 < A) (s : ℝ) :
    ENNReal.ofReal (sharpC * (b*a)^(2/3:ℝ) + κ*(3/2)*A*(b^(1/3:ℝ) * a^(2/3:ℝ) * cut b A M)) ≤
      placeCost a b s + ENNReal.ofReal (κ/2*A^3*s) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [mul_zero, Real.zero_rpow (by norm_num)]; simp
  have hb := hb.lt_of_ne fun h => ha.ne' (hab h.symm)
  rcases le_or_gt s 0 with hs | hs
  · rw [placeCost_none ha hb hs, top_add]; exact le_top
  rw [placeCost_pos a b hs, ← ENNReal.ofReal_add (gridC_nonneg a hb.le (by positivity))
    (by positivity), gridC_unit ha hb hs]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨v, hv, e1, e2, e3, e4, -⟩ := point_scale ha hb
  have hθ := unitOf_pos ha hb
  rw [e3, e4, cut, e1]
  set θ := unitOf a b
  rw [e2]
  have hr := div_pos hs hθ
  rcases le_total (1 - A^2*M/(3*v^2)) 0 with hc | hc
  · rw [max_eq_left hc]
    have h1 := mul_le_mul_of_nonneg_left (sharpC_le_phi hr) (by positivity : 0 ≤ θ*v^3)
    have h2 : 0 ≤ κ/2*A^3*s := by positivity
    linarith
  · rw [max_eq_right hc]
    have hy : 0 < √(s/θ+M) := Real.sqrt_pos.2 (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (h _ hr) (by positivity : 0 ≤ θ*v^3)
    have h2 := mul_le_mul_of_nonneg_left (young hv hy hA) (by positivity : 0 ≤ κ*θ)
    rw [Real.sq_sqrt (by positivity)] at h2
    have e5 : κ*θ*(v^3/√(s/θ+M) + A^3/2*(s/θ+M)) =
        θ*v^3*(κ/√(s/θ+M)) + κ/2*A^3*s + κ/2*A^3*(M*θ) := by field_simp; ring
    have e6 : κ*(3/2)*A*(θ*v^2*(1 - A^2*M/(3*v^2))) =
        κ*θ*(3/2*A*v^2) - κ/2*A^3*(M*θ) := by field_simp
    rw [e6]; linarith

theorem point_up (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (h : ∀ r, 0 < r → GridGeneral.phi r - sharpC ≤ κ/√r + K/r^2)
    (hβ : 0 < β) (hσ : 0 < σ)
    (h1 : β * (b^(1/3:ℝ) * a^(2/3:ℝ)) ≤ s) (h2 : σ ≤ s) :
    gridC a b (1/s) ≤ sharpC * (b*a)^(2/3:ℝ) + κ/√β * (b^(1/3:ℝ) * a^(2/3:ℝ)) + K/σ^2*a^2 := by
  have hs := hσ.trans_le h2
  rcases ha.eq_or_lt with rfl | ha
  · rw [gridC_flat hb (one_div_pos.2 hs), mul_zero, Real.zero_rpow (by norm_num)]; simp
  have hb := hb.lt_of_ne fun h => ha.ne' (hab h.symm)
  obtain ⟨v, hv, e1, e2, e3, e4, e5⟩ := point_scale ha hb
  have hθ := unitOf_pos ha hb
  rw [e3] at h1 ⊢
  rw [gridC_unit ha hb hs, e4, e5]
  set θ := unitOf a b
  rw [e2]
  have hr := div_pos hs hθ
  have h3 := mul_le_mul_of_nonneg_left (h _ hr) (by positivity : 0 ≤ θ*v^3)
  have hq : √β * v ≤ √(s/θ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hβ.le, le_div_iff₀ hθ]; linarith
  have hβ' := Real.sqrt_pos.2 hβ
  have h4 : θ*v^3*(κ/√(s/θ)) ≤ κ/√β*(θ*v^2) := by
    calc _ ≤ θ*v^3*(κ/(√β*v)) := by gcongr
      _ = _ := by field_simp
  have h5 : θ*v^3*(K/(s/θ)^2) ≤ K/σ^2*(θ^3*v^3) := by
    calc _ = K/s^2*(θ^3*v^3) := by field_simp
      _ ≤ _ := by gcongr
  linarith

end OracleCount.ScoreWeight
