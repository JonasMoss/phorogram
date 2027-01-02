module

public import RegularSecond.LineFormula.NodeDet

/-! # The statistic of the near bins hardly changes with the partial sums -/

open MeasureTheory Set Real Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineH1
open LineFormula Upper
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
/-- The arithmetic of the error terms. -/
theorem stable_alg {n : ℕ} {b h F Δ ρ : ℝ} (hn : 0 < n) (hb1 : 1 ≤ b) (hρ : 0 ≤ ρ)
    (hh : 0 < h) (hh1 : 1 / h ≤ 2 * b) (hF : 0 ≤ F) (hΔ : Δ ^ 2 ≤ 4 * b ^ ρ) :
    1 / (n ^ 2 * h) * ((√b)⁻¹ * n + n * (2 * F / b) + n / b ^ (1 + ρ) * (1 + Δ ^ 2 / (√b)⁻¹)) ≤
      (12 + 4 * F) * (√b / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < b := by linarith
  have hsb : 1 ≤ √b := one_le_sqrt.mpr hb1
  have hsq : √b * √b = b := mul_self_sqrt hb0.le
  have hbρ : 1 ≤ b ^ ρ := one_le_rpow hb1 hρ
  have e : b ^ (1 + ρ) = b * b ^ ρ := by rw [rpow_add hb0, rpow_one]
  calc _ = 1 / h * (1 / n ^ 2 * ((√b)⁻¹ * n + n * (2 * F / b) + n / b ^ (1 + ρ) * (1 + Δ ^ 2 * √b))) := by
        rw [div_inv_eq_mul]; field_simp
    _ ≤ 2 * b * (1 / n ^ 2 * ((√b)⁻¹ * n + n * (2 * F / b) +
          n / b ^ (1 + ρ) * (b ^ ρ * √b + 4 * b ^ ρ * √b))) := by
        gcongr
        exact one_le_mul_of_one_le_of_one_le hbρ hsb
    _ = 2 * (b * (√b)⁻¹) / n + 4 * F * 1 / n + 10 * √b / n := by rw [e]; field_simp; ring
    _ ≤ 2 * √b / n + 4 * F * √b / n + 10 * √b / n := by
        rw [show b * (√b)⁻¹ = √b by field_simp; linarith]; gcongr
    _ = _ := by ring

include hΩ hf

theorem near_stable {ρ ε B : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hB : 0 ≤ B) (R : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℝ, ∀ G : ℝ × ℝ, 1 / G.1 ≤ 2 * lineCount f' n → lineCount f' n ≤ 2 * (1 / G.1) →
    Cut f n (lineCount f' n ^ (1 + ρ)) P G → ∀ z z' : P → ℝ, (∀ s, |z s - z' s| ≤ B * log n) →
    -(nearFam f n (lineCount f' n ^ (1 + ρ)) R G).stat (dlaw f) n
      ((nearFam f n (lineCount f' n ^ (1 + ρ)) R G).inc z) ≤
    max (-(nearFam f n (lineCount f' n ^ (1 + ρ)) R G).stat (dlaw f) n
      ((nearFam f n (lineCount f' n ^ (1 + ρ)) R G).inc z')) 0 + ε * lineScale f f' n := by
  have hw := weak hΩ hf
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have hF := le_bound hΩ hf
  set F := 1 + √(∫ t, f' t ^ 2)
  have hF0 : 0 < F := by positivity
  have hb := count_tendsto hΩ hf
  have h3 := hb.eventually ((isLittleO_log_rpow_atTop (show 0 < ρ / 2 by positivity)).bound
    (show 0 < 1 / (4 * B + 1) by positivity))
  filter_upwards [log_le hΩ hf, h3, scale_facts hΩ hf 1, err_small hΩ hf (12 + 4 * F) hε]
    with n h1 h2 ⟨hn, hb1, _, hl, _⟩ herr P ⟨h, a⟩ hG hG2 hC z z' hz
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hsb : 1 ≤ √b := one_le_sqrt.mpr hb1.le
  have hlog : 0 ≤ log (n:ℝ) := log_natCast_nonneg n
  simp only [Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by linarith : 0 ≤ log b), abs_of_nonneg (by positivity)] at h2
  have hΔ : (2 * (B * log n)) ^ 2 ≤ 4 * b ^ ρ := by
    have e : b ^ ρ = (b ^ (ρ / 2)) ^ 2 := by rw [← rpow_natCast, ← rpow_mul hb0.le]; norm_num
    rw [e, mul_pow, show (2:ℝ) ^ 2 = 4 by norm_num]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num)
    have h5 : 0 ≤ b ^ (ρ / 2) := by positivity
    calc B * log n ≤ B * (4 * (1 / (4 * B + 1) * b ^ (ρ / 2))) := by gcongr; linarith
      _ = 4 * B / (4 * B + 1) * b ^ (ρ / 2) := by ring
      _ ≤ 1 * b ^ (ρ / 2) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  have k1 : 0 < h := hC.1
  simp only at hG hG2
  set l := b ^ (1 + ρ) with hl
  have hl0 : 0 < l := by positivity
  have s4 : h ≤ 2 / b := by
    rw [le_div_iff₀ hb0]
    have := mul_le_mul_of_nonneg_left hG2 k1.le
    rwa [show h * (2 * (1 / h)) = 2 by field_simp] at this
  have hgood := hC.near (R := R)
  set 𝓕 := nearFam f n l R (h, a)
  have hθ : 0 < (√b)⁻¹ := by positivity
  have hc : 0 < 1 / (n ^ 2 * h) := by positivity
  have mem {j : ℤ} (hj : j ∈ nearJ f n l R (h, a)) : j ∈ heavyF f n l h a := (Finset.mem_filter.mp hj).1
  have hst := stab (n := n) (J := nearJ f n l R (h, a)) (p := fun j => (dlaw f).real (cell h a j))
    (p' := fun j => (dlaw f).real (cell h a j)) (y := 𝓕.inc z) (y' := 𝓕.inc z')
    (Δ := 2 * (B * log n)) (θ := (√b)⁻¹) (c := 1 / (n ^ 2 * h))
    (c' := 1 / (n ^ 2 * h)) (m := 2 * F / b) (l := l) hθ (inv_le_one_of_one_le₀ hsb)
    (by positivity) (by positivity) (le_mul_of_one_le_left hc.le (by linarith)) hl0
    (fun j hj => by
      have hl' := hgood.left j hj; have hr' := hgood.right j hj
      simp only [Fam.inc, dite_eq_left hl', dite_eq_left hr']
      have u1 := abs_le.mp (hz ⟨_, hl'⟩); have u2 := abs_le.mp (hz ⟨_, hr'⟩)
      rw [abs_le]; constructor <;> linarith [u1.1, u1.2, u2.1, u2.2])
    (fun j _ => by simp) (fun j _ => measureReal_nonneg)
    (fun j _ => by
      refine (mass_short hw hF (by nlinarith)).trans ?_
      calc _ = F * h := by ring
        _ ≤ F * (2 / b) := by gcongr
        _ = _ := by ring)
    (by
      rw [← measureReal_biUnion_finset (fun i _ j _ hij => cell_disjoint k1 hij)
        fun j _ => measurableSet_cell h a j]
      exact measureReal_le_one)
    (fun j hj => (mem_heavyF hw hl0 k1).mp (mem hj)) (by positivity)
  have alg := stable_alg hn hb1.le hρ.le k1 hG hF0.le hΔ
  have e1 : 𝓕.stat (dlaw f) n (𝓕.inc z') = ∑ j ∈ nearJ f n l R (h, a), 1 / (n ^ 2 * h) *
    (𝓕.inc z' j ^ 2 - n * (dlaw f).real (cell h a j) * (1 - (dlaw f).real (cell h a j))) := rfl
  have e2 : -𝓕.stat (dlaw f) n (𝓕.inc z) ≤ 1 / (n ^ 2 * h) * ∑ j ∈ nearJ f n l R (h, a),
      (n * (dlaw f).real (cell h a j) - 𝓕.inc z j ^ 2) := by
    have : 𝓕.stat (dlaw f) n (𝓕.inc z) = ∑ j ∈ nearJ f n l R (h, a), 1 / (n ^ 2 * h) *
      (𝓕.inc z j ^ 2 - n * (dlaw f).real (cell h a j) * (1 - (dlaw f).real (cell h a j))) := rfl
    rw [this, ← Finset.mul_sum, ← mul_neg, ← Finset.sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
    have : 0 ≤ n * (dlaw f).real (cell h a j) * (dlaw f).real (cell h a j) := by positivity
    linarith
  rw [e1]
  linarith

end OracleCount.RegularSecond.LineH1
