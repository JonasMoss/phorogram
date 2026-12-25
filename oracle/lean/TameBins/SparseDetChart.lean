module

public import TameBins.SparseProbFrame
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: the scale `V`

All that section 3 of `oracle/notes/sparse-lean.md` uses of a far region is in the structure `Chart`:
`V` is monotone, it maps the region onto `(0, Y)`, and the distance to `z` grows at least like
`e^(V/δ)` (S3 of the note).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Det
open TameBins.Exhaust (seg)

/-- The facts about `V = place f n r₀` that are used. The region is `r₀ < x`, `V x < Y`. -/
structure Chart (V : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (δ z r₀ Y : ℝ) : Prop where
  mono : Monotone V
  total : ∀ a b, V b - V a ≤ n
  zero : V r₀ = 0
  strict : ∀ x y, r₀ ≤ x → x < y → V x < Y → V x < V y
  grow : ∀ x y, r₀ < x → V x < Y → x ≤ y →
    (x - z) * Real.exp ((min (V y) Y - V x) / δ) ≤ y - z
  onto : ∀ v, 0 < v → v < Y → ∃ x, V x = v
  dom : ∀ x, r₀ < x → V x < Y → x ∈ D
  conn : D.OrdConnected
  left : z ≤ r₀
  one_le : 1 ≤ n
  pos : 0 < δ

variable {f V : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {δ z r₀ Y x y v : ℝ} {r₁ : EReal}

/-- **S3** inside of the region and up to its right end. -/
theorem grow_log (h : Frame f D n δ z r₀ r₁ Y) (hx : r₀ < x) (hxy : x ≤ y)
    (hy : (y : EReal) ≤ r₁) :
    place f n r₀ y - place f n r₀ x ≤ δ * Real.log ((y - z) / (x - z)) := by
  have hi := h.density.integrable
  have hz : 0 < x - z := by linarith [h.left]
  have h1 : place f n r₀ y - place f n r₀ x = ∫ s in x..y, n * f s := by
    rw [place, place, ← mul_sub, intervalIntegral.integral_interval_sub_left hi.intervalIntegrable
      hi.intervalIntegrable, intervalIntegral.integral_const_mul]
  have h2 : (∫ s in x..y, δ * (s - z)⁻¹) = δ * Real.log ((y - z) / (x - z)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun s => s⁻¹) z, integral_inv_of_pos hz (by linarith)]
  rw [h1, ← h2]
  have h3 : ContinuousOn (fun s => δ * (s - z)⁻¹) (uIcc x y) := by
    rw [uIcc_of_le hxy]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_)
    have := hs.1; exact (by linarith : 0 < s - z).ne'
  refine intervalIntegral.integral_mono_on_of_le_Ioo hxy (hi.const_mul _).intervalIntegrable
    h3.intervalIntegrable fun s hs => ?_
  have h4 : 0 < s - z := by linarith [hs.1]
  have h5 := h.small s ⟨EReal.coe_lt_coe_iff.2 (hx.trans hs.1),
    (EReal.coe_lt_coe_iff.2 hs.2).trans_le hy⟩
  rw [← div_eq_mul_inv, le_div_iff₀ h4]
  linarith

theorem grow_exp (h : Frame f D n δ z r₀ r₁ Y) (hδ : 0 < δ) (hx : r₀ < x) (hxy : x ≤ y)
    (hy : (y : EReal) ≤ r₁) :
    (x - z) * Real.exp ((place f n r₀ y - place f n r₀ x) / δ) ≤ y - z := by
  have hz : 0 < x - z := by linarith [h.left]
  have hz' : 0 < (y - z) / (x - z) := div_pos (by linarith) hz
  have h1 : (place f n r₀ y - place f n r₀ x) / δ ≤ Real.log ((y - z) / (x - z)) := by
    rw [div_le_iff₀ hδ, mul_comm]; exact grow_log h hx hxy hy
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_log hz', le_div_iff₀ hz] at h2
  linarith

theorem place_onto (h : Frame f D n δ z r₀ r₁ Y) (hv : 0 < v) (hvY : v < Y) :
    ∃ x, place f n r₀ x = v := by
  have hc := Prob.place_cont (n := n) (r₀ := r₀) h.density
  have h1 : ∃ x, v ≤ place f n r₀ x := by
    by_cases ht : r₁ = ⊤
    · subst ht
      have h2 : seg r₀ ⊤ = Ioi r₀ := by ext x; simp [seg]
      have h3 : Tendsto (place f n r₀) atTop (𝓝 Y) := by
        rw [h.total, h2]
        exact (intervalIntegral_tendsto_integral_Ioi r₀ h.density.integrable.integrableOn
          tendsto_id).const_mul _
      exact ((h3.eventually (lt_mem_nhds hvY)).exists).imp fun _ h => h.le
    · have h2 : ((r₁.toReal : ℝ) : EReal) = r₁ :=
        EReal.coe_toReal ht ((bot_le.trans_lt h.lt).ne')
      exact ⟨r₁.toReal, hvY.le.trans ((Prob.place_top h _).2 h2.ge)⟩
  obtain ⟨x, hx⟩ := h1
  have h4 : place f n r₀ r₀ ≤ v := by rw [Prob.place_self]; exact hv.le
  exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h4⟩ ⟨_, hx⟩

/-- A far region has a chart. -/
theorem chart (h : Frame f D n δ z r₀ r₁ Y) (hδ : 0 < δ) :
    Chart (place f n r₀) D n δ z r₀ Y where
  mono := Prob.place_mono h.density
  total a b := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases le_total a b with hab | hab
    · have hi := h.density.integrable
      have h1 : place f n r₀ b - place f n r₀ a = n * ∫ s in a..b, f s := by
        rw [place, place, ← mul_sub, intervalIntegral.integral_interval_sub_left
          hi.intervalIntegrable hi.intervalIntegrable]
      have h2 : ∫ s in a..b, f s ≤ 1 := by
        rw [← h.density.total, intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral hi (ae_of_all _ h.density.nonneg)
      rw [h1]; nlinarith
    · linarith [Prob.place_mono (n := n) (r₀ := r₀) h.density hab]
  zero := Prob.place_self
  strict x y hx hxy hxY := by
    rcases le_total (y : EReal) r₁ with h1 | h1
    · exact Prob.place_lt h hx hxy h1
    · exact hxY.trans_le ((Prob.place_top h y).2 h1)
  grow x y hx hxY hxy := by
    have hxr : (x : EReal) < r₁ := not_le.1 fun h1 => hxY.not_ge ((Prob.place_top h x).2 h1)
    have hz : 0 < x - z := by linarith [h.left]
    rcases le_total (y : EReal) r₁ with h1 | h1
    · refine le_trans ?_ (grow_exp h hδ hx hxy h1)
      gcongr; exact min_le_left _ _
    · have h2 : ((r₁.toReal : ℝ) : EReal) = r₁ :=
        EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top y) h1) ((bot_le.trans_lt h.lt).ne')
      have h3 : x ≤ r₁.toReal := EReal.coe_le_coe_iff.1 (h2 ▸ hxr.le)
      have h4 : r₁.toReal ≤ y := EReal.coe_le_coe_iff.1 (h2 ▸ h1)
      refine le_trans ?_ ((grow_exp h hδ hx h3 h2.le).trans (by linarith))
      gcongr; exact (min_le_right _ _).trans ((Prob.place_top h _).2 h2.ge)
  onto _ := place_onto h
  dom x hx hxY := h.domain.mem (h.pos x ⟨EReal.coe_lt_coe_iff.2 hx, not_le.1 fun h1 =>
    hxY.not_ge ((Prob.place_top h x).2 h1)⟩).ne'
  conn := h.domain.interval
  left := h.left
  one_le := h.one_le
  pos := hδ

namespace Chart

variable (h : Chart V D n δ z r₀ Y)
include h

theorem lt_place (hx : 0 < V x) : r₀ < x := by
  by_contra h1
  have := h.mono (not_lt.1 h1)
  rw [h.zero] at this; linarith

theorem nonneg (hx : r₀ ≤ x) : 0 ≤ V x := h.zero ▸ h.mono hx

/-- `V` separates a point of the region from all points to the left. -/
theorem lt (hy : 0 < V y) (hyY : V y < Y) (hxy : x < y) : V x < V y := by
  rcases le_or_gt r₀ x with h1 | h1
  · exact h.strict x y h1 hxy ((h.mono hxy.le).trans_lt hyY)
  · have := h.mono h1.le
    rw [h.zero] at this; linarith

theorem lt_of_lt (hx : V x < V y) : x < y := not_le.1 fun h1 => hx.not_ge (h.mono h1)

theorem inj (hx : 0 < V x) (hxY : V x < Y) (hxy : V x = V y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd hxy (h.strict x y (h.lt_place hx).le h1 hxY).ne
  · exact h1
  · exact absurd hxy.symm (h.lt hx hxY h1).ne

/-- The distance is multiplied: `t(x) ≤ (t(y) - t(x)) / (e^(u/δ) - 1)` if `V` grows by `u`. -/
theorem ratio {u : ℝ} (hx : r₀ < x) (hxY : V x < Y) (hu : 0 < u) (hy : u ≤ min (V y) Y - V x) :
    0 < x - z ∧ x < y ∧ 0 < decay δ u ∧ x - z ≤ decay δ u * (y - x) := by
  have hz : 0 < x - z := by linarith [h.left]
  have h1 : x < y := h.lt_of_lt (by linarith [min_le_left (V y) Y])
  have h2 := h.grow x y hx hxY h1.le
  have h3 : 0 < Real.exp (u / δ) - 1 := by
    have := Real.add_one_lt_exp (div_pos hu h.pos).ne'
    linarith [div_pos hu h.pos]
  have h4 : Real.exp (u / δ) ≤ Real.exp ((min (V y) Y - V x) / δ) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right hy h.pos.le)
  refine ⟨hz, h1, inv_pos.2 h3, ?_⟩
  rw [decay, inv_mul_eq_div, le_div_iff₀ h3]
  nlinarith [mul_le_mul_of_nonneg_left h4 hz.le]

end Chart

end TameBins.Sparse.Det
