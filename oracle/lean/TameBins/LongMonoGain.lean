module

public import TameBins.LongInterface
import Mathlib.Tactic

/-!
# No long bins for a monotone density: the gain of one cut

Lemma 4 of `oracle/notes/tame-variance-soft.md`. Let `f` be monotone on `I`, let `[α,β]` be a stretch
in `I` with the middle `p`, and `Φ(t) = |∫_p^t |f - f(p)||` (`bend`). The mass between `p` and `t`
differs from that of a constant `f(p)` by `Φ(t)`, with different signs on the two sides
(`MonoStretch.mass`), and `Φ(t)` is at least a multiple of `|t - p|` (`MonoStretch.bend_ge`).
`cut_gain` is the gain of a cut at `p`, a statement on numbers only.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Long

variable {f : ℝ → ℝ} {α β φ s p t : ℝ} {I : Set ℝ}

/-- `|∫_p^t |f - f(p)||`. -/
def bend (f : ℝ → ℝ) (p t : ℝ) : ℝ := |(∫ x in p..t, |f x - f p|)|

theorem bend_nonneg : 0 ≤ bend f p t := abs_nonneg _

/-- `f` is monotone on `I`, and `[α,β]` is a stretch in `I`. -/
structure MonoStretch (f : ℝ → ℝ) (I : Set ℝ) (α β φ s : ℝ) : Prop extends
    Stretch f α β φ s where
  interval : I.OrdConnected
  sub : Icc α β ⊆ I
  mono : MonotoneOn f I ∨ AntitoneOn f I

/-- The middle of the stretch. -/
def mid (α β : ℝ) : ℝ := (α + β) / 2

theorem mid_mem (h : α < β) : α < mid α β ∧ mid α β < β := by
  unfold mid; constructor <;> linarith

namespace MonoStretch

theorem mem_mid (h : MonoStretch f I α β φ s) : mid α β ∈ I :=
  h.sub ⟨(mid_mem h.lt).1.le, (mid_mem h.lt).2.le⟩

/-- The sign of `f - f(p)` on the two sides of `p`. -/
theorem mass (h : MonoStretch f I α β φ s) (hf : Density f) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ t ∈ I, mid α β ≤ t → ∫ x in mid α β..t, f x = f (mid α β) * (t - mid α β) +
        σ * bend f (mid α β) t) ∧
      ∀ t ∈ I, t ≤ mid α β → ∫ x in t..mid α β, f x = f (mid α β) * (mid α β - t) -
        σ * bend f (mid α β) t := by
  set p := mid α β
  have hp : p ∈ I := h.mem_mid
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.integrable.intervalIntegrable
  have hc (a b : ℝ) : IntervalIntegrable (fun _ => f p) volume a b := intervalIntegrable_const
  obtain ⟨σ, hσ, h1, h2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ x ∈ I, p ≤ x → |f x - f p| = σ * (f x - f p)) ∧
      ∀ x ∈ I, x ≤ p → |f x - f p| = -(σ * (f x - f p)) := by
    rcases h.mono with m | m
    · refine ⟨1, .inl rfl, fun x hx hpx => ?_, fun x hx hpx => ?_⟩
      · rw [abs_of_nonneg (sub_nonneg.2 (m hp hx hpx)), one_mul]
      · rw [abs_of_nonpos (sub_nonpos.2 (m hx hp hpx)), one_mul]
    · refine ⟨-1, .inr rfl, fun x hx hpx => ?_, fun x hx hpx => ?_⟩
      · rw [abs_of_nonpos (sub_nonpos.2 (m hp hx hpx))]; ring
      · rw [abs_of_nonneg (sub_nonneg.2 (m hx hp hpx))]; ring
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ, hσ, fun t ht hpt => ?_, fun t ht hpt => ?_⟩
  · have e1 : ∫ x in p..t, |f x - f p| = σ * ((∫ x in p..t, f x) - f p * (t - p)) := by
      rw [intervalIntegral.integral_congr (g := fun x => σ * (f x - f p)) fun x hx => ?_,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi _ _) (hc _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - p)]
      rw [uIcc_of_le hpt] at hx
      exact h1 x (h.interval.out hp ht hx) hx.1
    have e2 : 0 ≤ ∫ x in p..t, |f x - f p| :=
      intervalIntegral.integral_nonneg hpt fun _ _ => abs_nonneg _
    rw [bend, abs_of_nonneg e2, e1]
    linear_combination (f p * (t - p) - ∫ x in p..t, f x) * hσ2
  · have e1 : ∫ x in t..p, |f x - f p| = -(σ * ((∫ x in t..p, f x) - f p * (p - t))) := by
      rw [intervalIntegral.integral_congr (g := fun x => -(σ * (f x - f p))) fun x hx => ?_,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hi _ _) (hc _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (p - t)]
      rw [uIcc_of_le hpt] at hx
      exact h2 x (h.interval.out ht hp hx) hx.2
    have e2 : 0 ≤ ∫ x in t..p, |f x - f p| :=
      intervalIntegral.integral_nonneg hpt fun _ _ => abs_nonneg _
    rw [bend, intervalIntegral.integral_symm t p, abs_neg, abs_of_nonneg e2, e1]
    linear_combination (f p * (p - t) - ∫ x in t..p, f x) * hσ2

/-- `|f - f(p)|` grows at least like a line up to the end of the stretch and is not smaller beyond. -/
theorem slope_ge (h : MonoStretch f I α β φ s) {x : ℝ} (hx : x ∈ I) :
    s * min |x - mid α β| ((β - α) / 2) ≤ |f x - f (mid α β)| := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  have hs := h.slope_pos
  have key : ∀ y ∈ Icc α β, s * |y - mid α β| ≤ |f y - f (mid α β)| := by
    intro y hy
    have hm : mid α β ∈ Icc α β := ⟨c1.le, c2.le⟩
    rcases le_total y (mid α β) with k | k
    · rw [abs_of_nonpos (by linarith : y - mid α β ≤ 0)]
      rcases h.slope with g | g
      · have := g y hy _ hm k
        rw [abs_sub_comm (f y)]; refine le_trans ?_ (le_abs_self _); linarith
      · have := g y hy _ hm k
        refine le_trans ?_ (le_abs_self _); linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y - mid α β)]
      rcases h.slope with g | g
      · have := g _ hm y hy k
        refine le_trans ?_ (le_abs_self _); linarith
      · have := g _ hm y hy k
        rw [abs_sub_comm (f y)]; refine le_trans ?_ (le_abs_self _); linarith
  by_cases hxE : x ∈ Icc α β
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le).trans (key x hxE)
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le).trans ?_
  have hα : α ∈ Icc α β := left_mem_Icc.2 h.lt.le
  have hβ : β ∈ Icc α β := right_mem_Icc.2 h.lt.le
  have kα := key α hα
  have kβ := key β hβ
  rw [show |α - mid α β| = (β - α) / 2 by
    rw [abs_of_nonpos (by linarith)]; unfold mid; ring] at kα
  rw [show |β - mid α β| = (β - α) / 2 by
    rw [abs_of_nonneg (by linarith)]; unfold mid; ring] at kβ
  have hp := h.mem_mid
  rw [mem_Icc, not_and_or, not_le, not_le] at hxE
  rcases hxE with k | k
  · refine kα.trans ?_
    rcases h.mono with m | m
    · have a1 := m (h.sub hα) hp c1.le
      have a2 := m hx (h.sub hα) k.le
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have a1 := m (h.sub hα) hp c1.le
      have a2 := m hx (h.sub hα) k.le
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · refine kβ.trans ?_
    rcases h.mono with m | m
    · have a1 := m hp (h.sub hβ) c2.le
      have a2 := m (h.sub hβ) hx k.le
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := m hp (h.sub hβ) c2.le
      have a2 := m (h.sub hβ) hx k.le
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- `Φ` is at least a multiple of the distance, outside of the stretch. -/
theorem bend_ge (h : MonoStretch f I α β φ s) (hf : Density f) (ht : t ∈ I)
    (hE : t ≤ α ∨ β ≤ t) :
    s * ((β - α) / 2) / 4 * |t - mid α β| ≤ bend f (mid α β) t := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  have hs := h.slope_pos
  set p := mid α β
  set x₀ := (β - α) / 2 with hx₀
  have h0 : 0 < x₀ := by linarith [h.lt]
  have hd : x₀ ≤ |t - p| := by
    rcases hE with k | k
    · rw [abs_of_nonpos (by linarith)]; simp only [p, mid, x₀]; linarith
    · rw [abs_of_nonneg (by linarith)]; simp only [p, mid, x₀]; linarith
  have hg (a b : ℝ) : IntervalIntegrable (fun x => |f x - f p|) volume a b :=
    (hf.integrable.intervalIntegrable.sub intervalIntegrable_const).abs
  -- the half of the way that is further from `p`
  set m := (p + t) / 2
  have hmI : m ∈ I := h.interval.uIcc_subset h.mem_mid ht (by
    simp only [m, mem_uIcc]; rcases le_total p t with k | k
    · left; constructor <;> linarith
    · right; constructor <;> linarith)
  have low : ∀ x ∈ uIcc m t, s * x₀ / 2 ≤ |f x - f p| := by
    intro x hx
    have hxI : x ∈ I := h.interval.uIcc_subset hmI ht hx
    refine le_trans ?_ (h.slope_ge hxI)
    have h1 : |t - p| / 2 ≤ |x - p| := by
      simp only [m, mem_uIcc] at hx
      rcases le_total p t with k | k
      · have : p + (t - p) / 2 ≤ x := by rcases hx with hx | hx <;> linarith [hx.1, hx.2]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · have : x ≤ p + (t - p) / 2 := by rcases hx with hx | hx <;> linarith [hx.1, hx.2]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have : x₀ / 2 ≤ min |x - p| x₀ := le_min (by linarith) (by linarith)
    calc s * x₀ / 2 = s * (x₀ / 2) := by ring
      _ ≤ _ := by gcongr
  have pos : ∀ x : ℝ, 0 ≤ |f x - f p| := fun x => abs_nonneg _
  have add := intervalIntegral.integral_add_adjacent_intervals (hg p m) (hg m t)
  unfold bend
  rcases le_total p t with k | k
  · have hmt : m ≤ t := by simp only [m]; linarith
    have hpm : p ≤ m := by simp only [m]; linarith
    have a1 := intervalIntegral.integral_mono_on hmt (intervalIntegrable_const (c := s * x₀ / 2))
      (hg m t) fun x hx => low x (by rwa [uIcc_of_le hmt])
    rw [intervalIntegral.integral_const, smul_eq_mul] at a1
    have a2 := intervalIntegral.integral_nonneg (μ := volume) hpm fun x _ => pos x
    refine le_trans ?_ (le_abs_self _)
    rw [abs_of_nonneg (by linarith), ← add]
    have : t - m = (t - p) / 2 := by simp only [m]; ring
    rw [this] at a1; linarith
  · have hmt : t ≤ m := by simp only [m]; linarith
    have hpm : m ≤ p := by simp only [m]; linarith
    have a1 := intervalIntegral.integral_mono_on hmt (intervalIntegrable_const (c := s * x₀ / 2))
      (hg t m) fun x hx => low x (by rwa [uIcc_comm, uIcc_of_le hmt])
    rw [intervalIntegral.integral_const, smul_eq_mul] at a1
    have a2 := intervalIntegral.integral_nonneg (μ := volume) hpm fun x _ => pos x
    have e : ∫ x in p..t, |f x - f p| = -((∫ x in t..m, |f x - f p|) + ∫ x in m..p, |f x - f p|) := by
      rw [← add, intervalIntegral.integral_symm m p, intervalIntegral.integral_symm t m]; ring
    rw [e, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    have : m - t = (p - t) / 2 := by simp only [m]; ring
    rw [this] at a1
    have h5 : |t - p| = p - t := by rw [abs_of_nonpos (by linarith)]; ring
    rw [h5]; linarith

end MonoStretch

/-- **One cut**, in numbers. The two parts have `c` observations, the expected count `v` and the length
`h`. The expected counts differ from those of a line with the slope `F` by at least `k h`, with
different signs, and the errors are at most `θ` times these differences. -/
theorem cut_gain {c₁ c₂ v₁ v₂ h₁ h₂ F σ k x₀ θ : ℝ} (h0 : 0 < x₀) (h1 : x₀ ≤ h₁) (h2 : x₀ ≤ h₂)
    (hσ : σ ^ 2 = 1) (hk : 0 ≤ k) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (a1 : k * h₁ ≤ σ * (F * h₁ - v₁))
    (a2 : k * h₂ ≤ σ * (v₂ - F * h₂)) (w1 : |c₁ - v₁| ≤ θ * (σ * (F * h₁ - v₁)))
    (w2 : |c₂ - v₂| ≤ θ * (σ * (v₂ - F * h₂))) :
    c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂ + 2 * (1 - θ ^ 2) * k ^ 2 * x₀ ≤
      (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) := by
  have ha : 0 < h₁ := h0.trans_le h1
  have hb : 0 < h₂ := h0.trans_le h2
  set A := σ * (F * h₁ - v₁)
  set B := σ * (v₂ - F * h₂)
  set T := A / h₁ + B / h₂
  have hT : 2 * k ≤ T := by
    have b1 : k ≤ A / h₁ := by rwa [le_div_iff₀ ha]
    have b2 : k ≤ B / h₂ := by rwa [le_div_iff₀ hb]
    simp only [T]; linarith
  have hw : ((c₁ - v₁) / h₁ - (c₂ - v₂) / h₂) ^ 2 ≤ θ ^ 2 * T ^ 2 := by
    have e1 : |(c₁ - v₁) / h₁ - (c₂ - v₂) / h₂| ≤ θ * T := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos hb]
      calc |c₁ - v₁| / h₁ + |c₂ - v₂| / h₂ ≤ θ * A / h₁ + θ * B / h₂ := by gcongr
        _ = θ * T := by simp only [T]; ring
    have := pow_le_pow_left₀ (abs_nonneg _) e1 2
    rwa [sq_abs, mul_pow] at this
  have hm : x₀ / 2 ≤ h₁ * h₂ / (h₁ + h₂) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha.le, mul_le_mul_of_nonneg_right h1 hb.le]
  have id1 : c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂ -
      (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) =
      -(h₁ * h₂ / (h₁ + h₂) * ((v₁ / h₁ - v₂ / h₂) ^ 2 -
        ((c₁ - v₁) / h₁ - (c₂ - v₂) / h₂) ^ 2)) := by
    field_simp; ring
  have id2 : (v₁ / h₁ - v₂ / h₂) ^ 2 = T ^ 2 := by
    have : T = -σ * (v₁ / h₁ - v₂ / h₂) := by simp only [T, A, B]; field_simp; ring
    rw [this, mul_pow, neg_sq, hσ, one_mul]
  have hT2 : (2 * k) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
  have hθ2 : 0 ≤ 1 - θ ^ 2 := by nlinarith
  have k3 : x₀ / 2 * ((1 - θ ^ 2) * (2 * k) ^ 2) ≤ h₁ * h₂ / (h₁ + h₂) *
      ((v₁ / h₁ - v₂ / h₂) ^ 2 - ((c₁ - v₁) / h₁ - (c₂ - v₂) / h₂) ^ 2) := by
    refine mul_le_mul hm ?_ (by positivity) (by positivity)
    rw [id2]
    nlinarith [mul_le_mul_of_nonneg_left hT2 hθ2]
  linarith

end TameBins.Long
