import Greedy.StuckLinear

/-!
# At a peak, two cuts can help where one does not

The example of oracle/notes/greedy-refinement.md, section 3. The density is 1 up to 1/2, has a
narrow peak at 0.55 and is 0.55 from 0.6 on.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

def peak (x : ℝ) : ℝ :=
  if x ≤ 1/2 then 1 else if x ≤ 11/20 then 1 + 153/2 * (x - 1/2)
    else if x ≤ 3/5 then 11/20 + 171/2 * (3/5 - x) else 11/20

theorem peak_continuous : Continuous peak := by
  unfold peak
  refine continuous_const.if_le (Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
    continuous_const continuous_id continuous_const ?_) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro x hx; subst hx; norm_num
  · intro x hx; subst hx; norm_num
  · intro x hx; subst hx; norm_num

theorem peak_ge (x : ℝ) : 11/20 ≤ peak x := by
  unfold peak
  split_ifs <;> linarith

theorem peak_int (u v : ℝ) : IntervalIntegrable peak volume u v :=
  peak_continuous.intervalIntegrable u v

theorem peak_left {v : ℝ} (h : 0 ≤ v) (hv : v ≤ 1/2) : ∫ x in (0:ℝ)..v, peak x = v := by
  have : ∫ x in (0:ℝ)..v, peak x = ∫ _ in (0:ℝ)..v, (1:ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h] at hx
    exact ite_eq_left (hx.2.trans hv)
  simp [this]

theorem peak_right {u : ℝ} (hu : u = 3/5) : ∫ x in u..1, peak x = 11/50 := by
  subst hu
  have : ∫ x in (3/5:ℝ)..1, peak x = ∫ _ in (3/5:ℝ)..1, (11/20:ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (by norm_num)] at hx
    have h1 := hx.1
    simp only [peak]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rw [this]
  norm_num

theorem peak_mid : ∫ x in (0:ℝ)..3/5, peak x = 39/50 := by
  have h1 : ∫ x in (1/2:ℝ)..11/20, peak x = ∫ x in (1/2:ℝ)..11/20, (-149/4 + 153/2 * x) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (by norm_num)] at hx
    simp only [peak]
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_left hx.2]
    ring
  have h2 : ∫ x in (11/20:ℝ)..3/5, peak x = ∫ x in (11/20:ℝ)..3/5, (1037/20 + -171/2 * x) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (by norm_num)] at hx
    simp only [peak]
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]), ite_eq_left hx.2]
    ring
  rw [integral_affine] at h1 h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (peak_int 0 (11/20)) (peak_int _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (peak_int 0 (1/2)) (peak_int _ _),
    peak_left (by norm_num) le_rfl, h1, h2]
  norm_num

theorem peak_mass : ∫ x in (0:ℝ)..1, peak x = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (peak_int 0 (3/5)) (peak_int _ _),
    peak_mid, peak_right rfl]
  norm_num

/-- **The counterexample at a peak.** There is a continuous positive density on [0,1] with the
following property. Whenever one observation is in (0,0.4) and one in (0.4,0.5), every single
cut of [0,1] raises the loss, but two cuts together lower it by 1/40. -/
theorem peak_example : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ ∫ x in (0:ℝ)..1, f x = 1 ∧
    ∀ x₁ ∈ Ioo (0:ℝ) (2/5), ∀ x₂ ∈ Ioo (2/5:ℝ) (1/2), ∀ l r : Cut [x₁, x₂], l.x = 0 → r.x = 1 →
      (∀ c : Cut [x₁, x₂], l.x < c.x → c.x < r.x → loss f l [] r < loss f l [c] r) ∧
      ∃ c₁ c₂ : Cut [x₁, x₂], Cuts l [c₁, c₂] r ∧
        loss f l [c₁, c₂] r = loss f l [] r - 1/40 := by
  refine ⟨peak, peak_continuous, fun x => by linarith [peak_ge x], peak_mass, ?_⟩
  intro x₁ h₁ x₂ h₂ l r hl hr
  have hlr : l.x < r.x := by rw [hl, hr]; norm_num
  have i1 : IntervalIntegrable peak volume l.x r.x := peak_int _ _
  have i2 : IntervalIntegrable (fun x => peak x ^ 2) volume l.x r.x :=
    (peak_continuous.pow 2).intervalIntegrable _ _
  have cnt (p : ℝ → Prop) [DecidablePred p] : [x₁, x₂].countP (fun y => p y) =
      (if p x₁ then 1 else 0) + (if p x₂ then 1 else 0) := by
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    omega
  have hlk : l.k = 0 := by
    have h := l.above
    rw [cnt, hl, ite_eq_right (by linarith [h₁.1]), ite_eq_right (by linarith [h₂.1])] at h
    omega
  have hle (c : Cut [x₁, x₂]) : c.k ≤ 2 := c.above.trans List.countP_le_length
  have two (c : Cut [x₁, x₂]) (h : x₂ < c.x) : c.k = 2 := by
    have h' := c.below
    rw [cnt, ite_eq_left (by linarith [h₁.2, h₂.1]), ite_eq_left h] at h'
    have := hle c
    omega
  have hrk : r.k = 2 := two r (by rw [hr]; linarith [h₂.2])
  have eT (c : Cut [x₁, x₂]) : target peak l r c = (∫ x in (0:ℝ)..c.x, peak x) - c.x := by
    simp [target, hl, hr, peak_mass]
  have eN (c : Cut [x₁, x₂]) : noise peak l r c = (c.k:ℝ)/2 - ∫ x in (0:ℝ)..c.x, peak x := by
    simp [noise, hl, hr, hlk, hrk, peak_mass]
  constructor
  · intro c h1 h2
    have hg := gain_single h1 h2 i1 i2
    have hw : 0 < (r.x - l.x) / ((c.x - l.x) * (r.x - c.x)) :=
      div_pos (sub_pos.mpr hlr) (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))
    rw [← sub_neg, hg]
    refine mul_neg_of_pos_of_neg hw ?_
    rw [eT, eN]
    rw [hl] at h1
    rw [hr] at h2
    rcases le_or_gt c.x (1/2) with hc | hc
    · rw [peak_left h1.le hc, sub_self]
      have : (c.k:ℝ)/2 - c.x ≠ 0 := by
        have hk := hle c
        interval_cases hh : c.k
        · norm_num; linarith
        · intro h
          have := two c (by push_cast at h; linarith [h₂.2])
          omega
        · intro h; push_cast at h; linarith
      nlinarith [sq_pos_of_ne_zero this]
    · rw [two c (by linarith [h₂.2])]
      have hb : 11/20 * (1 - c.x) ≤ ∫ x in c.x..1, peak x := by
        have := intervalIntegral.integral_mono_on h2.le (intervalIntegrable_const (μ := volume)
          (c := (11/20:ℝ))) (peak_int c.x 1) fun x _ => peak_ge x
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
      have hs := intervalIntegral.integral_add_adjacent_intervals (peak_int 0 c.x) (peak_int c.x 1)
      rw [peak_mass] at hs
      have h0 : 0 < 1 - c.x := sub_pos.mpr h2
      generalize (∫ x in (0:ℝ)..c.x, peak x) = F at *
      generalize (∫ x in c.x..1, peak x) = G at *
      obtain rfl : F = 1 - G := by linarith
      push_cast
      nlinarith
  · let c₁ : Cut [x₁, x₂] := ⟨2/5, 1,
      by rw [cnt, ite_eq_left h₁.2, ite_eq_right (by linarith [h₂.1])],
      by rw [cnt, ite_eq_left h₁.2.le, ite_eq_right (by linarith [h₂.1])]⟩
    let c₂ : Cut [x₁, x₂] := ⟨3/5, 2,
      by rw [cnt, ite_eq_left (by linarith [h₁.2]), ite_eq_left (by linarith [h₂.2])],
      by rw [cnt, ite_eq_left (by linarith [h₁.2]), ite_eq_left (by linarith [h₂.2])]⟩
    have hcs : Cuts l [c₁, c₂] r := by
      refine increasing_cons.mpr ⟨?_, increasing_cons.mpr ⟨?_, increasing_nil.mpr ?_⟩⟩
      · rw [hl]; norm_num [c₁]
      · norm_num [c₁, c₂]
      · rw [hr]; norm_num [c₂]
    refine ⟨c₁, c₂, hcs, ?_⟩
    have hg := gain_eq hcs i1 i2
    have a1 : target peak l r c₁ = 0 := by
      rw [eT]; simp only [c₁]; rw [peak_left (by norm_num) (by norm_num)]; ring
    have a2 : noise peak l r c₁ = 1/10 := by
      rw [eN]; simp only [c₁]; rw [peak_left (by norm_num) (by norm_num)]; norm_num
    have b1 : target peak l r c₂ = 9/50 := by
      rw [eT]; simp only [c₂]; rw [peak_mid]; norm_num
    have b2 : noise peak l r c₂ = 11/50 := by
      rw [eN]; simp only [c₂]; rw [peak_mid]; norm_num
    simp only [energy, edge, a1, a2, b1, b2, (target_ends hlr).1, (target_ends hlr).2,
      (noise_ends hlr).1, (noise_ends hlr).2, hl, hr] at hg
    norm_num [c₁, c₂] at hg
    linarith

end GreedyStuck
