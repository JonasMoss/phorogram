module

public import TameBins.CriticalRangeHeavy
import Mathlib.Tactic

/-!
# Arms with a limit greater than 3/2

Such an arm meets `O(n^(2/3))` bins of near fits (`light_few`). The first `n` shells have a
convergent sum, and beyond them there are few observations.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

namespace CritRange
open CritShape

variable {f : ℝ → ℝ} {e : End} {D : Set ℝ} {L : EReal} {a r c U : ℝ}

/-- The mass beyond `U` under a power bound. -/
theorem tail_le (hf : Density f) (hU : 0 < U) (hr : 1 < r)
    (h : ∀ u ∈ Ioi U, e.psi f u ≤ c * u ^ (-r)) :
    ∫ u in Ioi U, e.psi f u ≤ c * (U ^ (1 - r) / (r - 1)) := by
  have h1 : ∫ u in Ioi U, e.psi f u ≤ ∫ u in Ioi U, c * u ^ (-r) :=
    setIntegral_mono_on (integrableOn_psi hf.integrable e measurableSet_Ioi)
      ((integrableOn_Ioi_rpow_of_lt (by linarith) hU).const_mul c) measurableSet_Ioi h
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hU] at h1
  refine h1.trans (le_of_eq ?_)
  rw [show -r + 1 = -(r - 1) by ring, neg_div_neg_eq, neg_sub]

/-- The bins that meet the end of an arm. -/
theorem meet_tail (hf : Density f) (D : Set ℝ) (e : End) (n : ℕ) (U : ℝ) :
    MeetD D f n (e.pt '' Ici U) (n * ∫ u in Ioi U, e.psi f u) := by
  have h := MeetD.tally hf D n (e.measurableSet_slice (measurableSet_Ici (a := U)))
  rwa [e.setIntegral_slice measurableSet_Ici, integral_Ici_eq_integral_Ioi] at h

theorem light_few (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (h : Live f e)
    (hL : HasLim f e L) (hr : ((3 / 2 : ℝ) : EReal) < L) : ∀ᶠ a in atTop, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, MeetD D f n (e.arm a) (C * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hr
  have h1 : 3 / 2 < r := by exact_mod_cast h1
  obtain ⟨c, hc, h3⟩ := exists_bound h hL h2
  obtain ⟨C, hC, h4⟩ := shells_few
  have hd := hf.density
  have hlog := log_two_ge
  -- the sum over the shells
  set b : ℕ → ℝ := fun k => (c * (((k : ℝ) + 1) / 2) ^ (-r)) ^ (2 / 3 : ℝ) with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => by positivity
  have hs : Summable b := by
    have h5 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-r * (2 / 3)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
    refine (h5.mul_left (c ^ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (-r * (2 / 3)))).congr fun k => ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [hb]
    simp only
    rw [Real.mul_rpow hc (by positivity), ← Real.rpow_mul (by positivity),
      show ((k : ℝ) + 1) / 2 = 1 / 2 * (k + 1) by ring, Real.mul_rpow (by norm_num) hk]
    push_cast; ring
  filter_upwards [h3, h.arm hf hl] with a h5 h6
  have ha := h6.one_le
  have hrr : 0 < r - 1 := by linarith
  refine ⟨C * (∑' k, b k) + 2 * c / (r - 1), add_nonneg (mul_nonneg hC.le (tsum_nonneg hb0))
    (by positivity), fun n => ?_⟩
  set U := a + n * Real.log 2
  have hUa : a ≤ U := le_add_of_nonneg_right (by positivity)
  have hU1 : 1 ≤ U := ha.trans hUa
  have hsub : e.arm a ⊆ e.pt '' Ioo a U ∪ e.pt '' Ici U := by
    rw [← image_union]
    refine image_mono fun u hu => ?_
    rcases lt_or_ge u U with h | h
    exacts [.inl ⟨hu, h⟩, .inr h]
  refine ((h4 f D e a hd hD h6 n n).union (meet_tail hd D e n U)).mono hsub ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (hs.sum_le_tsum (Finset.range n) fun k _ => hb0 k) (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h7 : ((k : ℝ) + 1) / 2 ≤ a + k * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have h8 : e.psi f (a + k * Real.log 2) ≤ c * (((k : ℝ) + 1) / 2) ^ (-r) := by
      refine (h5 _ (le_add_of_nonneg_right (by positivity))).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) h7 (by linarith)) hc
    have h9 := psi_nonneg hd e (a + k * Real.log 2)
    rw [Real.mul_rpow (Nat.cast_nonneg _) h9, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h9 h8 (by norm_num)) (by positivity)
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    have h0' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 h0
    have h7 := tail_le (e := e) hd (by linarith : 0 < U) (by linarith : 1 < r)
      fun u hu => h5 u (hUa.trans (le_of_lt hu))
    have h8 : U ^ (1 - r) ≤ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      have k1 : (n : ℝ) / 2 ≤ U := by
        have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)
        linarith
      calc U ^ (1 - r) ≤ U ^ (-(1 / 3) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
        _ ≤ ((n : ℝ) / 2) ^ (-(1 / 3) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) k1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
            rw [Real.div_rpow (by linarith) two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
              mul_comm]
        _ ≤ _ := by
            gcongr
            exact Real.rpow_le_self_of_one_le one_le_two (by norm_num)
    have h9 : (n : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc (n : ℝ) * ∫ u in Ioi U, e.psi f u
        ≤ n * (c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ) / (r - 1))) := by
          refine mul_le_mul_of_nonneg_left (h7.trans ?_) (by linarith)
          gcongr
      _ = _ := by rw [← h9]; ring

end CritRange
end TameBins.Profile.Tails
