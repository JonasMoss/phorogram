import Greedy.RateBound
import H1Counts.Public

/-!
# The rate for densities on [0,1], and the case of a monotone density

The first part passes from a density on [0,1] to its constant extension to the line. The second part
is the case of a density whose slope is bounded above and away from zero, for example 1/2 + x. Then the
middle of a bin is a good noiseless cut.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyStuck

variable {f g : ℝ → ℝ}

/-! ### Only the values on [0,1] matter -/

section Congr
variable (h : ∀ x ∈ Icc (0:ℝ) 1, f x = g x)
include h

theorem integral_unit_congr (F : ℝ → ℝ → ℝ) {a c : ℝ} (h0 : 0 ≤ a) (hac : a ≤ c) (h1 : c ≤ 1) :
    ∫ x in a..c, F x (f x) = ∫ x in a..c, F x (g x) :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le hac] at hx
    simp only [h x ⟨h0.trans hx.1, hx.2.trans h1⟩]

theorem loss_congr {X : List ℝ} {l r : Cut X} (cs : List (Cut X)) (h0 : 0 ≤ l.x)
    (hlr : l.x ≤ r.x) (h1 : r.x ≤ 1) : loss f l cs r = loss g l cs r :=
  integral_unit_congr h (fun x y => (hist l cs r x - y)^2) h0 hlr h1

theorem Greedy.congr {X : List ℝ} {pick : Rule X} (hg : Greedy f pick) : Greedy g pick := by
  have e {l r : Cut X} (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1) (cs : List (Cut X)) :=
    loss_congr h cs h0 hlr.le h1
  constructor
  · intro l r h0 hlr h1 hc c h2 h3
    rw [← e h0 hlr h1, ← e h0 hlr h1]; exact hg.stop l r h0 hlr h1 hc c h2 h3
  · intro l r c h0 hlr h1 hc
    simp only [← e h0 hlr h1]; exact hg.cut l r c h0 hlr h1 hc

theorem treeLoss_congr {X : List ℝ} (pick : Rule X) : treeLoss f pick = treeLoss g pick :=
  congrArg iInf (funext fun _ => loss_congr h _ le_rfl zero_le_one le_rfl)

theorem OneCut.congr {κ : ℝ} (hO : OneCut f κ) : OneCut g κ := by
  intro a c h0 hac h1
  obtain ⟨u, h2, h3, h4⟩ := hO a c h0 hac h1
  have e1 := integral_unit_congr h (fun _ y => y) h0 hac.le h1
  have e2 := integral_unit_congr h (fun _ y => y) h0 h2.le (h3.le.trans h1)
  have e3 := integral_unit_congr h (fun _ y => (avg f a c - y)^2) h0 hac.le h1
  refine ⟨u, h2, h3, ?_⟩
  rw [bias, drop, tilt] at h4 ⊢
  rw [avg, ← e1, ← e2, ← avg, ← e3]
  exact h4

end Congr

/-- A density on [0,1] with Lipschitz constant L. -/
structure LipDensity (f : ℝ → ℝ) (L : ℝ) : Prop where
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ L * |x - y|

theorem LipDensity.pos {L : ℝ} (h : LipDensity f L) : 0 ≤ L := by
  have := (abs_nonneg _).trans (h.lip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩)
  simpa using this

theorem LipDensity.h1 {L : ℝ} (h : LipDensity f L) : H1Density f := by
  have hl : LipschitzOnWith L.toNNReal f (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h.pos]
    exact h.lip x hx y hy
  have hac := hl.absolutelyContinuousOnInterval
  refine ⟨hac, ?_, h.nonneg, h.mass⟩
  have hb : ∀ x ∈ Ioo (0:ℝ) 1, |deriv f x| ≤ L := fun x hx => by
    have := norm_deriv_le_of_lipschitzOn (x₀ := x) (s := uIcc (0:ℝ) 1)
      (by rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhds hx.1 hx.2) hl
    rwa [Real.norm_eq_abs, Real.coe_toNNReal _ h.pos] at this
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Integrable.mono' (g := fun _ => L^2) (integrable_const _)
    (((measurable_deriv f).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2

theorem LipDensity.ext_lip {L : ℝ} (h : LipDensity f L) (x y : ℝ) :
    |ext f x - ext f y| ≤ L * |x - y| := by
  refine (h.lip _ (clip_mem x) _ (clip_mem y)).trans (mul_le_mul_of_nonneg_left ?_ h.pos)
  rw [max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by
    simpa using abs_min_sub_min_le_max x 1 y 1)

/-- The rate for a Lipschitz density on [0,1] for which one noiseless cut is always good. -/
theorem LipDensity.rate {L κ : ℝ} (h : LipDensity f L) (hκ : 0 < κ) (hO : OneCut f κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → MeanBound f n (C * (n:ℝ)^(-(2/3):ℝ)) := by
  have hO' : OneCut f (min κ 1) := fun a c h0 hac h1 => by
    obtain ⟨u, h2, h3, h4⟩ := hO a c h0 hac h1
    exact ⟨u, h2, h3, (mul_le_mul_of_nonneg_right (min_le_left _ _) (bias_nonneg hac.le)).trans h4⟩
  have he : ∀ x ∈ Icc (0:ℝ) 1, f x = ext f x := fun x hx => (ext_eq hx).symm
  have hL : ∀ x y, |ext f x - ext f y| ≤ max L 1 * |x - y| := fun x y =>
    (h.ext_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨C, hC, H⟩ := rate_core h.h1.dens (le_max_right _ _) hL (lt_min hκ one_pos)
    (min_le_right _ _) (hO'.congr he)
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := H n hn
  rw [h.h1.law_ext] at k3 k4 k5
  refine ⟨K, k1, k2, k3, k4, ?_⟩
  filter_upwards [k5] with X hX pick hg
  rw [treeLoss_congr he]
  exact hX pick (hg.congr he)

/-! ### Slope bounded away from zero -/

/-- The slope of s * f lies between b and L on [0,1]. With s = 1 the density increases, with s = -1 it
decreases. No derivative is needed. -/
def SlopeBetween (f : ℝ → ℝ) (s b L : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → b * (y-x) ≤ s * (f y - f x) ∧ s * (f y - f x) ≤ L * (y-x)

theorem SlopeBetween.lip {s b L : ℝ} (h : SlopeBetween f s b L) (hb : 0 < b) (hs : s^2 = 1) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ L * |x - y| := by
  have key : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ L * |y - x| := fun x y h0 hxy h1 => by
    obtain ⟨h2, h3⟩ := h x y h0 hxy h1
    have h4 := (mul_nonneg hb.le (sub_nonneg.mpr hxy)).trans h2
    have h5 : |s| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hs]; norm_num
    rwa [← abs_of_nonneg h4, abs_mul, h5, one_mul, ← abs_of_nonneg (sub_nonneg.mpr hxy)] at h3
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm (f x), abs_sub_comm x]; exact key x y hx.1 hxy hy.2
  · exact key y x hy.1 hxy hx.2

/-- The middle of the bin takes a fixed share of the bias. -/
theorem SlopeBetween.oneCut {s b L : ℝ} (hf : Continuous f) (h : SlopeBetween f s b L) (hb : 0 < b)
    (hL0 : 0 < L) (hs : s^2 = 1) (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    OneCut f (b^2/(16*L^2)) := by
  intro a c h0 hac h1
  set w := (c-a)/2 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  have hu : a + w - a = w := by ring
  have hcu : c - (a+w) = w := by rw [hw]; ring
  have hca : c - a = 2*w := by rw [hw]; ring
  refine ⟨a+w, by linarith, by linarith, ?_⟩
  have e1 : tilt f a c (a+w) = -((∫ x in a..a+w, (f (x+w) - f x)) / 2) := by
    have e2 : ∫ x in a..a+w, f (x+w) = ∫ x in a+w..c, f x := by
      rw [intervalIntegral.integral_comp_add_right (fun x => f x)]
      congr 1; rw [← hcu]; ring
    have hf' : Continuous fun x => f (x+w) := by fun_prop
    rw [intervalIntegral.integral_sub (hf'.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), e2, tilt, hu, hca, split_int hf a (a+w) c]
    field_simp; ring
  have e3 : b*w*w ≤ s * ∫ x in a..a+w, (f (x+w) - f x) := by
    have := intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := a+w) (by linarith)
      (f := fun _ => b*w) (g := fun x => s * (f (x+w) - f x)) intervalIntegrable_const
      ((show Continuous fun x => s * (f (x+w) - f x) by fun_prop).intervalIntegrable _ _)
      fun x hx => by
        have := (h x (x+w) (h0.trans hx.1) (by linarith) (by linarith [hx.2])).1
        rwa [add_sub_cancel_left] at this
    rw [intervalIntegral.integral_const, smul_eq_mul, hu, intervalIntegral.integral_const_mul] at this
    linarith
  set I := ∫ x in a..a+w, (f (x+w) - f x)
  have e4 : (b*w*w)^2 ≤ I^2 := by
    refine (pow_le_pow_left₀ (by positivity) e3 2).trans_eq ?_
    rw [mul_pow, hs, one_mul]
  have h2 : drop f a c (a+w) = I^2/(2*w) := by
    rw [drop, e1, fac, hu, hcu, hca]; field_simp
  have h3 := bias_le hL hf hac
  rw [h2, le_div_iff₀ (by positivity)]
  rw [hca] at h3
  calc _ ≤ b^2/(16*L^2) * (L^2*(2*w)^3) * (2*w) := by gcongr
    _ = (b*w*w)^2 := by field_simp; ring
    _ ≤ _ := e4

/-- **Greedy splitting from one bin, monotone case.** If f is a density on [0,1] whose slope lies
between two positive numbers, or between two negative ones, then the expected loss is at most
C n^(-2/3). The bound K holds for all greedy rules at the same time. -/
theorem greedy_rate_of_slope {s b L : ℝ} (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hm : ∫ x in (0:ℝ)..1, f x = 1) (hs : s = 1 ∨ s = -1) (hb : 0 < b) (h : SlopeBetween f s b L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → MeanBound f n (C * (n:ℝ)^(-(2/3):ℝ)) := by
  have hs2 : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hd : LipDensity f L := ⟨h0, hm, h.lip hb hs2⟩
  have hL0 : 0 < L := by
    have := h 0 1 le_rfl zero_le_one le_rfl; linarith [this.1, this.2]
  have he : ∀ x ∈ Icc (0:ℝ) 1, ext f x = f x := fun x hx => ext_eq hx
  have h' : SlopeBetween (ext f) s b L := fun x y hx hxy hy => by
    rw [he x ⟨hx, hxy.trans hy⟩, he y ⟨hx.trans hxy, hy⟩]; exact h x y hx hxy hy
  exact hd.rate (by positivity) ((h'.oneCut hd.h1.dens.cont hb hL0 hs2 hd.ext_lip).congr he)

end GreedyStuck
