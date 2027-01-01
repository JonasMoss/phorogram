import TameRate.Unseen
import TameRate.Seen
import TameRisk.Fixed.Main

/-! # Good intervals

On a good interval of length w, f is of order b and |f'| of order b/w, up to a factor K. Such are the dyadic pieces near
a pole. Here are the bias from both sides, and the integral of `unseenMin`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk

variable {f : ℝ → ℝ} {n : ℕ} {u v s t K b : ℝ}

/-- The smaller one of f² and n^(-2/3) (f|f'|)^(2/3). Its integral is Mₙ. -/
def low (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := min (f x ^ 2) ((n:ℝ)^(-(2/3):ℝ) * TameRisk.rate f x)

/-- f is of order b on (u,v), and |f'| of order b/(v-u). -/
structure Good (f : ℝ → ℝ) (K b u v : ℝ) : Prop where
  left : 0 ≤ u
  lt : u < v
  right : v ≤ 1
  pos : 0 < b
  one : 1 ≤ K
  mono : Mono f (Ioo u v)
  diff : ∀ x ∈ Ioo u v, DifferentiableAt ℝ f x
  size : ∀ x ∈ Ioo u v, b ≤ f x ∧ f x ≤ K*b
  slope : ∀ x ∈ Ioo u v, b ≤ K*((v-u)*|deriv f x|) ∧ (v-u)*|deriv f x| ≤ K*b

namespace Good

/-- f changes at least as a line with the slope b/(K w). -/
theorem change (g : Good f K b u v) {x y : ℝ} (hx : x ∈ Ioo u v) (hy : y ∈ Ioo u v) (hxy : x ≤ y) :
    (MonotoneOn f (Ioo u v) ∧ b/(K*(v-u))*(y-x) ≤ f y - f x) ∨
      (AntitoneOn f (Ioo u v) ∧ b/(K*(v-u))*(y-x) ≤ f x - f y) := by
  have hw := sub_pos.mpr g.lt
  have hK : 0 < K := by linarith [g.one]
  have hd (z) (hz : z ∈ Ioo u v) : b/(K*(v-u)) ≤ |deriv f z| := by
    rw [div_le_iff₀ (by positivity)]; linarith [(g.slope z hz).1]
  have hc : ContinuousOn f (Ioo u v) := fun z hz => (g.diff z hz).continuousAt.continuousWithinAt
  have hD : DifferentiableOn ℝ f (interior (Ioo u v)) := fun z hz =>
    (g.diff z (interior_subset hz)).differentiableWithinAt
  rcases g.mono with hm | hm
  · refine Or.inl ⟨hm, (convex_Ioo u v).mul_sub_le_image_sub_of_le_deriv hc hD (fun z hz => ?_) x hx y hy hxy⟩
    have hz := interior_subset hz
    have h0 : 0 ≤ deriv f z := by
      rw [← derivWithin_of_isOpen isOpen_Ioo hz]; exact hm.derivWithin_nonneg
    rw [← abs_of_nonneg h0]; exact hd z hz
  · refine Or.inr ⟨hm, ?_⟩
    have := (convex_Ioo u v).mul_sub_le_image_sub_of_le_deriv (f := fun z => -f z) hc.neg hD.neg (C := b/(K*(v-u)))
      (fun z hz => ?_) x hx y hy hxy
    · linarith
    have hz := interior_subset hz
    have h0 : deriv f z ≤ 0 := by
      rw [← derivWithin_of_isOpen isOpen_Ioo hz]; exact hm.derivWithin_nonpos
    rw [deriv.fun_neg, ← abs_of_nonpos h0]; exact hd z hz

/-- **The bias from below.** -/
theorem bias_ge (g : Good f K b u v) (h : SDens f) (hus : u ≤ s) (hst : s < t) (htv : t ≤ v) :
    (b/(K*(v-u)))^2*(t-s)^3/108 ≤ bias f s t := by
  have hl := sub_pos.mpr hst
  have hw := sub_pos.mpr g.lt
  have hK : 0 < K := by linarith [g.one]
  have hb := g.pos
  set d := b/(K*(v-u)) with hd
  have hd0 : 0 < d := by positivity
  have hx : s+(t-s)/3 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hy : s+2*(t-s)/3 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have e (A : ℝ) : (t-s)/3*(A^2/4) = (t-s)*A^2/12 := by ring
  have key {A : ℝ} (hA : d*((t-s)/3) ≤ A) : d^2*(t-s)^3/108 ≤ (t-s)/3*(A^2/4) := by
    have h1 := pow_le_pow_left₀ (by positivity) hA 2
    have h2 := mul_le_mul_of_nonneg_left h1 hl.le
    rw [e]; refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h2 (by norm_num : (0:ℝ) ≤ 12)); ring
  rcases g.change hx hy (by linarith) with ⟨hm, hc⟩ | ⟨hm, hc⟩
  · have hc : d*((t-s)/3) ≤ f (s+2*(t-s)/3) - f (s+(t-s)/3) := le_trans (le_of_eq (by ring)) hc
    have h0 : 0 < d*((t-s)/3) := by positivity
    refine (key hc).trans (PoleRisk.two_levels h (w := (t-s)/3) (u := s+2*(t-s)/3) (u' := s) (by linarith)
      (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (fun x h1 => ?_) fun x h1 => ?_)
    · exact hm hy ⟨by linarith [h1.1], by linarith [h1.2]⟩ h1.1.le
    · exact hm ⟨by linarith [h1.1], by linarith [h1.2]⟩ hx h1.2.le
  · have hc : d*((t-s)/3) ≤ f (s+(t-s)/3) - f (s+2*(t-s)/3) := le_trans (le_of_eq (by ring)) hc
    have h0 : 0 < d*((t-s)/3) := by positivity
    refine (key hc).trans (PoleRisk.two_levels h (w := (t-s)/3) (u := s) (u' := s+2*(t-s)/3) (by linarith)
      le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (fun x h1 => ?_) fun x h1 => ?_)
    · exact hm ⟨by linarith [h1.1], by linarith [h1.2]⟩ hx h1.2.le
    · exact hm hy ⟨by linarith [h1.1], by linarith [h1.2]⟩ h1.1.le

/-- **The bias from above.** -/
theorem bias_le (g : Good f K b u v) (h : SDens f) (hus : u ≤ s) (hst : s < t) (htv : t ≤ v) :
    bias f s t ≤ (t-s)*(K*b/(v-u)*(t-s))^2 := by
  have hw := sub_pos.mpr g.lt
  have hm : (s+t)/2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have hs : Ioo s t ⊆ Ioo u v := Ioo_subset_Ioo hus htv
  have hl := sub_pos.mpr hst
  have hb := g.pos
  have hK : 0 < K := by linarith [g.one]
  refine (h.bias_le hst (f ((s+t)/2))).trans ?_
  have e : (t-s)*(K*b/(v-u)*(t-s))^2 = ∫ _ in s..t, (K*b/(v-u)*(t-s))^2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [e]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hst.le (h.sq_int _ _ _) intervalIntegrable_const fun x hx => ?_
  have h1 := (convex_Ioo s t).norm_image_sub_le_of_norm_deriv_le (fun z hz => g.diff z (hs hz)) (C := K*b/(v-u))
    (fun z hz => by rw [Real.norm_eq_abs, le_div_iff₀ hw]; linarith [(g.slope z (hs hz)).2]) hm hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : |x - (s+t)/2| ≤ t-s := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) 2

end Good
end OracleCount.TameRate
