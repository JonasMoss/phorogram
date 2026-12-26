module

public import RegularSecond.Aggregate.TailEnvelope

public import RegularSecond.LineSpline.Main

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

namespace Anchored
open LineSpline
open Spline (menu_ord ord_small)
variable {v : ℝ → ℝ} {C c η : ℝ} {U Ω : Set ℝ} {k : ℕ → ℝ → ℝ → ℝ}


theorem slope_moment (D : LineSpline.Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, Integrable Y (sampleLaw f n) ∧
      (∀ X, ∃ d, Err U (gap4 c n) f v (linePilot (k n) X) d ∧ nrm d ^ 2 ≤ Y X) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ (96*c⁻¹^3 + 96*C*c) * (n:ℝ)^(-(1/4):ℝ) := by
  filter_upwards [gap4_ord hc, eventually_ge_atTop 1] with n ⟨hδ,hδ1,hJ,hJi⟩ hn
  have hC := D.mod.pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have := D.weak.isProbability_sample n
  obtain ⟨p,p1,p2⟩ := exists_proj P hδ D.h1.sq
  let δ := gap4 c n
  have H : Proj U δ f p := ⟨p1,p2⟩
  obtain ⟨hm,hr⟩ := pilot_risk (n := n) D (K n hn) H hδ hn
  let Z := fun X : Fin n → ℝ => ENNReal.ofReal (∫ x, (linePilot (k n) X x - p x)^2)
  have hz : (∫⁻ X, Z X ∂sampleLaw f n) ≠ ⊤ := (hr.trans_lt ENNReal.ofReal_lt_top).ne
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hz
  let Y := fun X => 24/δ^2 * ((Z X).toReal + 4*C*δ^3)
  have hi' := integrable_const (μ := sampleLaw f n) (4*C*δ^3)
  refine ⟨Y,(hi.add hi').const_mul _,fun X => ?_,?_⟩
  · have hg := pilot_spl (K n hn) X
    obtain ⟨d,E,hd⟩ := exists_err D hδ hδ1 hg
    refine ⟨d,E,?_⟩
    rw [nrm, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    apply hd.trans
    rw [H.best D.h1.sq hg]
    unfold Y Z
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [H.err_sq D hδ hδ1]
  · unfold Y
    erw [integral_const_mul, integral_add hi hi', integral_const,
      integral_toReal hm.aemeasurable (ae_lt_top hm hz)]
    simp only [probReal_univ, one_smul]
    have hu := ENNReal.toReal_le_of_le_ofReal (by positivity) hr
    have ht : 0 < δ := hδ
    apply (mul_le_mul_of_nonneg_left (add_le_add hu (le_refl (4*C*δ^3)))
      (by positivity : 0 ≤ 24/δ^2)).trans
    have hi0 : Spline.Ord n (n:ℝ)⁻¹ 1 (-1) := by simp [Spline.Ord,rpow_neg_one]
    have hL := ((Spline.Ord.const (N := n) (K := 96) (by norm_num)).mul hn0
      (hJi.pow hn0 3)).mul hn0 hi0
    have hR := (Spline.Ord.const (N := n) (K := 96*C) (by positivity)).mul hn0 hJ
    have ho := hL.add (by exact_mod_cast hn) hR (c := -(1/4)) (by norm_num) (by norm_num)
    refine le_trans (le_of_eq ?_) (ho.2.trans_eq (by ring))
    unfold δ
    field_simp
    ring

theorem slope_remainder (D : LineSpline.Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (hk : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      ∃ d, Err U (gap4 c n) f v (linePilot (k n) X) d ∧
        ∃ R : ℝ, 1 ≤ R ∧ R^2 * (n:ℝ)^(-(5/6):ℝ) ≤ Y ⟨n,X⟩ ∧
          nrm d ≤ R * (n:ℝ)^(-(1/8)+1/200:ℝ) := by
  have hC := D.mod.pos
  let K := 96*c⁻¹^3 + 96*C*c
  have hk0 : 0 ≤ K := by unfold K; positivity
  obtain ⟨n₀,h0⟩ := eventually_atTop.1 (slope_moment D P hc hk)
  choose! U hu using h0
  let t := fun n : ℕ => (n:ℝ)^(-(1/8)+1/200:ℝ)
  let s := fun n : ℕ => (n:ℝ)^(-(5/6):ℝ)
  let Y := fun d : Draw => if n₀ ≤ d.n then (1 + U d.n d.X / (t d.n)^2)*s d.n else 0
  refine ⟨Y, ⟨?_, 1+K, by positivity, ?_⟩, ?_⟩
  · intro d
    unfold Y
    split
    · next hd =>
        obtain ⟨_,_,hq⟩ := (hu d.n hd).2.1 d.X
        have hU := (sq_nonneg _).trans hq
        unfold s
        positivity
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn hn1
    have := D.weak.isProbability_sample n
    obtain ⟨hi,_,he⟩ := hu n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have ht : 0 < t n := by unfold t; positivity
    have hs : 0 ≤ s n := by unfold s; positivity
    simp only [Y, ite_eq_left hn]
    have hi' := hi.div_const (t n ^ 2)
    refine ⟨((integrable_const (1:ℝ)).add hi').mul_const _, ?_⟩
    erw [integral_mul_const, integral_add (integrable_const _) hi', integral_const,
      integral_div]
    simp only [probReal_univ, one_smul]
    apply mul_le_mul_of_nonneg_right _ hs
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity : 0 < (t n)^2)]
    apply he.trans
    unfold t
    rw [← rpow_mul_natCast hn0.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      (by norm_num)) hk0
  · filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn hn1 X
    obtain ⟨d,E,hD⟩ := (hu n hn).2.1 X
    refine ⟨d,E,?_⟩
    let x := nrm d
    have ht : 0 < t n := by unfold t; positivity
    have hs : 0 ≤ s n := by unfold s; positivity
    have hU : x^2 ≤ U n X := hD
    simp only [Y, ite_eq_left hn]
    refine ⟨max 1 (x/t n), le_max_left _ _, mul_le_mul_of_nonneg_right ?_ hs,
      (div_le_iff₀ ht).mp (le_max_right _ _)⟩
    rcases max_choice (1:ℝ) (x/t n) with h1 | h1
    · rw [h1, one_pow]
      exact le_add_of_nonneg_right (div_nonneg ((sq_nonneg _).trans hU) (sq_nonneg _))
    · rw [h1, div_pow]
      exact (div_le_div_of_nonneg_right hU (sq_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

end Anchored
end OracleCount.RegularSecond.Aggregate
