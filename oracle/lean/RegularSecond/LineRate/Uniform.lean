module
public import RegularSecond.LineRate.Margins
public import RegularSecond.Select.Menu

/-! # A uniform gap bound for the local search -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}

/-- A polynomially growing budget for the constants in the coupling. -/
theorem line_big_moving (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ,
      Big ((n:ℝ) ^ (1/200:ℝ)) x n (log n) (lineCount f' n) := by
  filter_upwards [big_ev hΩ hf (le_refl 1),
    eventually_log_le 1 (by norm_num : (0:ℝ) < 1/200) one_pos,
    eventually_ge_atTop 1] with n ⟨x,h⟩ hl hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi := one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/200)
  have he : (n:ℝ) ^ (1/200:ℝ) * n ^ (1/200:ℝ) = x := by
    rw [← rpow_add h.n0, h.pow, ← rpow_natCast_mul h.x0.le]
    norm_num
  rw [rpow_one,one_mul] at hl
  exact ⟨x,hi,(le_mul_of_one_le_right (by positivity) hi).trans_eq he,
    h.pow,h.log1,(mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq he,h.low,h.high⟩

theorem tie_mono_width {D : Set (ℝ × ℝ)} {s t ε : ℝ} (hst : s ≤ t) :
    TieP f n D s ε ⊆ TieP f n D t ε := by
  rintro X ⟨P,hP,Q,hQ,hD,h1,h2⟩
  exact ⟨P,hP,Q,hQ,hD,fun R hR => (h1 R hR).trans (by gcongr),
    fun R hR => (h2 R hR).trans (by gcongr)⟩

/-- The sufficiently-large-n condition is independent of η, ε, and D. -/
theorem uniform_near_tie (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∃ K > (0:ℝ), ∃ κ > (0:ℝ), κ ≤ 1 / 2 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ η > (0:ℝ), ∀ ε ∈ Icc ((n:ℝ)^(-(1/8):ℝ)) (1/2),
      ∀ D : Set (ℝ × ℝ), D.Countable →
      (∀ P ∈ D, |P.1 - lineCount f' n| ≤ κ * lineCount f' n ∧ P.2 ∈ Ico (0:ℝ) 1) →
      sampleLaw f n (TieP f n D (2 * (η * gapScale f' n)) (ε/2)) ≤
        ENNReal.ofReal (K * (η / ε + (n:ℝ)^(-(1/400):ℝ))) := by
  obtain ⟨j, _, hp, hg⟩ := exists_unit hΩ hf
  obtain ⟨F, hF1, hF⟩ := hg.bounded
  obtain ⟨Cc, cc, hCc, hcc, hK⟩ := couple hg
  obtain ⟨θ₀, hθ₀, c, hc, C, hC, κ, hκ0, hκ, m₁, _, hV⟩ := var_pair hg j
  let Ff := 1 + √(∫ t, f' t ^ 2)
  let A := (3 * (cellB c C / 2 + 3) ^ 2 + 1) * (8 * exp 8 / (min 1 c / 8) * (24 * θ₀ / pj f j))
  have hmin : 0 < min 1 c := by positivity
  have hB0 : 0 < cellB c C := by unfold cellB; positivity
  have hA : 0 < A := by unfold A; positivity
  let w := 2 * (|(j:ℝ)| + 2) + 2
  let W := 44 + 14*w
  let B := 11 + 8*Cc/cc
  have hW : 0 < W := by unfold W w; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨4*A + (2*A*W+B),by positivity,κ/2,by positivity,by linarith,?_⟩
  let T : Set ℝ := {6, 4 / κ, 32, 2 * F, 20, 16 * Cc, 4 * F * w * (w + 2),
    2 * F * (w + 2), w + 2, 24 * (2 * w + 1), 32 * Ff * (4 * Ff + 2), 2 / pj f j}
  obtain ⟨L,hL⟩ := (show T.Finite by unfold T; exact Set.toFinite _).bddAbove
  filter_upwards [line_big_moving hΩ hf,(hf.count_tendsto hΩ).eventually_ge_atTop m₁,
    (tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/200)).eventually_ge_atTop
      (max L (max (2*cellB c C + 1) (76800*C / min 1 c)))]
    with n ⟨x,hb⟩ hm hX η hη ε hε D hDc hD
  obtain ⟨hX2,hX3,hX5⟩ := (by simpa only [max_le_iff] using hX :
    L ≤ (n:ℝ)^(1/200:ℝ) ∧ 2*cellB c C + 1 ≤ (n:ℝ)^(1/200:ℝ) ∧
      76800*C / min 1 c ≤ (n:ℝ)^(1/200:ℝ))
  let u := (n:ℝ)^(1/400:ℝ)
  have hn0 := hb.n0
  have hu : 0 < u := by unfold u; positivity
  have hu2 : u^2 = (n:ℝ)^(1/200:ℝ) := by
    unfold u
    rw [sq,← rpow_add hn0]
    norm_num
  let t := W / u
  have ht : 0 < t := by unfold t; positivity
  have hX4 : ((44+14*w)/t)^2 ≤ (n:ℝ)^(1/200:ℝ) := by
    change (W/(W/u))^2 ≤ _
    rw [← hu2]
    exact le_of_eq (by field_simp)
  have he : 0 < ε := lt_of_lt_of_le (by have := hb.n0; positivity) hε.1
  have hsc : 0 ≤ gapScale f' n := by unfold gapScale; positivity
  have hη' : 0 < 2*η + t*ε := by positivity
  have hp' := hb.cluster_dist hε.1 hc hC hX5
  have hn := near_tie_at (line_weak hΩ hf) (LineH1.le_bound hΩ hf) (by positivity) hp hg hF
    (by linarith) hK hCc hcc (fun M h1 h2 => hV _ hm M h1 h2) hθ₀ hC hc hκ hκ0 hη'
    (half_pos he) (by linarith [hε.2]) (w := w) rfl (fun y hy => (hL hy).trans hX2)
    (hb.cell_dist hε.1 hB0.le hX3) (hb.tie_dist hε.1 hη ht (by unfold w; positivity) hX4)
    hp'.1 hp'.2 hb hDc (fun P hP => ⟨by have := (hD P hP).1; linarith, (hD P hP).2⟩)
  refine (measure_mono (tie_mono_width ?_)).trans (hn.trans (ENNReal.ofReal_le_ofReal ?_))
  · change _ ≤ (2*η + t*ε)*gapScale f' n
    rw [← mul_assoc]
    gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 : B / x ≤ B / u := by
      have hu1 : 1 ≤ u := by nlinarith [hb.one.trans hu2.ge]
      have hux : u ≤ x := (le_self_pow₀ hu1 two_ne_zero).trans (hu2.le.trans hb.large)
      exact div_le_div_of_nonneg_left hB.le hu hux
    have h2 : (3 * (cellB c C / 2 + 3) ^ 2 + 1) * (8 * exp 8 /
        (min 1 c * (ε/2/4) / 2) * (24 * θ₀ * (2*η+t*ε) / pj f j)) =
        4*A * (η/ε) + 2*A*t := by unfold A; field_simp; ring
    rw [h2,rpow_neg hn0.le,add_comm ((11+8*Cc/cc) / x)]
    calc _ ≤ 4*A*(η/ε) + 2*A*t + B/u := add_le_add le_rfl h1
      _ = 4*A*(η/ε) + (2*A*W+B)*u⁻¹ := by unfold t; ring
      _ ≤ (4*A+(2*A*W+B)) * (η/ε+u⁻¹) := by
        rw [mul_add (4*A+(2*A*W+B))]
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity)) (by positivity)
        · exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (by positivity)

end OracleCount.RegularSecond.LineGap
