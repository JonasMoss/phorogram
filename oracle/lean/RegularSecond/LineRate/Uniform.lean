module
public import RegularSecond.LineRate.Margins

/-! # A uniform gap bound for the local search -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}

theorem tie_mono_width {D : Set (ℝ × ℝ)} {s t ε : ℝ} (hst : s ≤ t) :
    TieP f n D s ε ⊆ TieP f n D t ε := by
  rintro X ⟨P,hP,Q,hQ,hD,h1,h2⟩
  exact ⟨P,hP,Q,hQ,hD,fun R hR => (h1 R hR).trans (by gcongr),
    fun R hR => (h2 R hR).trans (by gcongr)⟩

/-- The sufficiently-large-n condition is independent of η, ε, and D. -/
theorem uniform_near_tie (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∃ K > (0:ℝ), ∃ κ > (0:ℝ), κ ≤ 1 / 2 ∧ ∀ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ η > (0:ℝ), ∀ ε ∈ Icc ((n:ℝ)^(-(1/8):ℝ)) (1/2),
      ∀ D : Set (ℝ × ℝ), D.Countable →
      (∀ P ∈ D, |P.1 - lineCount f' n| ≤ κ * lineCount f' n ∧ P.2 ∈ Ico (0:ℝ) 1) →
      sampleLaw f n (TieP f n D (2 * (η * gapScale f' n)) (ε/2)) ≤
        ENNReal.ofReal (K * (η / ε) + τ) := by
  obtain ⟨j, _, hp, hg⟩ := exists_unit hΩ hf
  obtain ⟨F, hF1, hF⟩ := hg.bounded
  obtain ⟨Cc, cc, hCc, hcc, hK⟩ := couple hg
  obtain ⟨θ₀, hθ₀, c, hc, C, hC, κ, hκ0, hκ, m₁, _, hV⟩ := var_pair hg j
  let Ff := 1 + √(∫ t, f' t ^ 2)
  let A := (3 * (cellB c C / 2 + 3) ^ 2 + 1) * (8 * exp 8 / (min 1 c / 8) * (24 * θ₀ / pj f j))
  have hmin : 0 < min 1 c := by positivity
  have hB0 : 0 < cellB c C := by unfold cellB; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨4*A,by positivity,κ/2,by positivity,by linarith,fun τ hτ => ?_⟩
  let w := 2 * (|(j:ℝ)| + 2) + 2
  let t := τ/(4*A)
  have ht : 0 < t := by unfold t; positivity
  let T : Set ℝ := {6, 4 / κ, 32, 2 * F, 20, 16 * Cc, 4 * F * w * (w + 2),
    2 * F * (w + 2), w + 2, 24 * (2 * w + 1), 32 * Ff * (4 * Ff + 2), 2 / pj f j}
  obtain ⟨L,hL⟩ := (show T.Finite by unfold T; exact Set.toFinite _).bddAbove
  let X := max 1 (max L (max (2*cellB c C + 1) (max (((44+14*w)/t)^2)
    (max (76800*C / min 1 c) ((11+8*Cc/cc) / (τ/2))))))
  have hX : 1 ≤ X ∧ L ≤ X ∧ 2*cellB c C + 1 ≤ X ∧ ((44+14*w)/t)^2 ≤ X ∧
      76800*C / min 1 c ≤ X ∧ (11+8*Cc/cc) / (τ/2) ≤ X := by
    simpa only [X,max_le_iff] using (le_refl X)
  obtain ⟨hX1,hX2,hX3,hX4,hX5,hX6⟩ := hX
  filter_upwards [big_ev hΩ hf hX1,(hf.count_tendsto hΩ).eventually_ge_atTop m₁]
    with n ⟨x,hb⟩ hm η hη ε hε D hDc hD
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
  · have h1 : (11+8*Cc/cc) / x ≤ τ/2 := by
      rw [div_le_iff₀ (half_pos hτ)] at hX6
      rw [div_le_iff₀ hb.x0,mul_comm (τ/2)]
      exact hX6.trans (mul_le_mul_of_nonneg_right hb.large (half_pos hτ).le)
    have h2 : (3 * (cellB c C / 2 + 3) ^ 2 + 1) * (8 * exp 8 /
        (min 1 c * (ε/2/4) / 2) * (24 * θ₀ * (2*η+t*ε) / pj f j)) =
        4*A * (η/ε) + 2*A*t := by unfold A; field_simp; ring
    have h3 : 2*A*t = τ/2 := by unfold t; field_simp; ring
    rw [h2,h3]
    linarith

end OracleCount.RegularSecond.LineGap
