module

public import RegularSecond.LineFormula.UpperRate
public import RegularSecond.Maxima.LowerRate

/-! # Polynomial lower-tail bound for a finite list of grids in the Gaussian model -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineH1
open Noise LineFormula Upper Formula

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- **Lower bound for a list.** -/
theorem gauss_lower_rate {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) : ∃ ω > (0:ℝ), ω ≤ 1 / 4 ∧ ∃ T > (0:ℝ),
    ∃ K > (0:ℕ), ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ lineCount f' n * √(lineCount f' n) →
    ∀ P : Finset ℝ, (∀ k < K, Cut f n l P (refG f' T n k)) → ∀ S : Finset (ℝ × ℝ),
    (∀ G ∈ S, Win f' n ω G.1 ∧ Cut f n l P G) →
    (∀ G ∈ S, ∀ G' ∈ S, G ≠ G' → T ≤ |1 / G'.1 - 1 / G.1|) →
    lineCount f' n ^ d ≤ S.card → (S.card:ℝ) ≤ lineCount f' n ^ 2 →
    (normalLaw (Finset P)).real {w | ∀ G ∈ S, -gForm (matG f n l P G) 0 w <
      (lev (lineCount f' n) S.card - ε) * lineScale f f' n} ≤ (n:ℝ)^(-α) := by
  set x := min (1 / 2) (ε / 8)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := min_le_left _ _
  have hx2 : x ≤ ε / 8 := min_le_right _ _
  obtain ⟨δ, hδ, N₀, hmax⟩ := maximaLowerRate x ⟨hx0, by linarith⟩
  obtain ⟨ω, hω, hω1, T, hT, K, hK, hmod⟩ := model hΩ hf (show 0 < min (δ / 3) 1 by positivity)
    (min_le_right _ _)
  obtain ⟨α, hα, hcom⟩ := common_rate hΩ hf T hK (half_pos hε)
  let y := x ^ 2 / 720
  have hy : 0 < y := by unfold y; positivity
  let z := min α (d * y / 4)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨ω, hω, hω1, T, hT, K, hK, z / 2, half_pos hz, ?_⟩
  set q := 1 + √(∫ t, f' t ^ 2)
  have hpow := (tendsto_rpow_atTop hd).comp (count_tendsto hΩ hf)
  filter_upwards [hmod, scale_facts hΩ hf 6, op_small hΩ hf (2 * q) 2 (by positivity) (by norm_num)
    (show 0 < δ / 2 by positivity), hpow.eventually_ge_atTop (max 1 N₀),
    hcom, count_power hΩ hf (mul_pos hd hy), absorb_power 9 hz]
    with n h1 ⟨hn, hb1, _, hlb, hγ⟩ h5 h6 h7 hpowN habs l hl hl2 P hP S hS hdist hSc hcard
  obtain ⟨hvC, hm⟩ := h1 l hl hl2 P hP
  have h8 := h7 l P hP hvC
  have hV := varV_pos hΩ hf hn
  simp only [Function.comp] at h6
  set b := lineCount f' n
  set γ := lineScale f f' n
  set V := varV f f' n
  have hN := h6.trans hSc
  have hN1 := (le_max_left _ _).trans hN
  have hδ' : min (δ / 3) 1 * V ≤ δ / 3 * V := by gcongr; exact min_le_left _ _
  have hσ : 0 < √(V / 3) := sqrt_pos.mpr (by positivity)
  have hσ2 : √(V / 3) ^ 2 = V / 3 := sq_sqrt (by positivity)
  have ops (G : ℝ × ℝ) (hG : G ∈ S) := model_op hΩ hf hn (l := l) (T := T) hK hP (hS G hG).2
  set t := (√(V / 3))⁻¹
  have ht : 0 < t := inv_pos.mpr hσ
  have ht2 : t * t = 3 / V := by simp only [t]; rw [← mul_inv, ← pow_two, hσ2, inv_div]
  let D (G : ℝ × ℝ) := matG f n l P G - comG f f' T K n l P
  have key := hmax (Finset P) {G // G ∈ S} (fun G => t • -D G) (fun _ => t • 0)
    (t * (2 * (q / n))) (by rw [Fintype.card_coe]; exact (le_max_right _ _).trans hN)
    (fun G => by rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_neg, (ops G G.2).1])
    (fun G => by
      have := Maxima.opBound_smul (opBound_neg (ops G G.2).2.2.1) t
      rwa [abs_of_pos ht] at this)
    (by
      rw [Fintype.card_coe]
      have e1 : √V ≤ 2 * √(V / 3) := by
        rw [show V = 3 * (V / 3) by ring, sqrt_mul (by norm_num)]
        have : √3 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [show 3 * (V / 3) / 3 = V / 3 by ring]; gcongr
      calc _ ≤ t * (2 * q / n * gLevel (b ^ (2:ℝ))) := by
            rw [mul_assoc, ← mul_div_assoc]
            have : gLevel (S.card : ℝ) ≤ gLevel (b ^ (2:ℝ)) := by
              rw [rpow_two]; exact sqrt_le_sqrt (by gcongr)
            gcongr
        _ ≤ t * (δ / 2 * √V) := by gcongr
        _ ≤ t * (δ / 2 * (2 * √(V / 3))) := by gcongr
        _ = δ := by simp only [t]; field_simp)
    (fun G => by
      rw [gVar, Maxima.gCov_smul, ht2]
      change |3 / V * gVar (-D G) 0 - 1| ≤ δ
      rw [gVar_neg]
      have := (hm G (hS G G.2).1 (hS G G.2).2).1.trans hδ'
      rw [show 3 / V * gVar (D G) 0 - 1 = 3 / V * (gVar (D G) 0 - V / 3) by field_simp, abs_mul,
        abs_of_pos (by positivity)]
      calc _ ≤ 3 / V * (δ / 3 * V) := by gcongr
        _ = δ := by field_simp)
    (fun G G' hGG => by
      rw [Maxima.gCov_smul, ht2]
      have hne : (G : ℝ × ℝ) ≠ G' := fun h => hGG (Subtype.ext h)
      have := ((hm G (hS G G.2).1 (hS G G.2).2).2 G' (hS G' G'.2).1 (hS G' G'.2).2
        (hdist G G.2 G' G'.2 hne)).trans hδ'
      have e : gCov (-D G) 0 (-D G') 0 = gCov (D G) 0 (D G') 0 := by
        simpa using Maxima.gCov_smul (-1) (-1) (D G) (D G') 0 0
      rw [e]
      calc _ ≤ 3 / V * (δ / 3 * V) := by gcongr; exact (le_abs_self _).trans this
        _ = δ := by field_simp)
  have htotal : (n:ℝ)^(-α) + 8 * (Fintype.card {G // G ∈ S} : ℝ)^(-y) ≤
      (n:ℝ)^(-(z / 2)) := by
    rw [Fintype.card_coe]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hz1 : (n:ℝ)^(-α) ≤ (n:ℝ)^(-z) :=
      rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
    have hb : 0 < b := by linarith
    have hz2 : (S.card:ℝ)^(-y) ≤ (n:ℝ)^(-z) := by
      calc _ ≤ (b ^ d) ^ (-y) := rpow_le_rpow_of_nonpos (by positivity) hSc (neg_nonpos.mpr hy.le)
           _ = b ^ (-(d * y)) := by rw [← rpow_mul hb.le, mul_neg]
           _ ≤ (n:ℝ)^(-(d * y / 4)) := hpowN
           _ ≤ _ := rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))
    exact le_trans (by linarith) habs
  refine (measureReal_mono (s₂ := {w | ε / 2 * γ ≤ |gForm (comG f f' T K n l P) 0 w|} ∪
    {w | ∀ G : {G // G ∈ S}, gForm (t • -D G) (t • 0) w < (1 - x) * gLevel (Fintype.card S)})
    fun w hw => ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add h8 key).trans htotal))
  by_cases hC : ε / 2 * γ ≤ |gForm (comG f f' T K n l P) 0 w|
  · exact .inl hC
  refine .inr fun G => ?_
  have hC := (abs_lt.mp (not_le.mp hC)).2
  have h9 := hw G G.2
  rw [form_split (f' := f') T K] at h9
  rw [Maxima.gForm_smul, gForm_neg, Fintype.card_coe, inv_mul_lt_iff₀ hσ,
    show √(V / 3) * ((1 - x) * gLevel S.card) = (1 - x) * (√(V / 3) * gLevel S.card) by ring,
    lev_scale hΩ hf hn hb1 hN1, ← mul_assoc]
  refine lt_of_lt_of_le (b := (lev b S.card - ε / 2) * γ) (by simp only [D]; linarith) ?_
  gcongr
  have k2 : lev b S.card ≤ 2 := lev_two hb1 (by linarith) hcard
  have := lev_nonneg b S.card
  nlinarith

end OracleCount.RegularSecond.LineH1
