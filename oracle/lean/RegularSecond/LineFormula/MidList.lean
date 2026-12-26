module

public import RegularSecond.LineFormula.Reps

/-! # The noise over a bounded region, for a list of grids with any origins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineFormula
open Upper

theorem measurable_near (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (R : ℕ) (P : Finset ℝ) (G : ℝ × ℝ) :
    Measurable fun z : P → ℝ => (nearFam f n l R G).stat (dlaw f) n ((nearFam f n l R G).inc z) := by
  unfold Fam.stat Fam.inc
  refine Finset.measurable_sum _ fun j _ => (((?_ : Measurable _).pow_const 2).sub_const _).const_mul _
  fun_prop

end LineFormula

namespace LineH1
open LineFormula Upper Noise Maxima Formula LineGap
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- **The noise over a region.** -/
theorem mid_list {ε : ℝ} (hε : 0 < ε) : ∃ ω > (0:ℝ), ω ≤ 1 / 4 ∧ ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R →
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (S.card : ℝ) ≤ 6 * lineCount f' n → ∀ 𝒜 : Set (ℝ × ℝ),
    (∀ G ∈ 𝒜, Win f' n ω G.1 ∧ 0 ≤ G.2 ∧ G.2 < G.1 ∧ ∃ m ∈ S, (m:ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < m + 1) →
    sampleLaw f n {X | ∃ G ∈ 𝒜, (lev (lineCount f' n) S.card + ε) * lineScale f f' n <
      ∑ i ∈ mid R, ∫ x in piece i, dens f G.1 G.2 X x} ≤ ENNReal.ofReal ε := by
  classical
  have hw := weak hΩ hf
  have hF := le_bound hΩ hf
  set F := 1 + √(∫ t, f' t ^ 2)
  have hF0 : 0 < F := by positivity
  obtain ⟨C, c, hC, hc, hkmt⟩ := LineFormula.couple
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨ω, hω, hω1, T, hT, K, hK, η, hη, R₂, hR₂, R₁, hgauss⟩ :=
    node_gauss hΩ hf hε8 (show (0:ℝ) < 52 by norm_num)
  obtain ⟨B, hB, hlist⟩ := exists_list hη hR₂
  obtain ⟨C₀, hC₀, hcube⟩ := cube_le hΩ hf
  refine ⟨ω, hω, hω1, R₁, fun R hR => ?_⟩
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  filter_upwards [hgauss R hR, det_node hΩ hf R hε8,
    near_stable hΩ hf (show (0:ℝ) < 1 / 4 by norm_num) hε8 (show 0 ≤ C + 1 / c by positivity) R,
    scale_facts hΩ hf (max (max (6 * (B * B)) C₀) (log (B * B) / (3 / 4 * (ε / 8) ^ 2))), log_le hΩ hf,
    eventually_ge_atTop ⌈C / (ε / 8)⌉₊, eventually_ge_atTop ⌈2 * F / (ε / 8)⌉₊,
    eventually_ge_atTop ⌈1 + 2 * (R + 2 : ℝ)⌉₊, eventually_ge_atTop 4]
    with n h1 h2 h3 ⟨hn, hb1, hb, hl, hγ⟩ hlog n1 n2 n3 n4 S hS 𝒜 h𝒜
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have hprob := hw.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcu := hcube n
  have hb6 := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbC := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hl := (le_max_right _ _).trans hl
  rw [div_le_iff₀ (by positivity)] at hl
  have n1 := Nat.ceil_le.mp n1; have n2 := Nat.ceil_le.mp n2; have n3 := Nat.ceil_le.mp n3
  rw [div_le_iff₀ hε8] at n1 n2
  set b := lineCount f' n with hbd
  have hb0 : 0 < b := by linarith
  have hb2 : 2 ≤ b := by nlinarith
  have hbn : b * b ≤ n := by
    have : C₀ * (b * b) ≤ C₀ * n := by
      rw [← hcu]
      calc C₀ * (b * b) ≤ b * (b * b) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hC₀
  set l := b ^ (1 + 1 / 4 : ℝ) with hld
  have hl0 : 0 < l := by positivity
  have hl1 : b ≤ l := by
    calc b = b ^ (1:ℝ) := (rpow_one b).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hb1.le (by norm_num)
  have hlu : l ≤ b * √b := by
    rw [hld, rpow_add hb0, rpow_one, sqrt_eq_rpow]
    gcongr
    · exact hb1.le
    · norm_num
  set γ := lineScale f f' n
  -- the grids
  have nm {G : ℝ × ℝ} (hG : G ∈ 𝒜) : Norm b G := by
    obtain ⟨⟨g1, g2⟩, g3, g4, _⟩ := h𝒜 G hG
    have w1 : ω * b ≤ 1 / 4 * b := by gcongr
    have w2 := abs_le.mp (g2.trans w1)
    exact ⟨g1, g3, g4, by linarith [w2.2], by linarith [w2.1]⟩
  obtain ⟨𝒩, N1, N2, N3⟩ := exists_nodes (n := n) n4 (M := 2 * b * (R + 2)) (by positivity) (by
    have : b ≤ n := by nlinarith
    calc 1 + 2 * b * (R + 2) ≤ b * (1 + 2 * (R + 2)) := by linarith
      _ ≤ n * n := by gcongr
      _ = _ := by ring) 𝒜 (fun G hG => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := nm hG
    have : 1 ≤ 1 / G.1 := by linarith
    rw [le_div_iff₀ g1, one_mul] at this
    exact ⟨g1, this, g2, g3⟩)
  obtain ⟨𝒮, S1, S2, S3⟩ := hlist 𝒜 S (fun G hG => by
    obtain ⟨⟨g1, _⟩, g3, g4, g5⟩ := h𝒜 G hG
    exact ⟨g1, g3, g4, g5⟩)
  have S2 : (𝒮.card : ℝ) ≤ S.card * (B * B) := by exact_mod_cast S2
  obtain ⟨P, hP⟩ := exists_cut f n l (𝒩 ∪ 𝒮 ∪ (Finset.range K).image fun k => refG f' T n k) (by
    intro G hG
    rcases Finset.mem_union.mp hG with hG | hG
    · rcases Finset.mem_union.mp hG with hG | hG
      · exact (nm (N1 G hG)).1
      · exact (nm (S1 G hG)).1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hG
      simp only [refG]; rw [← hbd]; positivity)
  have cN : ∀ G ∈ 𝒩, Cut f n l P G := fun G hG =>
    hP G (Finset.mem_union_left _ (Finset.mem_union_left _ hG))
  have cS : ∀ G ∈ 𝒮, Cut f n l P G := fun G hG =>
    hP G (Finset.mem_union_left _ (Finset.mem_union_right _ hG))
  have cR : ∀ k < K, Cut f n l P (refG f' T n k) := fun k hk =>
    hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))
  have hnb : (n:ℝ) ≤ b ^ 4 := by
    rw [← log_le_log_iff hn' (by positivity), log_pow]; push_cast; exact hlog
  set L := lev b S.card
  have hL : 0 ≤ L := lev_nonneg _ _
  have hlev : lev b 𝒮.card ≤ L + ε / 8 := by
    refine lev_add (log_pos hb1) hε8.le (log_natCast_nonneg _) ?_
    rcases Nat.eq_zero_or_pos 𝒮.card with h | h
    · rw [h, Nat.cast_zero, log_zero]
      have := log_natCast_nonneg S.card; have := log_pos hb1
      positivity
    · have h' : (0:ℝ) < 𝒮.card := by exact_mod_cast h
      have hS0 : (0:ℝ) < S.card := pos_of_mul_pos_left (h'.trans_le S2) (by positivity)
      calc _ ≤ log (S.card * (B * B)) := log_le_log h' S2
        _ = log S.card + log (B * B) := log_mul (by positivity) (by positivity)
        _ ≤ _ := by linarith
  have hg := h1 l hl0 hlu P cR 𝒩 𝒮 (fun G hG => ⟨(h𝒜 G (N1 G hG)).1, cN G hG⟩)
    (fun G hG => ⟨(h𝒜 G (S1 G hG)).1, cS G hG⟩)
    (S2.trans (by
      calc _ ≤ 6 * b * (B * B) := by gcongr
        _ = b * (6 * (B * B)) := by ring
        _ ≤ b * b := by gcongr
        _ = _ := by ring))
    (N2.trans (by
      calc _ ≤ (b ^ 4) ^ 13 := by gcongr
        _ = b ^ (52:ℝ) := by rw [← pow_mul]; exact_mod_cast rfl))
    (fun G hG => S3 G (N1 G hG))
  -- the coupling
  let E (r : ℝ) : Set (P → ℝ) := {z | ∃ G ∈ 𝒩, (L + r) * γ <
    -(nearFam f n l R G).stat (dlaw f) n ((nearFam f n l R G).inc z)}
  have ms (r : ℝ) : MeasurableSet (E r) := by
    have : E r = ⋃ G ∈ 𝒩, {z | (L + r) * γ <
        -(nearFam f n l R G).stat (dlaw f) n ((nearFam f n l R G).inc z)} := by ext z; simp [E]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun G _ =>
      measurableSet_lt measurable_const (measurable_near f n l R P G).neg
  have key := hkmt (dlaw f) P hn (log n / c) (by have := log_natCast_nonneg n; positivity)
    (E (7 * ε / 8)) (E (6 * ε / 8)) (ms _) (ms _) (by
    rintro z ⟨G, hG, hz⟩ H hH
    obtain ⟨_, _, _, g4, g5⟩ := nm (N1 G hG)
    have h5 := h3 P G g4 g5 (cN G hG) z H (fun s => (hH s).trans_eq (by ring))
    refine ⟨G, hG, ?_⟩
    have h6 := hz.trans_le h5
    have h7 : (L + 7 * ε / 8) * γ - ε / 8 * γ = (L + 6 * ε / 8) * γ := by ring
    have h8 : (L + 6 * ε / 8) * γ < max (-(nearFam f n l R G).stat (dlaw f) n
      ((nearFam f n l R G).inc H)) 0 := by linarith
    exact (lt_max_iff.mp h8).resolve_right (not_lt.mpr (by positivity)))
  have e1 : ENNReal.ofReal (C * exp (-c * (log n / c))) ≤ ENNReal.ofReal (ε / 8) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -c * (log n / c) = -log n by field_simp, exp_neg, exp_log hn', ← div_eq_mul_inv]
    rw [div_le_iff₀ hn']; linarith
  have e2 : normalLaw (Finset P) (gcd' (dlaw f) P n ⁻¹' E (6 * ε / 8)) ≤ ENNReal.ofReal (ε / 8) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans hg)
    rintro w ⟨G, hG, h⟩
    refine ⟨G, hG, ?_⟩
    rw [Fam.gForm_gA (dlaw f) n (cN G hG).near w]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hγ.le) h
  have e3 : sampleLaw f n {X | ¬ Apart (1 / (n:ℝ) ^ 4) X} ≤ ENNReal.ofReal (ε / 8) := by
    refine (not_apart_le hp hF hF0.le _).trans (ENNReal.ofReal_le_ofReal ?_)
    calc (n:ℝ) ^ 2 * (2 * F * (1 / (n:ℝ) ^ 4)) = 2 * F / n / n := by field_simp
      _ ≤ 2 * F / n := div_le_self (by positivity) (by exact_mod_cast hn)
      _ ≤ _ := by rw [div_le_iff₀ hn']; linarith
  have hsub : {X : Fin n → ℝ | ∃ G ∈ 𝒜, (L + ε) * γ < ∑ i ∈ mid R, ∫ x in piece i, dens f G.1 G.2 X x} ⊆
      {X | ¬ Apart (1 / (n:ℝ) ^ 4) X} ∪ {X | ecd (dlaw f) P X ∈ E (7 * ε / 8)} := by
    rintro X ⟨G, hG, hX⟩
    by_cases hA : Apart (1 / (n:ℝ) ^ 4) X
    · right
      obtain ⟨G', hG', hM⟩ := N3 G hG
      have h5 := h2 l hl1 hlu G G' (nm hG) (nm (N1 G' hG')) hM P (cN G' hG') X hA
      refine ⟨G', hG', ?_⟩
      have h7 : (L + ε) * γ - ε / 8 * γ = (L + 7 * ε / 8) * γ := by ring
      have h8 : (L + 7 * ε / 8) * γ < max (-(nearFam f n l R G').stat (dlaw f) n
        ((nearFam f n l R G').inc (ecd (dlaw f) P X))) 0 := by linarith
      exact (lt_max_iff.mp h8).resolve_right (not_lt.mpr (by positivity))
    · exact .inl hA
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add e3
    (key.trans (add_le_add e1 e2))).trans ?_))
  rw [← ENNReal.ofReal_add hε8.le hε8.le, ← ENNReal.ofReal_add hε8.le (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end LineH1
end OracleCount.RegularSecond
