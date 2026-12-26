module

public import RegularSecond.LineGap.NearTie
public import RegularSecond.LineGap.Localize
public import RegularSecond.Shared.BestLoss

/-! # Near ties are neighbours -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineGap

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}

/-- The normal form is continuous for the distance of grids. -/
theorem nrm_close {G : ℝ × ℝ} (hG : 0 < G.1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H in 𝓝 G, dist2 (nrm H) (nrm G) < δ := by
  have c1 : ContinuousAt (fun H : ℝ × ℝ => |1 / G.1 - 1 / H.1| + |G.2 / G.1 - H.2 / H.1|) G := by
    have : G.1 ≠ 0 := hG.ne'
    fun_prop (disch := assumption)
  have h1 : Tendsto (fun H : ℝ × ℝ => |1 / G.1 - 1 / H.1| + |G.2 / G.1 - H.2 / H.1|) (𝓝 G) (𝓝 0) := by
    simpa using c1.tendsto
  filter_upwards [h1.eventually (gt_mem_nhds hδ)] with H hH
  refine lt_of_le_of_lt ?_ hH
  have e : (nrm G).2 - (nrm H).2 = (G.2 / G.1 - H.2 / H.1) +
      ((⌊H.2 / H.1⌋ - ⌊G.2 / G.1⌋ : ℤ) : ℝ) := by simp only [nrm, Int.fract]; push_cast; ring
  rw [dist2, e, nd_add_int]
  exact add_le_add le_rfl (nd_le_abs _)

theorem closure_approx (hf : WeakDensity f) {D : Set (ℝ × ℝ)} {X : Fin n → ℝ} {G : ℝ × ℝ}
    (hG : 0 < G.1) (h : ∃ U : Set (ℝ × ℝ), G ∈ closure (D ∩ U) ∧
      ∀ H ∈ U, ∀ i, bin H.1 H.2 (X i) = bin G.1 G.2 (X i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H ∈ D, loss f H.1 H.2 X ≤ loss f G.1 G.2 X + δ ∧ dist2 (nrm H) (nrm G) ≤ δ := by
  obtain ⟨U, hU, hb⟩ := h
  have hne : (𝓝[D ∩ U] G).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hU
  have h1 := tendsto_loss_weak (X := X) hf (nhdsWithin_le_nhds (s := D ∩ U)) hG fun i =>
    eventually_nhdsWithin_of_forall fun H hH => hb H hH.2 i
  have h2 : ∀ᶠ H in 𝓝[D ∩ U] G, loss f H.1 H.2 X < loss f G.1 G.2 X + δ :=
    h1.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  have h3 : ∀ᶠ H in 𝓝[D ∩ U] G, dist2 (nrm H) (nrm G) < δ :=
    nhdsWithin_le_nhds (nrm_close hG hδ)
  obtain ⟨H, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  exact ⟨H, h6.1, h4.le, h5.le⟩

/-- A countable part of the family that is as good as the family, for almost every sample. -/
theorem countable_part (hf : WeakDensity f) (h𝒢 : 𝒢 ∈ lineFamilies Ω) : ∃ D : Set (ℝ × ℝ),
    D.Countable ∧ D ⊆ 𝒢 ∧ ∀ n : ℕ, ∀ᵐ X ∂sampleLaw f n, ∀ G ∈ 𝒢, ∀ δ > (0:ℝ),
      ∃ H ∈ D, loss f H.1 H.2 X ≤ loss f G.1 G.2 X + δ ∧ dist2 (nrm H) (nrm G) ≤ δ := by
  rcases h𝒢 with ⟨rfl, _⟩ | rfl | rfl
  · refine ⟨range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) ∩ freeGrids,
      (countable_range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))).mono inter_subset_left,
      inter_subset_right, fun n => .of_forall fun X G hG δ hδ => ?_⟩
    exact closure_approx hf hG (free_closure X hG) hδ
  · refine ⟨range (fun q : ℚ => ((q:ℝ), (0:ℝ))) ∩ fixedGrids,
      (countable_range (fun q : ℚ => ((q:ℝ), (0:ℝ)))).mono inter_subset_left,
      inter_subset_right, fun n => ?_⟩
    filter_upwards [ae_generic_weak hf n] with X hX G hG δ hδ
    exact closure_approx hf hG.1 (fixed_closure hX hG) hδ
  · refine ⟨integerGrids, ?_, subset_rfl, fun n => .of_forall fun X G hG δ hδ =>
      ⟨G, hG, by linarith, ?_⟩⟩
    · refine (countable_range fun m : ℕ => ((1 / (m:ℝ), 0) : ℝ × ℝ)).mono ?_
      rintro G ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
    · have : dist2 (nrm G) (nrm G) = 0 := by simp [dist2, nd]
      rw [this]; exact hδ.le

theorem gapScale_eq (f' : ℝ → ℝ) (n : ℕ) :
    √(lineCount f' n) / (n * √(log n)) = gapScale f' n := rfl

/-- Near ties at one n, split into far grids and grids near m₀. -/
theorem tie_split_of (hpos : ∀ G ∈ 𝒢, 0 < G.1) {D : Set (ℝ × ℝ)} (hD : D ⊆ 𝒢)
    (hn : ∀ᵐ X ∂sampleLaw f n, ∀ G ∈ 𝒢, ∀ δ > (0:ℝ),
      ∃ H ∈ D, loss f H.1 H.2 X ≤ loss f G.1 G.2 X + δ ∧ dist2 (nrm H) (nrm G) ≤ δ)
    {θ ε κ m c : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hc : 2 * θ ≤ c) :
    sampleLaw f n {X | ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ε ≤ gridDist G G' ∧
      loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + θ ∧ loss f G'.1 G'.2 X ≤ bestLoss 𝒢 f X + θ} ≤
    sampleLaw f n {X | ∃ G ∈ 𝒢, κ * m < |1 / G.1 - m| ∧ loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + c} +
      sampleLaw f n (TieP f n (nrm '' {H | H ∈ D ∧ |1 / H.1 - m| ≤ κ * m}) (2 * θ) (ε / 2)) := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hn] with X hX
  rintro ⟨G, hG, G', hG', hd, h1, h2⟩
  have hδ : 0 < min θ (ε / 4) := by positivity
  obtain ⟨H, hH, a1, a2⟩ := hX G hG _ hδ
  obtain ⟨H', hH', b1, b2⟩ := hX G' hG' _ hδ
  have t1 : min θ (ε / 4) ≤ θ := min_le_left _ _
  have t2 : min θ (ε / 4) ≤ ε / 4 := min_le_right _ _
  have l1 : loss f H.1 H.2 X ≤ bestLoss 𝒢 f X + 2 * θ := by linarith
  have l2 : loss f H'.1 H'.2 X ≤ bestLoss 𝒢 f X + 2 * θ := by linarith
  by_cases c1 : κ * m < |1 / H.1 - m|
  · exact .inl ⟨H, hD hH, c1, l1.trans (by linarith)⟩
  by_cases c2 : κ * m < |1 / H'.1 - m|
  · exact .inl ⟨H', hD hH', c2, l2.trans (by linarith)⟩
  have pos {H} (h : H ∈ D) : 0 < H.1 := hpos _ (hD h)
  refine .inr ⟨nrm H, ⟨H, ⟨hH, not_lt.1 c1⟩, rfl⟩, nrm H', ⟨H', ⟨hH', not_lt.1 c2⟩, rfl⟩, ?_, ?_, ?_⟩
  · have d1 := gridDist_le (G := G) (G' := G')
    have d2 := dist2_tri (nrm G) (nrm H) (nrm G')
    have d3 := dist2_tri (nrm H) (nrm H') (nrm G')
    rw [dist2_symm] at a2
    linarith
  all_goals
    rintro _ ⟨H'', ⟨hH'', _⟩, rfl⟩
    rw [lossP_nrm f (pos hH''), lossP_nrm f (pos (by assumption))]
    have := bestLoss_le f X (hD hH'')
    linarith

theorem tie_split (hf : WeakDensity f) (h𝒢 : 𝒢 ∈ lineFamilies Ω) {D : Set (ℝ × ℝ)} (hD : D ⊆ 𝒢)
    (hn : ∀ᵐ X ∂sampleLaw f n, ∀ G ∈ 𝒢, ∀ δ > (0:ℝ),
      ∃ H ∈ D, loss f H.1 H.2 X ≤ loss f G.1 G.2 X + δ ∧ dist2 (nrm H) (nrm G) ≤ δ)
    {θ ε κ m c : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hc : 2 * θ ≤ c) :
    sampleLaw f n {X | ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ε ≤ gridDist G G' ∧
      loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + θ ∧ loss f G'.1 G'.2 X ≤ bestLoss 𝒢 f X + θ} ≤
    sampleLaw f n {X | ∃ G ∈ 𝒢, κ * m < |1 / G.1 - m| ∧ loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + c} +
      sampleLaw f n (TieP f n (nrm '' {H | H ∈ D ∧ |1 / H.1 - m| ≤ κ * m}) (2 * θ) (ε / 2)) :=
  tie_split_of (fun _ h => (fits_of_mem h𝒢 h).1) hD hn hθ hε hc

/-- A family containing the anchored integer grids, with a countable approximation. -/
theorem gap_line_of (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    (hfitG : ∀ {G : ℝ × ℝ}, G ∈ 𝒢 → OracleCount.RegularSecond.Fits Ω G.1 G.2)
    (hcount : ∀ {m : ℕ}, 0 < m → ((1 / (m:ℝ), 0) : ℝ × ℝ) ∈ 𝒢)
    {D : Set (ℝ × ℝ)} (hDc : D.Countable) (hD : D ⊆ 𝒢)
    (hae : ∀ n : ℕ, ∀ᵐ X ∂sampleLaw f n, ∀ G ∈ 𝒢, ∀ δ > (0:ℝ),
      ∃ H ∈ D, loss f H.1 H.2 X ≤ loss f G.1 G.2 X + δ ∧ dist2 (nrm H) (nrm G) ≤ δ) :
    ∃ C : ℝ, ∀ η ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioc (0:ℝ) (1/2), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ε ≤ gridDist G G' ∧
      loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + η * (√(lineCount f' n) / (n * √(log n))) ∧
      loss f G'.1 G'.2 X ≤ bestLoss 𝒢 f X + η * (√(lineCount f' n) / (n * √(log n)))}
      ≤ ENNReal.ofReal (C * (η / ε)) := by
  obtain ⟨K, hK, κ, hκ, _, hnear⟩ := near_tie hΩ hf
  obtain ⟨c, hc, hfar⟩ := far_grids_of hΩ hf hfitG hcount hκ
  refine ⟨4 * K + 1, fun η hη ε hε => ?_⟩
  have hη0 := hη.1
  have hε0 := hε.1
  filter_upwards [hnear (2 * η) (by positivity) (ε / 2) (by positivity) (by linarith [hε.2]),
    hfar (η / ε) (by positivity), eventually_ge_atTop 3,
    (LineH1.count_tendsto hΩ hf).eventually_ge_atTop (max 1 ((2 / c) ^ 2))] with n h1 h2 h3 h4
  simp only [gapScale_eq]
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast h3
  have hn : (0:ℝ) < n := by linarith
  have m1 := (le_max_left _ _).trans h4
  have m2 := (le_max_right _ _).trans h4
  set m := lineCount f' n with hm
  have m0 : 0 < m := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [le_log_iff_exp_le hn]; linarith [exp_one_lt_d9]
  have hs : 0 < √m := by positivity
  have hθ : 0 < η * gapScale f' n := by unfold gapScale; positivity
  have hsc : 2 * (η * gapScale f' n) ≤ c * (m / n) := by
    have e1 : 2 / c ≤ √m := by
      rw [← sqrt_sq (show 0 ≤ 2 / c by positivity)]; exact sqrt_le_sqrt m2
    have e2 : gapScale f' n ≤ √m / n := by
      unfold gapScale
      exact div_le_div_of_nonneg_left hs.le hn (le_mul_of_one_le_right hn.le (one_le_sqrt.2 hl))
    rw [div_le_iff₀ hc] at e1
    have e3 : 0 ≤ gapScale f' n := by unfold gapScale; positivity
    calc _ ≤ 2 * (1 * (√m / n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hη.2 e2 e3 zero_le_one) zero_le_two
      _ = 2 * √m / n := by ring
      _ ≤ √m * c * √m / n := by gcongr
      _ = c * (√m * √m / n) := by ring
      _ = _ := by rw [mul_self_sqrt m0.le]
  refine (tie_split_of (fun _ h => (hfitG h).1) hD (hae n) (κ := κ) (m := m) hθ hε0 hsc).trans ?_
  have h5 := h1 (nrm '' {H | H ∈ D ∧ |1 / H.1 - m| ≤ κ * m})
    ((hDc.mono (sep_subset _ _)).image _) (by
      rintro _ ⟨H, ⟨_, h⟩, rfl⟩
      exact ⟨h, Int.fract_nonneg _, Int.fract_lt_one _⟩)
  rw [mul_assoc] at h5
  refine (add_le_add h2 h5).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp; ring

end LineGap

open LineGap

/-- **Goal 10.** -/
theorem gap_line : GapLine := by
  intro Ω hΩ f f' hf 𝒢 h𝒢
  obtain ⟨D, hDc, hD, hae⟩ := countable_part (line_weak hΩ hf) h𝒢
  exact gap_line_of hΩ hf (fun h => fits_of_mem h𝒢 h) (fun h => nat_mem h𝒢 h) hDc hD hae

namespace LineGap

/-- The integer menu: with a threshold that is o(1) times the scale, the best grid is separated
from all others with probability tending to 1. -/
theorem gap_line_integer : GapLineInteger := by
  intro Ω hΩ f f' hf θ hθ
  obtain ⟨C, hC⟩ := gap_line Ω hΩ f f' hf integerGrids (.inr (.inr rfl))
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  obtain ⟨t, ht, htτ⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ τ := by
    rcases eq_or_ne τ ∞ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨τ.toReal, ENNReal.toReal_pos hτ.ne' h, ENNReal.ofReal_toReal_le⟩
  set η := min 1 (t / (2 * (|C| + 1)))
  have hη : 0 < η := by positivity
  filter_upwards [hC η ⟨hη, min_le_left _ _⟩ (1 / 2) ⟨by norm_num, le_rfl⟩, hθ η hη] with n h1 h2
  simp only [gapScale_eq] at h1
  refine (measure_mono ?_).trans (h1.trans ((ENNReal.ofReal_le_ofReal ?_).trans htτ))
  · rintro X ⟨m, k, hm, hk, hmk, hbest, hnext⟩
    have mem {k : ℕ} (hk : 0 < k) : ((1 / (k:ℝ), 0) : ℝ × ℝ) ∈ integerGrids := ⟨k, hk, rfl⟩
    have hne : Nonempty integerGrids := ⟨⟨_, mem one_pos⟩⟩
    have hb : lossAt f m X ≤ bestLoss integerGrids f X :=
      le_ciInf fun ⟨G, k, hk, hG⟩ => by subst hG; exact hbest k hk
    have hs : 0 ≤ η * gapScale f' n := by unfold gapScale; positivity
    refine ⟨_, mem hm, _, mem hk, ?_, hb.trans (by linarith), hnext.trans (by linarith)⟩
    refine le_trans ?_ (le_max_left _ _)
    simp only [one_div_one_div]
    have : (1:ℝ) ≤ |(m:ℝ) - k| := by
      have h1 : (1:ℤ) ≤ |(m:ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hmk))
      exact_mod_cast h1
    linarith
  · have : η * (2 * (|C| + 1)) ≤ t := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have h3 : C * η ≤ |C| * η := by gcongr; exact le_abs_self C
    have : C * (η / (1 / 2)) = 2 * (C * η) := by ring
    linarith

end LineGap
end OracleCount.RegularSecond
