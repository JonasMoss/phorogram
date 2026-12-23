module

public import CountClt.PiecesClass
public import CountClt.Cutter
import CountClt.BlockCut
import CountClt.RunProb
import Mathlib.Tactic

/-! # Cuts for densities with kinks

`Kinked.hasCutter`: every block of a density with kinks has a cut with a probability bounded below.
The middle half of a long block contains a shorter block in which f is steep, and the shorter block
has a cut by `steep_cut`. It needs guards of its own. Outside the long block they follow from the
guards of the long block. Between the two blocks the path stays in a cone with probability at
least 1/2, and this event does not depend on the data in the shorter block. So `HasCutter` holds in
full, and nothing that follows from it has to change. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open SharpRisk AlmostSure GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ} {w : Batch}

/-- The noise is additive. -/
theorem noise_sum (hf : Continuous f) {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) :
    noise f n w x z = noise f n w x y + noise f n w y z := by
  have e (a b : ℝ) (h : a ≤ b) : (cnt w a b : ℝ) = countIn (Iio b) w - countIn (Iio a) w := by
    rw [cnt, count_ico_sub, Nat.cast_sub (countIn_mono (Iio_subset_Iio h) w)]
  rw [noise, noise, noise, e _ _ h1, e _ _ h2, e _ _ (h1.trans h2),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) x y)
      (hf.intervalIntegrable y z)]
  ring

/-- The guards of a block give guards of a smaller block, if the path stays in the cones between
the two. -/
theorem Guard.inner (hf : Continuous f) {B B₁ c c' d d' : ℝ}
    (h : Guard f n B c d w) (hB : 0 ≤ B) (hc : c ≤ c') (hd : d' ≤ d)
    (h1 : ∀ s ∈ Icc c c', |noise f n w s c'| ≤ B₁ + (n:ℝ)^(1/3:ℝ)*(c'-s))
    (h2 : ∀ s ∈ Icc d' d, |noise f n w d' s| ≤ B₁ + (n:ℝ)^(1/3:ℝ)*(s-d')) :
    Guard f n (B+B₁) c' d' w := by
  constructor
  · intro s hs hsc
    rcases le_total c s with h3 | h3
    · linarith [h1 s ⟨h3, hsc⟩]
    · rw [noise_sum hf h3 hc]
      have h4 := h.1 s hs h3
      have h5 := h1 c ⟨le_rfl, hc⟩
      refine (abs_add_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
      ring
  · intro s hds hs
    rcases le_total s d with h3 | h3
    · linarith [h2 s ⟨hds, h3⟩]
    · rw [noise_sum hf hd h3]
      have h4 := h.2 s h3 hs
      have h5 := h2 d ⟨hd, le_rfl⟩
      refine (abs_add_le _ _).trans ((add_le_add h5 h4).trans (le_of_eq ?_))
      ring

/-- Off an event of small probability the path stays in cones from both ends of an interval. -/
theorem exists_cones (h : H1Density f) [IsProbabilityMeasure (densLaw f)] :
    ∃ (B : ℝ) (E : ℕ → ℝ → ℝ → Set Batch), 0 ≤ B ∧ ∀ n : ℕ, 0 < n → ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      MeasurableSet[countField (Ico u v)] (E n u v) ∧
      (poissonSample (densLaw f) n).real (E n u v) ≤ 1/4 ∧
      ∀ w ∉ E n u v, ∀ s ∈ Icc u v, |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u) ∧
        |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s) := by
  obtain ⟨Λ, hΛ, ht⟩ := noise_tails h
  have hr := tailRate_pos hΛ
  have h1 : Tendsto (fun B : ℝ => 2*tailConst Λ*Real.exp (-(tailRate Λ*B))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).const_mul
      (2*tailConst Λ)
    rwa [mul_zero] at this
  obtain ⟨B, hB, hB0⟩ := ((h1.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)).and
    (eventually_ge_atTop 0)).exists
  have key : ∀ (n : ℕ) (u v : ℝ), ∃ E : Set Batch, 0 < n → 0 ≤ u → u ≤ v → v ≤ 1 →
      MeasurableSet[countField (Ico u v)] E ∧ (poissonSample (densLaw f) n).real E ≤ 1/4 ∧
      ∀ w ∉ E, ∀ s ∈ Icc u v, |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u) ∧
        |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s) := by
    intro n u v
    by_cases hc : 0 < n ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ 1
    · obtain ⟨hn, hu, huv, hv⟩ := hc
      obtain ⟨E, m, p, c⟩ := ht (densLaw f) (fun S => by
        simp only [two_smul]; exact le_self_add) n hn 0
        (fun x _ => by simp) u v hu huv hv B 0
      refine ⟨E, fun _ _ _ _ => ⟨m, p.trans (le_trans (le_of_eq ?_) hB), fun w hw s hs => ?_⟩⟩
      · simp
      · have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
        exact ⟨(c w hw s hs).1 (mul_nonneg hT (sub_nonneg.mpr hs.1)),
          (c w hw s hs).2 (mul_nonneg hT (sub_nonneg.mpr hs.2))⟩
    · exact ⟨∅, fun a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hc⟩
  choose E hE using key
  exact ⟨B, E, hB0, fun n hn u v h1 h2 h3 => hE n u v hn h1 h2 h3⟩

/-- A long block contains, in its middle half, a block of length b₁ in which f is steep. -/
theorem Kinked.steep_block (h : Kinked f) : ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧
    ∀ b₁ : ℝ, 0 < b₁ → ∃ s : ℕ → ℝ → ℝ → ℝ × ℝ, ∀ n : ℕ, 0 < n → ∀ c d, IsBlock n (2*b₁/κ) c d →
      (3*c + d)/4 ≤ (s n c d).1 ∧ (s n c d).1 ≤ (s n c d).2 ∧ (s n c d).2 ≤ (c + 3*d)/4 ∧
      IsBlock n b₁ (s n c d).1 (s n c d).2 ∧ SteepOn Λ f (s n c d).1 (s n c d).2 := by
  obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := h.steep
  refine ⟨κ, max 1 Λ, hκ, le_max_left _ _, fun b₁ hb => ?_⟩
  have key : ∀ (n : ℕ) (c d : ℝ), ∃ s : ℝ × ℝ, 0 < n → IsBlock n (2*b₁/κ) c d →
      (3*c + d)/4 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ (c + 3*d)/4 ∧ IsBlock n b₁ s.1 s.2 ∧
        SteepOn (max 1 Λ) f s.1 s.2 := by
    intro n c d
    by_cases hc : 0 < n ∧ IsBlock n (2*b₁/κ) c d
    swap
    · exact ⟨0, fun a1 a2 => absurd ⟨a1, a2⟩ hc⟩
    obtain ⟨hn, hB⟩ := hc
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    set T := (n:ℝ)^(1/3:ℝ)
    have hlt : c < d := IsBlock.lt (by positivity) hB
    obtain ⟨p, q, h2, h3, h4, h5⟩ := h1 ((3*c+d)/4) ((c+3*d)/4) (by linarith [hB.1])
      (by linarith) (by linarith [hB.2.1])
    have h6 : b₁/T ≤ q - p := by
      refine le_trans ?_ h4
      have h7 := hB.2.2.1
      rw [div_le_iff₀ hκ] at h7
      rw [div_le_iff₀ hT]
      linarith
    have h7 : 0 < b₁/T := by positivity
    have h8 : T*(p + b₁/T - p) = b₁ := by field_simp; ring
    refine ⟨(p, p + b₁/T), fun _ _ => ⟨h2, by linarith, by linarith,
      ⟨by linarith [hB.1], by linarith [hB.2.1], ?_, ?_⟩,
      (h5.mono hΛ (le_max_right _ _)).sub le_rfl (by linarith)⟩⟩
    · exact h8.ge
    · exact h8.le.trans (by linarith)
  choose s hs using key
  exact ⟨s, fun n hn c d hB => hs n c d hn hB⟩

/-- **Lemma 4 for densities with kinks.** -/
theorem Kinked.hasCutter (h : Kinked f) (hf : Continuous f) : HasCutter f := by
  intro B hB
  have hd := h.h1
  have := hd.prob
  obtain ⟨B₁, E, hB₁, hE⟩ := exists_cones hd
  obtain ⟨κ, Λ, hκ, hΛ, hsub⟩ := h.steep_block
  obtain ⟨S, -, hS⟩ := h.lip
  obtain ⟨β, hβ, hlow⟩ := h.bias_low hf
  obtain ⟨b₁, p, G, τ, hb₁, hp, hc⟩ := steep_cut hf hd h.pos hS hβ hlow hΛ (add_nonneg hB hB₁)
  obtain ⟨s, hs⟩ := hsub b₁ hb₁
  refine ⟨2*b₁/κ, p/2, fun n c d => G n (s n c d).1 (s n c d).2 ∩
      (E n c (s n c d).1 ∪ E n (s n c d).2 d)ᶜ, fun n c d => τ n (s n c d).1 (s n c d).2,
    by positivity, by positivity, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with n hc hn
  -- the shorter block
  have sub {c d : ℝ} (hbl : IsBlock n (2*b₁/κ) c d) : c ≤ (s n c d).1 ∧ (s n c d).2 ≤ d := by
    have h1 := hs n hn c d hbl
    have h2 : c < d := IsBlock.lt (by positivity) hbl
    exact ⟨by linarith [h1.1], by linarith [h1.2.2.1]⟩
  have hfield {c d : ℝ} (hbl : IsBlock n (2*b₁/κ) c d) :
      MeasurableSet[countField (Ico c d \ Ico (s n c d).1 (s n c d).2)]
        (E n c (s n c d).1 ∪ E n (s n c d).2 d)ᶜ := by
    obtain ⟨h1, h2⟩ := sub hbl
    have h3 := (hs n hn c d hbl).2.1
    have s1 : Ico c (s n c d).1 ⊆ Ico c d \ Ico (s n c d).1 (s n c d).2 := fun x hx =>
      ⟨⟨hx.1, hx.2.trans_le (h3.trans h2)⟩, fun h => h.1.not_gt hx.2⟩
    have s2 : Ico (s n c d).2 d ⊆ Ico c d \ Ico (s n c d).1 (s n c d).2 := fun x hx =>
      ⟨⟨(h1.trans h3).trans hx.1, hx.2⟩, fun h => h.2.not_ge hx.1⟩
    exact ((countField_mono s1 _ (hE n hn _ _ hbl.1 h1 ((h3.trans h2).trans hbl.2.1)).1).union
      (countField_mono s2 _ (hE n hn _ _ (hbl.1.trans (h1.trans h3)) h2 hbl.2.1).1)).compl
  refine ⟨fun c d hbl => ?_, fun c d hbl => ?_, fun c d hbl w w' hw => ?_, fun c d hbl w hw => ?_,
    fun c d hbl w hw hG => ?_⟩
  · obtain ⟨h1, h2⟩ := sub hbl
    exact (countField_mono (Ico_subset_Ico h1 h2) _
      (hc.event _ _ (hs n hn c d hbl).2.2.2.1)).inter (countField_mono sdiff_subset _ (hfield hbl))
  · obtain ⟨h1, h2⟩ := sub hbl
    have h3 := (hs n hn c d hbl).2.1
    have hbl' := (hs n hn c d hbl).2.2.2.1
    set P := poissonSample (densLaw f) n
    have g1 := hc.likely _ _ hbl'
    have g2 := (hE n hn _ _ hbl.1 h1 ((h3.trans h2).trans hbl.2.1)).2.1
    have g3 := (hE n hn _ _ (hbl.1.trans (h1.trans h3)) h2 hbl.2.1).2.1
    have g4 : P.real (G n (s n c d).1 (s n c d).2 ∩ (E n c (s n c d).1 ∪ E n (s n c d).2 d)ᶜ) =
        P.real (G n (s n c d).1 (s n c d).2) *
          P.real (E n c (s n c d).1 ∪ E n (s n c d).2 d)ᶜ := by
      simp only [Measure.real, ← ENNReal.toReal_mul]
      rw [((Indep_iff _ _ _).mp (field_indep (densLaw f) n disjoint_sdiff_right)) _ _
        (hc.event _ _ hbl') (hfield hbl)]
    have g5 := probReal_compl_eq_one_sub (μ := P)
      (countField_le _ _ (MeasurableSet.of_compl (hfield hbl)))
    have g6 := measureReal_union_le (μ := P) (E n c (s n c d).1) (E n (s n c d).2 d)
    rw [g4, g5]
    nlinarith
  · obtain ⟨h1, h2⟩ := sub hbl
    exact hc.own _ _ (hs n hn c d hbl).2.2.2.1 w w' fun A hA hA' =>
      hw A hA (hA'.trans (Ico_subset_Ico h1 h2))
  · obtain ⟨h1, h2, h3, h4, -⟩ := hs n hn c d hbl
    have h5 := hc.middle _ _ h4 w hw.1
    constructor <;> linarith [h5.1, h5.2]
  · obtain ⟨h1, h2⟩ := sub hbl
    obtain ⟨-, h3, -, h4, h5⟩ := hs n hn c d hbl
    have hw1 := fun h => hw.2 (Or.inl h)
    have hw2 := fun h => hw.2 (Or.inr h)
    have k1 := (hE n hn _ _ hbl.1 h1 ((h3.trans h2).trans hbl.2.1)).2.2 w hw1
    have k2 := (hE n hn _ _ (hbl.1.trans (h1.trans h3)) h2 hbl.2.1).2.2 w hw2
    obtain ⟨g1, g2⟩ := hc.cut _ _ h4 h5 w hw.1 (hG.inner hf hB h1 h2
      (fun s hs => (k1 s hs).2) fun s hs => (k2 s hs).1)
    exact ⟨⟨h1.trans_lt g1.1, g1.2.trans_le h2⟩, fun a b a0 ac db b1 =>
      g2 a b a0 (ac.trans h1) (h2.trans db) b1⟩

end OracleCount.CLT
