module

public import CountClt.PiecesClass
public import CountClt.Cutter
import CountClt.BlockCut
import CountClt.RunProb
import Mathlib.Tactic

/-! # Cuts for densities with kinks

`exists_local_cutter`: let every bin that meets U have a steep part of a fixed fraction of its
length. Then every block inside of U has a cut with a probability bounded below. All constants serve
all densities with the same bounds and all U. With U = [0,1] this is `Kinked.hasCutter`: `HasCutter`
holds in full for densities with kinks.

Proof. The middle half of a long block contains a shorter block in which f is steep, and the shorter
block has a cut by `steep_cut_unif`. It needs guards of its own. Outside the long block they follow
from the guards of the long block. Between the two blocks the path stays in a cone with probability
at least 1/2, and this event does not depend on the data in the shorter block. -/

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

/-- Off an event of small probability the path stays in cones from both ends of an interval. The
height B serves all densities up to L. -/
theorem exists_cones {L : ℝ} (hL : 0 ≤ L) :
    ∃ (B : ℝ) (E : (ℝ → ℝ) → ℕ → ℝ → ℝ → Set Batch), 0 ≤ B ∧ ∀ f : ℝ → ℝ, H1Density f →
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ L) → [IsProbabilityMeasure (densLaw f)] → ∀ n : ℕ, 0 < n →
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      MeasurableSet[countField (Ico u v)] (E f n u v) ∧
      (poissonSample (densLaw f) n).real (E f n u v) ≤ 1/4 ∧
      ∀ w ∉ E f n u v, ∀ s ∈ Icc u v, |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u) ∧
        |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s) := by
  obtain ⟨Λ, hΛ, ht⟩ := noise_tails_unif hL
  have hr := tailRate_pos hΛ
  have h1 : Tendsto (fun B : ℝ => 2*tailConst Λ*Real.exp (-(tailRate Λ*B))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).const_mul
      (2*tailConst Λ)
    rwa [mul_zero] at this
  obtain ⟨B, hB, hB0⟩ := ((h1.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)).and
    (eventually_ge_atTop 0)).exists
  have key : ∀ (f : ℝ → ℝ) (n : ℕ) (u v : ℝ), ∃ E : Set Batch, H1Density f →
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ L) → [IsProbabilityMeasure (densLaw f)] → 0 < n → 0 ≤ u → u ≤ v →
      v ≤ 1 → MeasurableSet[countField (Ico u v)] E ∧ (poissonSample (densLaw f) n).real E ≤ 1/4 ∧
      ∀ w ∉ E, ∀ s ∈ Icc u v, |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u) ∧
        |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s) := by
    intro f n u v
    by_cases hc : (H1Density f ∧ (∀ x ∈ Icc (0:ℝ) 1, f x ≤ L) ∧ IsProbabilityMeasure (densLaw f)) ∧
        0 < n ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ 1
    · obtain ⟨⟨h1, h2, _⟩, hn, hu, huv, hv⟩ := hc
      obtain ⟨E, m, p, c⟩ := ht f h1 h2 (densLaw f) (fun S => by
        simp only [two_smul]; exact le_self_add) n hn 0
        (fun x _ => by simp) u v hu huv hv B 0
      refine ⟨E, fun _ _ _ _ _ _ _ => ⟨m, p.trans (le_trans (le_of_eq ?_) hB), fun w hw s hs => ?_⟩⟩
      · simp
      · have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
        exact ⟨(c w hw s hs).1 (mul_nonneg hT (sub_nonneg.mpr hs.1)),
          (c w hw s hs).2 (mul_nonneg hT (sub_nonneg.mpr hs.2))⟩
    · exact ⟨∅, fun c1 c2 c3 a1 a2 a3 a4 => absurd ⟨⟨c1, c2, c3⟩, a1, a2, a3, a4⟩ hc⟩
  choose E hE using key
  exact ⟨B, E, hB0, fun f c1 c2 _ n hn u v h1 h2 h3 => hE f n u v c1 c2 hn h1 h2 h3⟩

/-- A long block contains, in its middle half, a block of length b₁ in which f is steep. -/
theorem exists_steep_block {κ Λ : ℝ} (hκ : 0 < κ) {b₁ : ℝ} (hb : 0 < b₁) :
    ∃ s : (ℝ → ℝ) → Set ℝ → ℕ → ℝ → ℝ → ℝ × ℝ, ∀ (f : ℝ → ℝ) (U : Set ℝ), KinkedAt f κ Λ U →
    ∀ n : ℕ, 0 < n → ∀ c d, IsBlock n (2*b₁/κ) c d → Icc c d ⊆ U →
      (3*c + d)/4 ≤ (s f U n c d).1 ∧ (s f U n c d).1 ≤ (s f U n c d).2 ∧
      (s f U n c d).2 ≤ (c + 3*d)/4 ∧
      IsBlock n b₁ (s f U n c d).1 (s f U n c d).2 ∧
      SteepOn Λ f (s f U n c d).1 (s f U n c d).2 := by
  have key : ∀ (f : ℝ → ℝ) (U : Set ℝ) (n : ℕ) (c d : ℝ), ∃ s : ℝ × ℝ, KinkedAt f κ Λ U → 0 < n →
      IsBlock n (2*b₁/κ) c d → Icc c d ⊆ U →
      (3*c + d)/4 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ (c + 3*d)/4 ∧ IsBlock n b₁ s.1 s.2 ∧
        SteepOn Λ f s.1 s.2 := by
    intro f U n c d
    by_cases hc : KinkedAt f κ Λ U ∧ 0 < n ∧ IsBlock n (2*b₁/κ) c d ∧ Icc c d ⊆ U
    swap
    · exact ⟨0, fun a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hc⟩
    obtain ⟨h1, hn, hB, hU⟩ := hc
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    set T := (n:ℝ)^(1/3:ℝ)
    have hlt : c < d := IsBlock.lt (by positivity) hB
    obtain ⟨p, q, h2, h3, h4, h5⟩ := h1 ((3*c+d)/4) ((c+3*d)/4) (by linarith [hB.1])
      (by linarith) (by linarith [hB.2.1])
      ⟨(c+d)/2, hU ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h6 : b₁/T ≤ q - p := by
      refine le_trans ?_ h4
      have h7 := hB.2.2.1
      rw [div_le_iff₀ hκ] at h7
      rw [div_le_iff₀ hT]
      linarith
    have h7 : 0 < b₁/T := by positivity
    have h8 : T*(p + b₁/T - p) = b₁ := by field_simp; ring
    refine ⟨(p, p + b₁/T), fun _ _ _ _ => ⟨h2, by linarith, by linarith,
      ⟨by linarith [hB.1], by linarith [hB.2.1], ?_, ?_⟩,
      h5.sub le_rfl (by linarith)⟩⟩
    · exact h8.ge
    · exact h8.le.trans (by linarith)
  choose s hs using key
  exact ⟨s, fun f U h n hn c d hB hU => hs f U n c d h hn hB hU⟩

/-- A cutter for the blocks inside of U. -/
structure LocalCutter (f : ℝ → ℝ) (b B p : ℝ) (G : ℝ → ℝ → Set Batch) (τ : ℝ → ℝ → Batch → ℝ)
    (n : ℕ) (U : Set ℝ) : Prop where
  event : ∀ c d, IsBlock n b c d → Icc c d ⊆ U → MeasurableSet[countField (Ico c d)] (G c d)
  likely : ∀ c d, IsBlock n b c d → Icc c d ⊆ U →
    p ≤ (poissonSample (densLaw f) n).real (G c d)
  own : ∀ c d, IsBlock n b c d → Icc c d ⊆ U → ∀ w w' : Batch,
    (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) → τ c d w' = τ c d w
  middle : ∀ c d, IsBlock n b c d → Icc c d ⊆ U → ∀ w ∈ G c d,
    (3*c + d)/4 ≤ τ c d w ∧ τ c d w ≤ (c + 3*d)/4
  cut : ∀ c d, IsBlock n b c d → Icc c d ⊆ U → ∀ w ∈ G c d, Guard f n B c d w →
    Splits f n w c d (τ c d w)

/-- **Lemma 4 in a set U.** Every bin that meets U has a steep part. The constants serve all
densities with the same bounds and all sets U. -/
theorem exists_local_cutter {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ (b p : ℝ) (G : (ℝ → ℝ) → Set ℝ → ℕ → ℝ → ℝ → Set Batch)
      (τ : (ℝ → ℝ) → Set ℝ → ℕ → ℝ → ℝ → Batch → ℝ), 0 < b ∧ 0 < p ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (f : ℝ → ℝ) (U : Set ℝ), Bounds f lo hi S → Continuous f → H1Density f →
        KinkedAt f κ Λ U → [IsProbabilityMeasure (densLaw f)] →
        LocalCutter f b B p (G f U n) (τ f U n) n U := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨B₁, E, hB₁, hE⟩ := exists_cones hhi.le
  obtain ⟨b₁, p, G, τ, hb₁, hp, hc⟩ := steep_cut_unif (S := S) hlo hhi
    (show 0 < κ^3/(24*Λ^2) by positivity) hΛ (add_nonneg hB hB₁)
  obtain ⟨s, hs⟩ := exists_steep_block (Λ := Λ) hκ hb₁
  refine ⟨2*b₁/κ, p/2, fun f U n c d => G f n (s f U n c d).1 (s f U n c d).2 ∩
      (E f n c (s f U n c d).1 ∪ E f n (s f U n c d).2 d)ᶜ,
    fun f U n c d => τ f n (s f U n c d).1 (s f U n c d).2, by positivity, by positivity, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with n hc hn f U hbd hf hd hU _
  replace hc := hc f hbd hf hd
  replace hE := hE f hd hbd.high n hn
  replace hs := hs f U hU n hn
  -- the shorter block
  have sub {c d : ℝ} (hbl : IsBlock n (2*b₁/κ) c d) (hcU : Icc c d ⊆ U) :
      c ≤ (s f U n c d).1 ∧ (s f U n c d).2 ≤ d := by
    have h1 := hs c d hbl hcU
    have h2 : c < d := IsBlock.lt (by positivity) hbl
    exact ⟨by linarith [h1.1], by linarith [h1.2.2.1]⟩
  have hfield {c d : ℝ} (hbl : IsBlock n (2*b₁/κ) c d) (hcU : Icc c d ⊆ U) :
      MeasurableSet[countField (Ico c d \ Ico (s f U n c d).1 (s f U n c d).2)]
        (E f n c (s f U n c d).1 ∪ E f n (s f U n c d).2 d)ᶜ := by
    obtain ⟨h1, h2⟩ := sub hbl hcU
    have h3 := (hs c d hbl hcU).2.1
    have s1 : Ico c (s f U n c d).1 ⊆ Ico c d \ Ico (s f U n c d).1 (s f U n c d).2 := fun x hx =>
      ⟨⟨hx.1, hx.2.trans_le (h3.trans h2)⟩, fun h => h.1.not_gt hx.2⟩
    have s2 : Ico (s f U n c d).2 d ⊆ Ico c d \ Ico (s f U n c d).1 (s f U n c d).2 := fun x hx =>
      ⟨⟨(h1.trans h3).trans hx.1, hx.2⟩, fun h => h.2.not_ge hx.1⟩
    exact ((countField_mono s1 _ (hE _ _ hbl.1 h1 ((h3.trans h2).trans hbl.2.1)).1).union
      (countField_mono s2 _ (hE _ _ (hbl.1.trans (h1.trans h3)) h2 hbl.2.1).1)).compl
  refine ⟨fun c d hbl hcU => ?_, fun c d hbl hcU => ?_, fun c d hbl hcU w w' hw => ?_,
    fun c d hbl hcU w hw => ?_, fun c d hbl hcU w hw hG => ?_⟩
  · obtain ⟨h1, h2⟩ := sub hbl hcU
    exact (countField_mono (Ico_subset_Ico h1 h2) _
      (hc.event _ _ (hs c d hbl hcU).2.2.2.1)).inter
        (countField_mono sdiff_subset _ (hfield hbl hcU))
  · obtain ⟨h1, h2⟩ := sub hbl hcU
    have h3 := (hs c d hbl hcU).2.1
    have hbl' := (hs c d hbl hcU).2.2.2.1
    set P := poissonSample (densLaw f) n
    have g1 := hc.likely _ _ hbl'
    have g2 := (hE _ _ hbl.1 h1 ((h3.trans h2).trans hbl.2.1)).2.1
    have g3 := (hE _ _ (hbl.1.trans (h1.trans h3)) h2 hbl.2.1).2.1
    have g4 : P.real (G f n (s f U n c d).1 (s f U n c d).2 ∩
          (E f n c (s f U n c d).1 ∪ E f n (s f U n c d).2 d)ᶜ) =
        P.real (G f n (s f U n c d).1 (s f U n c d).2) *
          P.real (E f n c (s f U n c d).1 ∪ E f n (s f U n c d).2 d)ᶜ := by
      simp only [Measure.real, ← ENNReal.toReal_mul]
      rw [((Indep_iff _ _ _).mp (field_indep (densLaw f) n disjoint_sdiff_right)) _ _
        (hc.event _ _ hbl') (hfield hbl hcU)]
    have g5 := probReal_compl_eq_one_sub (μ := P)
      (countField_le _ _ (MeasurableSet.of_compl (hfield hbl hcU)))
    have g6 := measureReal_union_le (μ := P) (E f n c (s f U n c d).1) (E f n (s f U n c d).2 d)
    rw [g4, g5]
    nlinarith
  · obtain ⟨h1, h2⟩ := sub hbl hcU
    exact hc.own _ _ (hs c d hbl hcU).2.2.2.1 w w' fun A hA hA' =>
      hw A hA (hA'.trans (Ico_subset_Ico h1 h2))
  · obtain ⟨h1, h2, h3, h4, -⟩ := hs c d hbl hcU
    have h5 := hc.middle _ _ h4 w hw.1
    constructor <;> linarith [h5.1, h5.2]
  · obtain ⟨h1, h2⟩ := sub hbl hcU
    obtain ⟨-, h3, -, h4, h5⟩ := hs c d hbl hcU
    have hw1 := fun h => hw.2 (Or.inl h)
    have hw2 := fun h => hw.2 (Or.inr h)
    have k1 := (hE _ _ hbl.1 h1 ((h3.trans h2).trans hbl.2.1)).2.2 w hw1
    have k2 := (hE _ _ (hbl.1.trans (h1.trans h3)) h2 hbl.2.1).2.2 w hw2
    obtain ⟨g1, g2⟩ := hc.cut _ _ h4 h5 (fun l r hl hlr hr ⟨z, hz, z1, z2⟩ =>
      hU.bias_low hf hκ hΛ0 hl hlr hr ⟨z, hcU ⟨h1.trans hz.1.le, hz.2.le.trans h2⟩, z1, z2⟩) w hw.1
      (hG.inner hf hB h1 h2
      (fun s hs => (k1 s hs).2) fun s hs => (k2 s hs).1)
    exact ⟨⟨h1.trans_lt g1.1, g1.2.trans_le h2⟩, fun a b a0 ac db b1 =>
      g2 a b a0 (ac.trans h1) (h2.trans db) b1⟩

/-- **Lemma 4 for densities with kinks.** -/
theorem Kinked.hasCutter (h : Kinked f) (hf : Continuous f) : HasCutter f := by
  intro B hB
  have hd := h.h1
  have := hd.prob
  obtain ⟨κ, Λ, hκ, hΛ, hU⟩ := h.exists_at
  obtain ⟨S, -, hS⟩ := h.lip
  obtain ⟨lo, hi, S, hbd⟩ := exists_bounds hf h.pos ⟨S, hS⟩
  have hhi : 0 < hi := hbd.lo_pos.trans_le ((hbd.low 0 (by simp)).trans (hbd.high 0 (by simp)))
  obtain ⟨b, p, G, τ, hb, hp, hc⟩ := exists_local_cutter hbd.lo_pos hhi hκ hΛ hB
  refine ⟨b, p, G f univ, τ f univ, hb, hp, hc.mono fun n hc => ?_⟩
  have hc := hc f univ hbd hf hd (hU _)
  exact ⟨fun c d h => hc.event c d h (subset_univ _), fun c d h => hc.likely c d h (subset_univ _),
    fun c d h => hc.own c d h (subset_univ _), fun c d h => hc.middle c d h (subset_univ _),
    fun c d h => hc.cut c d h (subset_univ _)⟩

end OracleCount.CLT
