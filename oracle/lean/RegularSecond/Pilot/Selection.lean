module

public import RegularSecond.Pilot.Orders
public import RegularSecond.Pilot.Refine

/-! # Localization and regret of an arbitrary pilot

Only the slope error in probability enters. All minimizers are covered
simultaneously, even if the pilot and the scores are not measurable. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot

/-- A function of the same sample as the histograms. -/
abbrev Family := ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ

/-- The pilot is in H¹ with slope error oₚ(n^(-1/6) √log n). It may
even violate H¹ on events of vanishing outer probability. -/
def Accurate (Ω : Set ℝ) (f v : ℝ → ℝ) (g : Family) :=
  ∀ δ > (0:ℝ), Likely f fun n X => ∃ w, Sobolev Ω (g n X) w ∧
    normOn Ω (fun x => w x - v x) ≤ δ * rate n

/-- Minimize the distance to g over the pilot menu. -/
def Picks (g : Family) {n : ℕ} (X : Fin n → ℝ) (p : ℕ) :=
  p ∈ menu n ∧ ∀ m ∈ menu n, lossAt (g n X) p X ≤ lossAt (g n X) m X

/-- Against the infimum over *all* positive integer counts. -/
def SmallRegret (f : ℝ → ℝ) (γ : ℕ → ℝ) (g : Family) :=
  ∀ ε > (0:ℝ), Likely f fun n X => ∀ p, Picks g X p →
    lossAt f p X ≤ leastLoss f X + ε * γ n

/-- The realized gain relative to the best deterministic risk R
converges to one in units of γ. -/
def FullGain (f : ℝ → ℝ) (R γ : ℕ → ℝ) (g : Family) :=
  ∀ ε > (0:ℝ), Likely f fun n X => ∀ p, Picks g X p →
    |(R n - lossAt f p X) / γ n - 1| ≤ ε

/-- No near-minimal loss at counts far from m₀. -/
def Localizes (f v : ℝ → ℝ) :=
  ∃ c > (0:ℝ), Likely f fun n X => ∀ m : ℕ, 0 < m →
    lossAt f m X ≤ leastLoss f X + c * (bestCount v n / n) → CloseTo v n m

variable {Ω : Set ℝ} {f v u : ℝ → ℝ} {B F : ℝ} {g : Family} {n : ℕ}

theorem likely_of_bounds {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ P n X} ≤ ENNReal.ofReal ε) :
    Likely f P := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl|ht
  · exact .of_forall fun _ => le_top
  simpa only [ENNReal.ofReal_toReal ht] using h ε.toReal (ENNReal.toReal_pos hε.ne' ht)

private theorem quiet_menu (hf : WeakDensity f) (hF : 0 < F) (hb : ∀ x, f x ≤ F) :
    Likely f fun n X => ∀ m ∈ menu n, Quiet f m X := by
  apply likely_of_bounds
  intro ε hε
  obtain ⟨K,_,h⟩ := quiet hf hF hb hε
  filter_upwards [menu_ge (by norm_num : (0:ℝ) < 1/3) K, eventually_gt_atTop 0] with n h1 hn
  refine le_trans (measure_mono ?_) (h n hn)
  intro X hX hQ
  refine hX fun m hm k hk h2 => hQ k (le_trans ?_ hk) h2
  have ht := h1 m hm
  rw [rpow_zero,mul_one] at ht
  exact_mod_cast ht

private theorem avoids_zero (hf : WeakDensity f) : Likely f fun _ X => ∀ i, X i ≠ 0 := by
  let μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have : IsProbabilityMeasure μ := hf.isProbability
  have h : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_withDensity_iff' hf.integrable.aemeasurable.ennreal_ofReal]
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx _ using hx
  have hx (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ≠ 0 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h
  exact tendsto_const_nhds.congr (fun n => (ae_iff.mp (hx n)).symm)

private theorem compare {X : Fin n → ℝ} {p : ℕ} {a b : ℝ}
    (hp : Picks g X p) (ha : 0 < a) (hb : 0 ≤ b)
    (hm : ∀ m ∈ menu n, 0 < m) (hc : ∀ m, CloseTo u n m → m ∈ menu n)
    (hl : ∀ m : ℕ, 0 < m → lossAt f m X ≤ leastLoss f X + a → CloseTo u n m)
    (hd : ∀ j ∈ menu n, ∀ m ∈ menu n, lossAt (g n X) j X ≤ lossAt (g n X) m X →
      lossAt f j X ≤ lossAt f m X + a/2 ∧
      (CloseTo u n j → CloseTo u n m → lossAt f j X ≤ lossAt f m X + b)) :
    lossAt f p X ≤ leastLoss f X + b := by
  have h1 : lossAt f p X ≤ leastLoss f X + a := by
    by_contra! hh
    have h2 : leastLoss f X + a/2 ≤ leastLoss f X := by
      refine le_least fun m hm' => ?_
      by_cases h : lossAt f m X ≤ leastLoss f X + a
      · have h3 := hc m (hl m hm' h)
        linarith [(hd p hp.1 m h3 (hp.2 _ h3)).1]
      · linarith
    linarith
  have h2 := hl p (hm _ hp.1) h1
  rw [← sub_le_iff_le_add]
  refine le_least fun m hm' => ?_
  by_cases h : lossAt f m X ≤ leastLoss f X + a
  · have h3 := hl m hm' h
    have h4 := hc m h3
    exact sub_le_iff_le_add.mpr ((hd p hp.1 m h4 (hp.2 _ h4)).2 h2 h3)
  · linarith

/-- The general comparison. First rule out large errors using the
menu-wide bound, then compare nearby counts at the finer scale γₙ. -/
theorem small_regret (hΩ : Domain Ω) (hf : WeakDensity f) (hs : Sobolev Ω f v)
    (hF : 0 < F) (hb : ∀ x, f x ≤ F) (hu : 0 < slopeEnergy u)
    (hl : Localizes f u) (hB : 0 < B) (hg : Accurate Ω f v g) :
    SmallRegret f (scale B u) g := by
  intro ε hε
  obtain ⟨c,hc,h⟩ := hl
  have ho := hs.osc hΩ
  obtain ⟨δ,hδ,hd,hnr⟩ := price_near ho.nonneg hu hB (half_pos hε)
  refine (((hg δ hδ).and h).and ((avoids_zero hf).and (quiet_menu hf hF hb))).mono ?_
  filter_upwards [menu_pos,near_menu hu,eventually_gt_atTop 0,hnr,
    price_menu ho.nonneg hu (show 0 < c/4 by positivity)] with n hm hclose hn hnear hmenu
  rintro X ⟨⟨⟨w,hw,herr⟩,hl⟩,hx,hq⟩ p hp
  have he := (hw.sub hs hΩ).osc hΩ
  have hM := bestCount_pos hu hn
  have hn0 : (0:ℝ) < n := by positivity
  have hγ : 0 ≤ scale B u n := by unfold scale; positivity
  refine compare hp (by positivity : 0 < c * (bestCount u n / n)) (by positivity)
    hm hclose hl ?_
  have bd (m) (hmem : m ∈ menu n) :
      |lossAt (g n X) m X - lossAt f m X - LineSpline.base f (g n X) X| ≤
        c/4 * (bestCount u n / n) ∧ (CloseTo u n m →
      |lossAt (g n X) m X - lossAt f m X - LineSpline.base f (g n X) X| ≤
        ε/2 * scale B u n) := by
    have hk := score_bound ho he hw.sq hn hx (hq m hmem) (hm m hmem) le_rfl
    rw [← mul_assoc] at hk
    have hq0 := ho.nonneg
    have hpr : 0 ≤ price (normOn Ω v) n m := by unfold price; positivity
    have hr : 0 ≤ rate n := by unfold rate; positivity
    exact ⟨hk.trans ((mul_le_mul_of_nonneg_left
        (herr.trans (mul_le_of_le_one_left hr hd)) hpr).trans (hmenu m hmem)),
      fun hnm => hk.trans ((mul_le_mul_of_nonneg_left herr hpr).trans (hnear m hnm))⟩
  intro j hj m hm hle
  constructor
  · linarith only [hle,(abs_le.mp (bd j hj).1).1,(abs_le.mp (bd m hm).1).2]
  · intro hj' hm'
    linarith only [hle,(abs_le.mp ((bd j hj).2 hj')).1,(abs_le.mp ((bd m hm).2 hm')).2]

end OracleCount.RegularSecond.Pilot
