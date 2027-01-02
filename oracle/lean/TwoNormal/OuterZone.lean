module

public import TwoNormal.OuterTwin
import TameBins.ArmPlainMain
import TameBins.ZoneVar
import TameBins.ZoneCuts
import TameBins.ZoneComp
import TameBins.EnvelopeZone
import TameBins.LongMain
import Mathlib.Tactic

/-!
# The bins in a zone, for all twins at once

`Same h J n A r`: one statistic `Y` of the data outside of the flat intervals is close to the number
of bins in `A`, for all best cores of all twins of `h`. The root of the mean square of the error is
at most `r`. In `SameCell` the error also counts the bins that go over an end. The point is
`zone_all`: in a zone with many units the number of bins of each best core is close to the greatest
count of the problem on the zone. Its constants and its sample size do not depend on the density,
and the problem on the zone only depends on the density there.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Out
open TameBins
open OracleCount (Batch draw)
open OracleCount.CLT (countField countField_mono winHi)
open TameBins.Zone (IsZone units fuzz)
open TameBins.Zone.Parts (Err obs)
open TameBins.Zone.Cell (Covers)
open TameBins.Rest (inside)

variable {g h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {A : Set ℝ} {φ s a b r r' : ℝ}

/-- For all twins and all best cores the number of bins in `A` is about `Y`, a statistic of the data
in `off J`. -/
def Same (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) (A : Set ℝ) (r : ℝ) : Prop :=
  ∃ Y : Batch → ℝ, Measurable[countField (off J)] Y ∧ ∀ g, Twin h J g →
    ∃ E : (Fin n → ℝ) → ℝ, Err (samples g n) E r ∧ ∀ᵐ X ∂samples g n, ∀ s,
      Gap.IsBest g (Icc 0 1) X s → |(inside A s : ℝ) - Y (draw n X)| ≤ E X

/-- The same for `[a,b]`, with the bins that go over an end in the error. -/
def SameCell (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) (a b r : ℝ) : Prop :=
  ∃ Y : Batch → ℝ, Measurable[countField (off J)] Y ∧ ∀ g, Twin h J g →
    ∃ E : (Fin n → ℝ) → ℝ, Err (samples g n) E r ∧ ∀ᵐ X ∂samples g n, ∀ s,
      Gap.IsBest g (Icc 0 1) X s → |(inside (Icc a b) s : ℝ) - Y (draw n X)| +
        2 * ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ E X

theorem SameCell.mono (H : SameCell h J n a b r) (hr : r ≤ r') : SameCell h J n a b r' := by
  obtain ⟨Y, h1, h2⟩ := H
  exact ⟨Y, h1, fun g hg => (h2 g hg).imp fun E hE => ⟨hE.1.mono hr, hE.2⟩⟩

/-- What is known for samples of size `n`, for all densities on [0,1] at once. -/
structure Tools (n : ℕ) (C K₀ : ℝ) : Prop where
  pos : 0 < n
  cover : ∀ g, Density g → Covers g n C
  meas : ∀ g φ s a b, Density g → IsZone g φ s a b → K₀ ≤ units n φ s a b →
    Measurable[countField (Ico a b)] (winHi g n a b)
  zone : ∀ g φ s a b, Density g → IsDomain g (Icc 0 1) → IsZone g φ s a b → Curved g a b →
    (law g).real (Icc a b) ≤ 1 / 2 → K₀ ≤ units n φ s a b →
      ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples g n) ∧
        ∫ X, E X ^ 2 ∂samples g n ≤ C * fuzz n φ s a b * n ∧
        ∀ᵐ X ∂samples g n, ∀ t, Gap.IsBest g (Icc 0 1) X t →
          |(inside (Icc a b) t : ℝ) - winHi g n a b (draw n X)| ≤ E X

theorem fuzz_nonneg (hn : 0 < n) (hZ : IsZone g φ s a b) : 0 ≤ fuzz n φ s a b := by
  have := Zone.unit_pos hn hZ.pos hZ.slope_pos
  have := hZ.pos
  have h1 : 0 ≤ units n φ s a b := div_nonneg (sub_nonneg.2 hZ.lt.le) (by positivity)
  have := Real.posLog_nonneg (x := 1 / (φ * Zone.unit n φ s))
  unfold fuzz
  positivity

/-- **The tools hold for all large `n`**, with absolute constants. -/
theorem tools : ∃ C K₀ : ℝ, 0 < C ∧ 1 ≤ K₀ ∧ ∀ᶠ n : ℕ in atTop, Tools n C K₀ := by
  obtain ⟨C₁, hC₁, h1⟩ := Zone.Cell.covers_of Envelope.zoneEnvelope
  obtain ⟨C₂, K₂, hC₂, h2⟩ := Zone.zoneCompare Long.noLongBin Zone.zoneCuts Envelope.zoneEnvelope
  obtain ⟨C₃, K₃, hC₃, h3⟩ := Agree.zoneAgree Long.noLongBin Zone.zoneCuts Envelope.zoneEnvelope
  obtain ⟨C₄, K₄, -, h4⟩ := Zone.zoneVariance
  have l1 : K₂ ≤ max 1 (max K₂ (max K₃ K₄)) := by simp
  have l2 : K₃ ≤ max 1 (max K₂ (max K₃ K₄)) := by simp
  have l3 : K₄ ≤ max 1 (max K₂ (max K₃ K₄)) := by simp
  refine ⟨C₁ + 2 * (C₂ + C₃), max 1 (max K₂ (max K₃ K₄)), by positivity, le_max_left _ _, ?_⟩
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with n h1 h2 h3 hn
  refine ⟨hn, fun g hg φ S a b k1 k2 k3 k4 k5 k6 k7 => ?_, fun g φ s a b hg hZ hK =>
    (h4 g φ s a b n hg hn hZ (l3.trans hK) _ (.inr rfl)).1, fun g φ s a b hg hD hZ hc hP hK => ?_⟩
  · obtain ⟨Y, y1, y2, y3⟩ := h1 g hg φ S a b k1 k2 k3 k4 k5 k6 k7
    refine ⟨Y, y1, y2.trans ?_, y3⟩
    have := (Zone.unit_pos hn k2 k3)
    have : 0 ≤ units n φ S a b := div_nonneg (sub_nonneg.2 k1.le) (by positivity)
    have := sub_pos.2 k1
    gcongr
    linarith
  · obtain ⟨E, e1, e2, e3⟩ := (h2 g _ φ s a b hg hD hZ hP (l1.trans hK)).2
    obtain ⟨F, f1, f2, f3⟩ := h3 g _ φ s a b hg hD hZ hc hP (l2.trans hK)
    refine ⟨fun X => F X + E X, f1.add e1, ?_, ?_⟩
    · have k : ∫ X, (F X + E X) ^ 2 ∂samples g n ≤
          ∫ X, (2 * F X ^ 2 + 2 * E X ^ 2) ∂samples g n :=
        integral_mono (f1.add e1).integrable_sq
          ((f1.integrable_sq.const_mul 2).add (e1.integrable_sq.const_mul 2)) fun X => by
            nlinarith [sq_nonneg (F X - E X)]
      rw [integral_add (f1.integrable_sq.const_mul 2) (e1.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at k
      have : 0 ≤ C₁ * fuzz n φ s a b * n := by have := fuzz_nonneg hn hZ; positivity
      linarith
    · filter_upwards [e3, f3, Rest.exists_cores hg hD hn] with X e3 f3 ⟨_, t', ht', hl⟩ t ht
      have k1 := f3 t t' ht ht'
      have k2 := e3 t' ht' hl
      calc _ ≤ |(inside (Icc a b) t : ℝ) - inside (Icc a b) t'| +
          |(inside (Icc a b) t' : ℝ) - winHi g n a b (draw n X)| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add k1 k2

/-- **A zone of `h`**: the statistic is the greatest count of the problem on the zone. -/
theorem zone_twin {C K₀ : ℝ} (H : Tools n C K₀) (hh : Density h) (hZ : IsZone h φ s a b)
    (hc : Curved h a b) (hJ : Icc a b ⊆ off J) (hP : (law h).real (Icc a b) ≤ 1 / 2)
    (hK : K₀ ≤ units n φ s a b) (hr : 0 ≤ r) (hf : C * fuzz n φ s a b * n ≤ r ^ 2) :
    SameCell h J n a b (r + 2) := by
  refine ⟨winHi h n a b, (H.meas h φ s a b hh hZ hK).mono
    (countField_mono (Ico_subset_Icc_self.trans hJ)) le_rfl, fun g hg => ?_⟩
  have e := eqOn hg hJ
  have := hg.density.prob_samples n
  obtain ⟨E, e1, e2, e3⟩ := H.zone g φ s a b hg.density hg.domain (zone_congr hZ e)
    (curved_congr hc (e.mono Ioo_subset_Icc_self)) (by rwa [real_eq measurableSet_Icc e]) hK
  have hw : winHi g n a b = winHi h n a b := TameBins.win_congr (.inr rfl)
    (.of_forall fun x hx => (e (Ioo_subset_Icc_self hx)).symm) n
  refine ⟨fun X => E X + 2, (Err.of_sq e1 hr (e2.trans hf)).add
    (.of_sq (memLp_const 2) two_pos.le (by simp)) hr two_pos.le, e3.mono fun X hX t ht => ?_⟩
  have h1 : ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
  have := hX t ht
  rw [hw] at this
  linarith

/-- **The sum of the parts.** The set `A` is divided into the parts `[a i, b i]` and a tail `V`. -/
theorem sum_same {ι : Type*} {S : Finset ι} {a b r : ι → ℝ} {V : Set ℝ} {r₀ : ℝ}
    (hA : A.OrdConnected) (hS : ∀ i ∈ S, Icc (a i) (b i) ⊆ A)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hr : ∀ i ∈ S, 0 ≤ r i) (h0 : 0 ≤ r₀) (H : ∀ i ∈ S, SameCell h J n (a i) (b i) (r i))
    (hV : ∀ g, Twin h J g → Err (samples g n) (fun X => (obs X V : ℝ)) r₀)
    (hc : ∀ g, Twin h J g → ∀ᵐ X ∂samples g n, ∀ k, X k ∈ A →
      X k ∈ V ∨ ∃ i ∈ S, X k ∈ Ioo (a i) (b i)) : Same h J n A (r₀ + ∑ i ∈ S, r i) := by
  choose! Y y1 y2 using H
  refine ⟨fun w => ∑ i ∈ S, Y i w,
    @Finset.measurable_fun_sum _ _ _ _ _ _ (countField _) _ _ y1, fun g hg => ?_⟩
  choose! E e1 e2 using fun i hi => y2 i hi g hg
  refine ⟨_, (hV g hg).add (Err.sum S e1 hr) h0 (Finset.sum_nonneg hr), ?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).2 e2, hc g hg, ae_injective g n]
    with X hX hcov hinj s hs
  obtain ⟨c1, c2⟩ := Zone.Cell.core_facts hs.1
  have k1 : ∑ i ∈ S, (inside (Icc (a i) (b i)) s : ℝ) ≤ inside A s := by
    exact_mod_cast Zone.Parts.parts_le c1 hS hd
  have k2 : (inside A s : ℝ) ≤ obs X V + ∑ i ∈ S, ((inside (Icc (a i) (b i)) s : ℝ) +
      2 * ((min 1 (obs X (Icc (a i) (b i))) : ℕ) : ℝ)) := by
    exact_mod_cast Zone.Parts.le_parts hinj c1 c2 hA hcov
  have k3 := Finset.sum_le_sum fun i hi => (show (inside (Icc (a i) (b i)) s : ℝ) +
      2 * ((min 1 (obs X (Icc (a i) (b i))) : ℕ) : ℝ) ≤ Y i (draw n X) + E i X by
    linarith [hX i hi s hs, le_abs_self ((inside (Icc (a i) (b i)) s : ℝ) - Y i (draw n X))])
  have k4 := Finset.sum_le_sum fun i hi => (show Y i (draw n X) - E i X ≤
      (inside (Icc (a i) (b i)) s : ℝ) by
    have : (0 : ℝ) ≤ ((min 1 (obs X (Icc (a i) (b i))) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [hX i hi s hs, neg_abs_le ((inside (Icc (a i) (b i)) s : ℝ) - Y i (draw n X))])
  rw [Finset.sum_add_distrib (f := fun i => Y i (draw n X))] at k3
  rw [Finset.sum_sub_distrib] at k4
  have k5 : (0 : ℝ) ≤ obs X V := Nat.cast_nonneg _
  exact abs_le.2 ⟨by linarith, by linarith⟩

end TwoNormal.Out
