module

public import LinearZero.RampGapIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A second-difference bound for independent observations

Split the unit interval at the other labelled points. Integrate the resulting
one-coordinate estimate under a product law and take a union over coordinates.
The density bound applies to the true input only.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral

variable {s a C L b M : ℝ} {n : ℕ}

/-- Splitting at the other observations costs at most one extra pair of end strips
and one extra boundary term per observation. -/
theorem gaps_volume (hs : 0 < s) (ha : 0 < a) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hb : s ≤ b) (f : ℝ → ℝ) (S : Set ℝ) (T : Finset ℝ) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ l r, u ≤ l → l ≤ r → r ≤ v → (∀ t ∈ T, t ∉ Ioo l r) →
      Regular f s C L l r ∧
      ∀ x ∈ S, x ∈ Ioo (l + b) (r - b) → diff f s x ≤ -(a * s / 4)) :
    volume (S ∩ Icc u v) ≤ ENNReal.ofReal
      (2 * (T.card + 1 : ℝ) * b + 8 * (C * (v - u) + (T.card + 1 : ℝ) * L) * s / a) := by
  have hb0 := hs.trans_le hb
  induction T using Finset.strongInductionOn generalizing u v with
  | _ T ih =>
  by_cases hcut : ∃ t ∈ T, t ∈ Ioo u v
  · obtain ⟨t, ht, hut, htv⟩ := hcut
    let P := T.filter (· < t)
    let Q := T.filter (t < ·)
    have hp : P ⊂ T := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨t, ht, by simp⟩
    have hq : Q ⊂ T := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨t, ht, by simp⟩
    have hpq : Disjoint P Q := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_filter.mp h₁).2.not_gt (Finset.mem_filter.mp h₂).2
    have card : (P.card : ℝ) + Q.card + 1 ≤ T.card := by
      have hsub : P ∪ Q ⊂ T := (Finset.ssubset_iff_of_subset
        (Finset.union_subset hp.1 hq.1)).mpr ⟨t, ht, by simp [P, Q]⟩
      have hlt := Finset.card_lt_card hsub
      rw [Finset.card_union_of_disjoint hpq] at hlt
      exact_mod_cast Nat.succ_le_of_lt hlt
    have left := ih P hp hut.le (by
      intro l r hl hlr hr hno
      exact h l r hl hlr (hr.trans htv.le) fun x hx hx' =>
        hno x (Finset.mem_filter.mpr ⟨hx, hx'.2.trans_le hr⟩) hx')
    have right := ih Q hq htv.le (by
      intro l r hl hlr hr hno
      exact h l r (hut.le.trans hl) hlr hr fun x hx hx' =>
        hno x (Finset.mem_filter.mpr ⟨hx, hl.trans_lt hx'.1⟩) hx')
    have hsub : S ∩ Icc u v ⊆ (S ∩ Icc u t) ∪ (S ∩ Icc t v) := by
      rintro x ⟨hx,hux,hxv⟩
      rcases le_total x t with hxt|htx
      · exact Or.inl ⟨hx,hux,hxt⟩
      · exact Or.inr ⟨hx,htx,hxv⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add left right).trans ?_))
    have hu := sub_nonneg.mpr hut.le
    have hv := sub_nonneg.mpr htv.le
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul_of_nonneg_right card
      (show 0 ≤ 2*b + 8*L*s/a by positivity)
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]
  · push Not at hcut
    obtain ⟨hf, hbad⟩ := h u v le_rfl huv le_rfl hcut
    refine (gap_volume hs ha hC hL hb huv hf hbad).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul : 0 ≤ (T.card : ℝ) * (2*b + 8*L*s/a) := by positivity
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]


/-- Reject at label `i` if a gap is too short or the second difference is low. -/
def bad (V : (Fin n → ℝ) → ℝ) (s a b : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {X | X i ≤ b ∨ 1 - b ≤ X i ∨ (∃ j, j ≠ i ∧ |X i - X j| ≤ b) ∨
      diff (fun x => V (Function.update X i x)) s (X i) ≤ -(a * s / 4)}

theorem measurable_bad {V : (Fin n → ℝ) → ℝ} (hV : Measurable V) (s a b : ℝ) (i : Fin n) :
    MeasurableSet (bad V s a b i) := by
  have upd (z : (Fin n → ℝ) → ℝ) (hz : Measurable z) :
      Measurable (fun X => V (Function.update X i (z X))) := by
    apply hV.comp
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j
      simpa
    · simpa [Function.update_of_ne h] using (measurable_pi_apply j (X := fun _ : Fin n => ℝ))
  have him := measurable_pi_apply (X := fun _ : Fin n => ℝ) i
  simp only [bad, ofPred_or]
  refine (measurableSet_le him measurable_const).union
    ((measurableSet_le measurable_const him).union (MeasurableSet.union ?_ ?_))
  · rw [ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : j = i
    · simp [hj]
    simp only [Ne, hj, not_false_eq_true, true_and]
    exact
      (measurableSet_le (continuous_abs.measurable.comp (him.sub (measurable_pi_apply j))) measurable_const)
  · exact measurableSet_le (((upd _ (him.add measurable_const)).add
      (upd _ (him.sub measurable_const))).sub (measurable_const.mul (upd _ him))) measurable_const

/-- The one-dimensional restriction obtained by inserting observation `x` at label `i`. -/
def slice (V : (Fin (n+1) → ℝ) → ℝ) (i : Fin (n+1)) (Y : Fin n → ℝ) (x : ℝ) : ℝ :=
  V (i.insertNth (α := fun _ => ℝ) x Y)

/-- Only needed for almost every tuple of the other observations. -/
def SliceRegular (V : (Fin (n+1) → ℝ) → ℝ) (s C L : ℝ) (i : Fin (n+1))
    (Y : Fin n → ℝ) : Prop :=
  ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → (∀ j, Y j ∉ Ioo l r) →
    Regular (slice V i Y) s C L l r

theorem slice_volume (hs : 0 < s) (ha : 0 < a) (hC : 0 ≤ C) (hL : 0 ≤ L) (hb : s ≤ b)
    {V : (Fin (n+1) → ℝ) → ℝ} {i : Fin (n+1)} {Y : Fin n → ℝ}
    (hy : SliceRegular V s C L i Y) :
    volume ({x | i.insertNth (α := fun _ => ℝ) x Y ∈ bad V s a b i} ∩ Icc 0 1) ≤
      ENNReal.ofReal (2 * (n+1 : ℝ) * b + 8 * (C + (n+1 : ℝ) * L) * s / a) := by
  let T := Finset.univ.image Y
  refine (gaps_volume hs ha hC hL hb (slice V i Y) _ T zero_le_one ?_).trans ?_
  · intro l r hl hlr hr hno
    have hY : ∀ j, Y j ∉ Ioo l r := fun j =>
      hno _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    refine ⟨hy l r hl hlr hr hY, ?_⟩
    rintro x hx ⟨hx₁,hx₂⟩
    simp only [bad, mem_ofPred_eq, Fin.insertNth_apply_same, Fin.update_insertNth] at hx
    rcases hx with he | he | ⟨j,hj,he⟩ | he
    · linarith
    · linarith
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Fin.insertNth_apply_succAbove] at he
      exact False.elim (hY k ⟨by linarith [(abs_le.mp he).2], by linarith [(abs_le.mp he).1]⟩)
    · exact he
  · apply ENNReal.ofReal_le_ofReal
    have hb0 := hs.trans_le hb
    have hc : (T.card : ℝ) ≤ n := by
      exact_mod_cast (show T.card ≤ n by simpa using (Finset.card_image_le (s := Finset.univ) (f := Y)))
    simp only [sub_zero, mul_one]
    gcongr


/-- A density bounded by `M` gives the measure domination used below. -/
theorem bounded_density {p : ℝ → ℝ} (hp : ∀ᵐ x ∂volume, p x ≤ M) :
    volume.withDensity (fun x => ENNReal.ofReal (p x)) ≤ ENNReal.ofReal M • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (hp.mono fun _ h => ENNReal.ofReal_le_ofReal h)

/-- A coordinate is tested against the true product distribution by integrating out
the other labels. They may have different marginal laws. -/
theorem coordinate_probability (hs : 0 < s) (ha : 0 < a) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hb : s ≤ b) (hM : 0 ≤ M) {V : (Fin (n+1) → ℝ) → ℝ} (hV : Measurable V)
    (μ : Fin (n+1) → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin (n+1))
    (hsupp : μ i (Icc 0 1)ᶜ = 0) (hden : μ i ≤ ENNReal.ofReal M • volume)
    (hreg : ∀ᵐ Y ∂Measure.pi (fun j => μ (i.succAbove j)), SliceRegular V s C L i Y) :
    Measure.pi μ (bad V s a b i) ≤ ENNReal.ofReal
      (M * (2 * (n+1 : ℝ) * b + 8 * (C + (n+1 : ℝ) * L) * s / a)) := by
  have mp := (measurePreserving_piFinSuccAbove μ i).symm
  have hmeas := measurable_bad hV s a b i
  rw [← mp.map_eq, Measure.map_apply mp.measurable hmeas,
    Measure.prod_apply_symm (mp.measurable hmeas), ENNReal.ofReal_mul hM]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M *
    ENNReal.ofReal (2 * (n+1 : ℝ) * b + 8 * (C + (n+1 : ℝ) * L) * s / a)) ?_).trans_eq ?_
  · filter_upwards [hreg] with Y hY
    rw [← measure_inter_conull hsupp]
    exact (hden _).trans (mul_le_mul_right (slice_volume hs ha hC hL hb hY) _)
  · simp

/-- Probability of *any* failing label, bounding arbitrary events covered by the
finite-difference test. Independence enters through `Measure.pi`. No independence
between tests, or between different choices of the step size, is necessary. -/
theorem product_probability (hs : 0 < s) (ha : 0 < a) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hb : s ≤ b) (hM : 0 ≤ M) {V : (Fin (n+1) → ℝ) → ℝ} (hV : Measurable V)
    (μ : Fin (n+1) → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ i, μ i (Icc 0 1)ᶜ = 0) (hden : ∀ i, μ i ≤ ENNReal.ofReal M • volume)
    (hreg : ∀ i, ∀ᵐ Y ∂Measure.pi (fun j => μ (i.succAbove j)), SliceRegular V s C L i Y)
    {E : Set (Fin (n+1) → ℝ)} (hE : E ⊆ ⋃ i, bad V s a b i) :
    Measure.pi μ E ≤ ENNReal.ofReal
      ((n+1 : ℝ) * M * (2 * (n+1 : ℝ) * b + 8 * (C + (n+1 : ℝ) * L) * s / a)) := by
  refine (measure_mono hE).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ =>
    coordinate_probability hs ha hC hL hb hM hV μ i (hsupp i) (hden i) (hreg i))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc (n+1 : ℝ) M, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n+1),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  push_cast
  rfl

end LinearZero.GapIntegral
