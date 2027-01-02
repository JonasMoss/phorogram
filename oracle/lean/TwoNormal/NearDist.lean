module

public import TwoNormal.NearLimit
import Mathlib.Tactic

/-!
# One distance for most samples

`near_full` gives a distance `ρ` that depends on the sample. For fixed `n` one distance is enough
for most samples (`one_dist`), as for `CantorBins.Stair.one_dist`. So both counts of all densities
close to `g` are close to `V` in `L²`, for samples from `g` (`near_sq`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Near
open TameBins CantorBins
open TameBins.Gap (IsBest cells)

variable {n C : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {ρ ρ' : ℝ}

theorem weaken (h : Tilted g ρ f) (hd : ρ ≤ ρ') : Tilted g ρ' f :=
  ⟨h.density, h.domain, fun x hx => (h.close x hx).trans hd, h.slope, fun S hS => by
    obtain ⟨κ, δ, h0, h1⟩ := h.flat S hS
    exact ⟨κ, δ, h0, fun x hx => (h1 x hx).trans (by gcongr)⟩⟩

/-- A density close to `g` is positive on [0,1], so null sets of its samples are null sets for
`g`. -/
theorem ac (hf : Tilted g (1 / 8) f) (hg : Density g) (hD : IsDomain g (Icc 0 1))
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 4 ≤ g x) (n : ℕ) : samples g n ≪ samples f n := by
  have := hg.prob
  have := hf.density.prob
  refine Stair.pi_ac (Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_) n
  rw [law, withDensity_apply _ hS, setLIntegral_eq_zero_iff hS hf.density.meas.ennreal_ofReal] at h0
  rw [law, withDensity_apply _ hS, setLIntegral_eq_zero_iff hS hg.meas.ennreal_ofReal]
  filter_upwards [h0] with x h1 hx
  have h3 := ENNReal.ofReal_eq_zero.1 (h1 hx)
  have h4 : x ∉ Icc (0 : ℝ) 1 := fun hI => by
    have := abs_le.1 (hf.close x hI)
    linarith [hl x hI, this.1]
  rw [hD.support x h4]; simp

/-- From a distance for each sample to one distance for most samples. -/
theorem one_dist (hg : Density g) {Bad : (ℝ → ℝ) → Set (Fin n → ℝ)}
    (hm : ∀ f, Tilted g (1 / 8) f → NullMeasurableSet (Bad f) (samples g n))
    (h : ∀ᵐ X ∂samples g n, ∃ ρ : ℝ, 0 < ρ ∧ ∀ f, Tilted g ρ f → X ∉ Bad f) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ∀ f, Tilted g ρ f → (samples g n).real (Bad f) ≤ κ := by
  have := hg.prob_samples n
  by_contra! h1
  have b0 (k : ℕ) : (0 : ℝ) < 1 / 8 * (1 / ((k : ℝ) + 1)) := by positivity
  have b1 (k : ℕ) : 1 / 8 * (1 / ((k : ℝ) + 1)) ≤ 1 / 8 := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  choose f hf hb using fun k => h1 _ (b0 k) (b1 k)
  have hm' (k) : NullMeasurableSet (Bad (f k)) (samples g n) := hm _ (weaken (hf k) (b1 k))
  let T (j : ℕ) : Set (Fin n → ℝ) := ⋃ k, Bad (f (j + k))
  have hT := tendsto_measure_iInter_atTop (μ := samples g n) (s := T)
    (fun j => NullMeasurableSet.iUnion fun k => hm' _)
    (fun i j hij => iUnion_subset fun k => subset_iUnion_of_subset (j - i + k) (by
      rw [← add_assoc, Nat.add_sub_cancel' hij])) ⟨0, measure_ne_top _ _⟩
  have h0 : samples g n (⋂ j, T j) = 0 := by
    refine measure_mono_null (fun X hX => ?_) (ae_iff.1 h)
    simp only [mem_ofPred_eq]
    rintro ⟨ρ, h2, h3⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt h2
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hX j)
    refine h3 _ (weaken (hf (j + k)) (le_trans ?_ hj.le)) hk
    have a1 : 1 / (((j + k : ℕ) : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      push_cast
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have a2 : 0 < 1 / (((j + k : ℕ) : ℝ) + 1) := by positivity
    linarith
  rw [h0] at hT
  obtain ⟨j, hj⟩ := (hT.eventually_lt_const (ENNReal.ofReal_pos.2 hκ)).exists
  have h2 : samples g n (Bad (f j)) < ENNReal.ofReal κ :=
    (measure_mono (subset_iUnion_of_subset 0 (by simp))).trans_lt hj
  exact lt_asymm (hb j) (by
    rw [measureReal_def]; exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h2)

/-- The integral over a small set is small. -/
theorem small_set {μ : Measure (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} (h : Integrable φ μ) {ε : ℝ}
    (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ ∀ S, μ S ≤ ENNReal.ofReal κ → ∫ X in S, φ X ∂μ < ε := by
  have h1 := h.tendsto_setIntegral_nhds_zero (l := comap μ (𝓝 0)) (s := id) tendsto_comap
  obtain ⟨a, a0, ha⟩ := ((ENNReal.nhds_zero_basis.comap μ).eventually_iff).1
    (h1.eventually_lt_const hε)
  obtain ⟨b, b0, hb⟩ := ENNReal.lt_iff_exists_real_btwn.1 a0
  exact ⟨b, ENNReal.ofReal_pos.1 hb.1, fun S hS => ha (show μ S < a from hS.trans_lt hb.2)⟩

theorem least_le_greatest (f : ℝ → ℝ) (X : Fin n → ℝ) :
    least f (Icc 0 1) X ≤ greatest f (Icc 0 1) X := by
  rcases (best f (Icc 0 1) X).eq_empty_or_nonempty with h | ⟨c, h⟩
  · simp [greatest, least, h]
  · exact (least_le h).trans (le_greatest h)

theorem cast_ae {μ : Measure (Fin n → ℝ)} {T : (Fin n → ℝ) → ℕ} (h : AEMeasurable T μ) :
    AEMeasurable (fun X => (T X : ℝ)) μ :=
  (measurable_of_countable ((↑) : ℕ → ℝ)).comp_aemeasurable h

theorem count_mem {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {T : (Fin n → ℝ) → ℕ}
    (h : AEMeasurable T μ) (hT : ∀ X, T X ≤ n) : MemLp (fun X => (T X : ℝ)) 2 μ :=
  MemLp.of_bound (cast_ae h).aestronglyMeasurable n (ae_of_all _ fun X => by simpa using hT X)

/-- **Both counts of `f` are close to `V` in `L²`**, for samples from `g`. -/
theorem near_sq (hg : Density g) (hD : IsDomain g (Icc 0 1)) (hP : Pieces g C)
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 4 ≤ g x) (hn : 0 < n) {V : (Fin n → ℝ) → ℝ}
    (hV : MemLp V 2 (samples g n)) {e : ℝ} (he : 0 < e) (hF : Fits g n (10 * (C + 1)) V e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ∀ f, Tilted g ρ f →
      ∫ X, ((least f (Icc 0 1) X : ℝ) - V X) ^ 2 ∂samples g n ≤ 2 * e * n ∧
      ∫ X, ((greatest f (Icc 0 1) X : ℝ) - V X) ^ 2 ∂samples g n ≤ 2 * e * n := by
  have := hg.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ := samples g n
  obtain ⟨E, hE, hE2, hfit⟩ := hF
  have hVi := hV.integrable_sq
  let φ (X : Fin n → ℝ) : ℝ := 2 * (n : ℝ) ^ 2 + 2 * V X ^ 2
  have hφ : Integrable φ μ := (integrable_const _).add (hVi.const_mul 2)
  obtain ⟨κ, hκ, hsm⟩ := small_set hφ (mul_pos he hn')
  let Bad (f : ℝ → ℝ) : Set (Fin n → ℝ) := {X | (least f (Icc 0 1) X : ℝ) < V X - E X} ∪
    {X | V X + E X < greatest f (Icc 0 1) X}
  have mV := hV.aestronglyMeasurable.aemeasurable
  have mE := hE.aestronglyMeasurable.aemeasurable
  have m1 (f) (hf : Tilted g (1 / 8) f) : AEMeasurable (least f (Icc 0 1)) μ :=
    (aemeasurable_least hf.density hf.domain n).mono_ac (ac hf hg hD hl n)
  have m2 (f) (hf : Tilted g (1 / 8) f) : AEMeasurable (greatest f (Icc 0 1)) μ :=
    (aemeasurable_greatest hf.density hf.domain n).mono_ac (ac hf hg hD hl n)
  obtain ⟨ρ, r0, r1, hρ⟩ := one_dist hg (Bad := Bad) (κ := κ) (fun f hf =>
      (nullMeasurableSet_lt (cast_ae (m1 f hf)) (mV.sub mE)).union
        (nullMeasurableSet_lt (mV.add mE) (cast_ae (m2 f hf)))) (by
    filter_upwards [ae_mem hg hD n, hfit] with X hX hs
    obtain ⟨ρ, r0, h1⟩ := near_full hg hP hn X
    refine ⟨ρ, r0, fun f hf hb => ?_⟩
    have h2 {c : List ℕ} (hc : c ∈ best f (Icc 0 1) X) :
        -E X ≤ (c.length : ℝ) - V X ∧ (c.length : ℝ) - V X ≤ E X := by
      obtain ⟨s, k1, k2, k3⟩ := h1 f hf c hc
      have k4 := hs s k1 (k3.trans (by exact_mod_cast (by omega : 6 * (C + 1) ≤ 10 * (C + 1))))
      rw [k2] at k4
      exact abs_le.1 k4
    have hne := best_nonempty hf.density hf.domain hX
    obtain ⟨c, c1, c2⟩ := exists_least hne
    obtain ⟨c', c3, c4⟩ := exists_greatest hne
    have a1 := (h2 c1).1
    have a2 := (h2 c3).2
    rw [c2] at a1
    rw [c4] at a2
    rcases hb with hb | hb <;> simp only [mem_ofPred_eq] at hb <;> linarith) hκ
  refine ⟨ρ, r0, r1, fun f hf => ?_⟩
  have hf' := weaken hf r1
  set S := toMeasurable μ (Bad f)
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS1 : μ S ≤ ENNReal.ofReal κ := by
    rw [measure_toMeasurable]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hκ.le).2 (hρ f hf)
  have key {T : (Fin n → ℝ) → ℕ} (hT : AEMeasurable T μ) (hTn : ∀ X, T X ≤ n)
      (h : ∀ X ∉ Bad f, |(T X : ℝ) - V X| ≤ E X) :
      ∫ X, ((T X : ℝ) - V X) ^ 2 ∂μ ≤ 2 * e * n := by
    have i1 := hE.integrable_sq
    have i2 := hφ.indicator hS
    refine (integral_mono ((count_mem hT hTn).sub hV).integrable_sq (i1.add i2) fun X => ?_).trans ?_
    · simp only [Pi.sub_apply, Pi.add_apply]
      have a1 : (T X : ℝ) ≤ n := by exact_mod_cast hTn X
      have a2 : (0 : ℝ) ≤ T X := Nat.cast_nonneg _
      by_cases hX : X ∈ S
      · rw [indicator_of_mem hX]
        simp only [φ]
        nlinarith [sq_nonneg ((T X : ℝ) + V X), sq_nonneg (E X)]
      · rw [indicator_of_notMem hX, add_zero]
        exact sq_le_sq' (abs_le.1 (h X fun h => hX (subset_toMeasurable _ _ h))).1
          (abs_le.1 (h X fun h => hX (subset_toMeasurable _ _ h))).2
    · simp only [Pi.add_apply]
      rw [integral_add i1 i2, integral_indicator hS]
      linarith [hsm S hS1]
  have out {X : Fin n → ℝ} (hX : X ∉ Bad f) : V X - E X ≤ least f (Icc 0 1) X ∧
      (least f (Icc 0 1) X : ℝ) ≤ greatest f (Icc 0 1) X ∧
        (greatest f (Icc 0 1) X : ℝ) ≤ V X + E X := by
    simp only [Bad, mem_union, mem_ofPred_eq, not_or, not_lt] at hX
    exact ⟨hX.1, by exact_mod_cast least_le_greatest f X, hX.2⟩
  have gn := Stair.greatest_le (n := n) f (Icc 0 1)
  exact ⟨key (m1 f hf') (fun X => (least_le_greatest f X).trans (gn X)) fun X hX => by
      obtain ⟨a1, a2, a3⟩ := out hX
      rw [abs_le]; constructor <;> linarith,
    key (m2 f hf') gn fun X hX => by
      obtain ⟨a1, a2, a3⟩ := out hX
      rw [abs_le]; constructor <;> linarith⟩

end TwoNormal.Near
