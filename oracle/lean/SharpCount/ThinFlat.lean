module

public import SharpCount.ThinRegion
public import SharpCount.RegionFlat

/-! # Few up-crossings outside the good region (Lemma 4)

Section 3.2 of `oracle/notes/sharp-count-lean.md`. The thin part is outside all chosen intervals.
The flat part consists of the pieces with a small slope. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

open Classical in
/-- The pieces with slope at least c in absolute value. -/
def steepPieces (I : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (c : ℝ) : Finset (ℝ × ℝ) :=
  I.filter fun p => c ≤ |a p|

open Classical in
/-- The other pieces. -/
def flatPieces (I : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (c : ℝ) : Finset (ℝ × ℝ) :=
  I.filter fun p => ¬ c ≤ |a p|

/-- **Lemma 4.** First θ, which decides the cover s and the bound lo. Then c₀ and ς₀. The good
region is the union of the steep pieces. The bound holds for every excess e. -/
theorem thin_flat (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ θ : ℝ, 0 < θ ∧
    ∀ (s : Finset (ℝ × ℝ)) (lo : ℝ), 0 < lo → Family s → (∀ x ∈ cover s, lo ≤ f x) →
    volume.real (posSet f \ cover s) ≤ θ →
    ∃ c₀ ς₀ C : ℝ, 0 < c₀ ∧ 0 < ς₀ ∧ 0 < C ∧ ∀ c ≤ c₀, ∀ (I : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ),
    Family I → cover I = cover s → ∑ p ∈ I, ∫ x in p.1..p.2, |deriv f x - a p| ≤ ς₀ →
    ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      (∫ X, V X ∂sampleLaw f n) ≤ ε*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (ups X B (cover (steepPieces I a c))ᶜ:ℝ) ≤ V X + C*e*(n:ℝ)^(2/3:ℝ) := by
  classical
  obtain ⟨θ, hθ, hthin⟩ := thin_region h (half_pos hε)
  refine ⟨θ, hθ, fun s lo hlo hs hf hsθ => ?_⟩
  have h1 := hthin (cover s) (cover_closed s) (cover_frontier s) hsθ
  obtain ⟨κ, C, hκ, hC, hflat⟩ := flat_region hlo (half_pos hε)
  obtain ⟨F, hF⟩ := density_bound h
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F := fun x hx => (ext_eq (f := f) hx).symm.trans_le (hF x)
  have hF0 : 0 ≤ F := (h.dens.nonneg 0).trans (hF 0)
  let M := F/√(κ/2)
  have hM : 0 ≤ M := by positivity
  refine ⟨κ/(4*(M+1)), κ/(4*(M+1)), ε/2 + C, by positivity, by positivity, by positivity, ?_⟩
  intro c hc I a hI hIs hς
  have hsub : cover (flatPieces I a c) ⊆ cover s := by
    rw [← hIs]
    intro x hx
    obtain ⟨p, hp, h2⟩ := mem_cover.mp hx
    exact mem_cover.mpr ⟨p, (Finset.mem_filter.mp hp).1, h2⟩
  have hIf : Family (flatPieces I a c) := hI.filter _
  have hrisk : (∫ x in cover (flatPieces I a c), (f x * |deriv f x|)^(2/3:ℝ)) ≤ κ := by
    refine (flat_risk h hF' hIf (a := a) (c := κ/(4*(M+1))) (ς := κ/(4*(M+1))) (by positivity)
      (half_pos hκ) (fun p hp => ?_) ?_).trans ?_
    · exact (not_le.mp (Finset.mem_filter.mp hp).2).le.trans hc
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p hp _ => ?_).trans hς
      exact intervalIntegral.integral_nonneg (hI.mem p hp).2.1.le fun _ _ => abs_nonneg _
    · change κ/2 + M*(κ/(4*(M+1)) + κ/(4*(M+1))) ≤ κ
      have h2 : M*(κ/(4*(M+1)) + κ/(4*(M+1))) ≤ κ/2 := by
        rw [← two_mul, ← mul_assoc, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  filter_upwards [h1, hflat f h _ hIf (fun x hx => hf x (hsub hx)) hrisk]
    with n ⟨V₁, p1, i1, m1, b1⟩ ⟨V₂, p2, i2, m2, b2⟩
  refine ⟨fun X => V₁ X + V₂ X, fun X => add_nonneg (p1 X) (p2 X), i1.add i2, ?_, ?_⟩
  · rw [integral_add i1 i2]; linarith
  · filter_upwards [b1, b2] with X h2 h3 B e hB
    have h4 : (cover (steepPieces I a c))ᶜ ⊆ (cover s)ᶜ ∪ cover (flatPieces I a c) := by
      intro x hx
      by_cases h5 : x ∈ cover s
      · rw [← hIs] at h5
        obtain ⟨p, hp, h6⟩ := mem_cover.mp h5
        refine .inr (mem_cover.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, fun h7 => hx ?_⟩, h6⟩)
        exact mem_cover.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h7⟩, h6⟩
      · exact .inl h5
    have h5 := ((ups_sub X B).mono h4).trans ((ups_sub X B).union _ _)
    have h6 := h2 B e hB
    have h7 := (h3 B e hB).1
    linarith

/-- The up-crossings outside a fixed cover, in the mean, for all partitions of excess one. -/
theorem thin_cover_mean (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (ℝ × ℝ)) (lo : ℝ), 0 < lo ∧ Family s ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧ (∀ x ∈ cover s, lo ≤ f x) ∧
      ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
        Integrable V (sampleLaw f n) ∧ (∫ X, V X ∂sampleLaw f n) ≤ ε*(n:ℝ)^(2/3:ℝ) ∧
        ∀ᵐ X ∂sampleLaw f n, ∀ B, Excess f X B 1 → (ups X B (cover s)ᶜ:ℝ) ≤ V X := by
  obtain ⟨θ, hθ, hthin⟩ := thin_region h (half_pos hε)
  obtain ⟨s, lo, hlo, hs, hsep, hf, hsθ⟩ := exists_thin_cover h hθ
  refine ⟨s, lo, hlo, hs, hsep, hf, ?_⟩
  have := h.prob
  filter_upwards [hthin (cover s) (cover_closed s) (cover_frontier s) hsθ]
    with n ⟨V, p1, i1, m1, b1⟩
  have hc : 0 ≤ ε/2*(n:ℝ)^(2/3:ℝ) := by positivity
  refine ⟨fun X => V X + ε/2*(n:ℝ)^(2/3:ℝ), fun X => add_nonneg (p1 X) hc,
    i1.add (integrable_const _), ?_, ?_⟩
  · rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith
  · filter_upwards [b1] with X h1 B hB
    have := h1 B 1 hB
    rwa [mul_one] at this

/-- An almost sure bound with a small mean gives an event of large probability. -/
theorem event_of_mean {n : ℕ} [IsProbabilityMeasure (sampleLaw f n)] {V : (Fin n → ℝ) → ℝ}
    {P : (Fin n → ℝ) → Prop} {m M δ : ℝ} (h0 : ∀ X, 0 ≤ V X) (hi : Integrable V (sampleLaw f n))
    (hm : (∫ X, V X ∂sampleLaw f n) ≤ m) (hM : 0 < M) (hδ : m ≤ δ*M)
    (hP : ∀ᵐ X ∂sampleLaw f n, V X ≤ M → P X) : ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, P X := by
  let N := toMeasurable (sampleLaw f n) {X | ¬ (V X ≤ M → P X)}
  let D := toMeasurable (sampleLaw f n) {X | M ≤ V X}
  have hN : (sampleLaw f n).real N = 0 := by
    rw [measureReal_def, measure_toMeasurable]
    exact congrArg ENNReal.toReal (ae_iff.mp hP)
  have hD : (sampleLaw f n).real D ≤ δ := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hi M
    have h2 : (sampleLaw f n).real D = (sampleLaw f n).real {X | M ≤ V X} := by
      rw [measureReal_def, measure_toMeasurable, measureReal_def]
    rw [h2]
    refine le_of_mul_le_mul_left ?_ hM
    linarith
  refine ⟨(N ∪ D)ᶜ, ((measurableSet_toMeasurable _ _).union
    (measurableSet_toMeasurable _ _)).compl, ?_, fun X hX => ?_⟩
  · rw [compl_compl]
    exact (measureReal_union_le _ _).trans (by linarith)
  · rw [mem_compl_iff, mem_union, not_or] at hX
    have h1 : V X ≤ M → P X := by
      by_contra h2; exact hX.1 (subset_toMeasurable _ _ h2)
    exact h1 (le_of_lt (not_le.mp fun h2 => hX.2 (subset_toMeasurable _ _ h2)))

/-- **Few up-crossings on the thin region.** For every ε and δ there are finitely many disjoint
closed intervals in {f > 0} such that, for large n and up to probability δ, every partition of
excess one has at most ε n^{2/3} up-crossings outside them. -/
theorem thin_cover (h : H1Density f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (s : Finset (ℝ × ℝ)) (lo : ℝ), 0 < lo ∧ Family s ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧ (∀ x ∈ cover s, lo ≤ f x) ∧
      ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
        (sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, ∀ B, Excess f X B 1 →
          (ups X B (cover s)ᶜ:ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨s, lo, hlo, hs, hsep, hf, hn⟩ := thin_cover_mean h (mul_pos hδ hε)
  refine ⟨s, lo, hlo, hs, hsep, hf, ?_⟩
  have := h.prob
  filter_upwards [hn, eventually_gt_atTop 0] with n ⟨V, p1, i1, m1, b1⟩ hn0
  exact event_of_mean p1 i1 m1 (by positivity) (by rw [mul_assoc])
    (b1.mono fun X h1 h2 B hB => (h1 B hB).trans h2)

end OracleCount.SharpCount
