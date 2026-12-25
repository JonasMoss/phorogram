module

public import Rigid.HardMin
public import CountClt.SideCuts
public import CountClt.PiecesCutter
public import CountClt.PiecesShell
import CountClt.RunProb
import Mathlib.Tactic

/-!
# Cuts in a part of the interval

`exists_row`: an interval [p,q] inside of U has a cut, up to a probability of
C exp(-c√(T(q-p))) with T = n^(1/3). The constants serve all densities with the same bounds. `exists_zoom_row` is the same
for a problem (f,n) that is a part of a problem (φ,N) in other units: the data of (f,n) in the part
and new data with law φ outside are a sample for (φ,N).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount OracleCount.CLT
  OracleCount.GeneralPilot OracleCount.AlmostSure
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid

variable {f φ : ℝ → ℝ} {n N : ℕ} {t s c d p q : ℝ}

/-- `exists_local_cuts` for any variable with the law of the counts. -/
theorem exists_cuts {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (f : ℝ → ℝ) (U : Set ℝ), Bounds f lo hi S → Continuous f → H1Density f →
        KinkedAt f κ Λ U → [IsProbabilityMeasure (densLaw f)] →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (W : Ω → Batch),
        HasCounts Q W (densLaw f) n →
      ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
        (∀ j < k, Icc (y j) (y (j+1)) ⊆ U) →
        Q.real {ω | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ (W ω)} ≤
          C * Real.exp (-(c*√k)) := by
  classical
  obtain ⟨B, hB, hrun⟩ := run_prob_two_unif hhi.le 0
  obtain ⟨b, p, G, τ, hb, hp, hK⟩ := exists_local_cutter (S := S) hlo hhi hκ hΛ hB
  obtain ⟨C, c, hC, hc, hr⟩ := hrun b p hb hp 0 le_rfl
  refine ⟨b, C, c, hb, hC, hc, ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with n hK hn f U hbd hf hd hU _ Ω _ Q _ W hW k y hy hyU
  have hK := hK f U hbd hf hd hU
  let A (_ : ℕ) (c d : ℝ) : Set Batch := if Icc c d ⊆ U then G f U n c d else univ
  have eA {c d : ℝ} (h : Icc c d ⊆ U) : A n c d = G f U n c d := ite_eq_left h
  have hev : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (A n c d) := by
    intro c d hbl
    by_cases h : Icc c d ⊆ U
    · rw [eA h]; exact hK.event c d hbl h
    · have : A n c d = univ := ite_eq_right h
      rw [this]; exact MeasurableSet.univ
  have h2f : densLaw f ≤ 2 • densLaw f := by rw [two_smul]; exact Measure.le_add_right le_rfl
  refine le_trans (measureReal_mono ?_) (hr n hn f hd hbd.high A hev k y hy (densLaw f) h2f
    (fun x _ => by simp) (fun j hj => by
      rw [eA (hyU j hj)]; exact hK.likely _ _ (hy j hj) (hyU j hj)) (densLaw f) h2f
    (fun x _ => by simp) Q W W hW hW fun _ _ _ _ => rfl)
  intro w hw j hj h
  have h1 : W w ∈ G f U n (y j) (y (j+1)) := eA (hyU j hj) ▸ h.1
  exact hw j hj _ ⟨hK.cut _ _ (hy j hj) (hyU j hj) _ h1 h.2.1,
    hK.middle _ _ (hy j hj) (hyU j hj) _ h1⟩

/-- **An interval in U has a cut.** -/
theorem exists_row {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (f : ℝ → ℝ) (U : Set ℝ), Bounds f lo hi S → Continuous f → H1Density f →
        KinkedAt f κ Λ U → [IsProbabilityMeasure (densLaw f)] →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (W : Ω → Batch),
        HasCounts Q W (densLaw f) n →
      ∀ p q, 0 ≤ p → q ≤ 1 → Icc p q ⊆ U → b ≤ (n:ℝ)^(1/3:ℝ)*(q-p) →
        Q.real {ω | ¬ ∃ τ, LocalCut f n (W ω) 0 1 p q τ} ≤
          C * Real.exp (-(c*√((n:ℝ)^(1/3:ℝ)*(q-p)))) := by
  obtain ⟨b, C, c, hb, hC, hc, h⟩ := exists_cuts (S := S) hlo hhi hκ hΛ
  refine ⟨b, C, c/√(2*b), hb, hC, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n h hn f U hbd hf hd hU _ Ω _ Q _ W hW p q hp hq
    hpq hl
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set T := (n:ℝ)^(1/3:ℝ)
  obtain ⟨K, ℓ, hK, e, h1, h2⟩ := exists_grid (x := p) (z := q) hb hT
    (by rw [div_le_iff₀ hT]; linarith)
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) h1
  rw [div_le_iff₀ hT] at h1
  rw [← mul_div_assoc, le_div_iff₀ hT] at h2
  let y (j : ℕ) : ℝ := p + j*ℓ
  have hy (j : ℕ) (hj : j < K) : p ≤ y j ∧ y (j+1) = y j + ℓ ∧ y (j+1) ≤ q := by
    refine ⟨le_add_of_nonneg_right (by positivity), by simp only [y]; push_cast; ring, ?_⟩
    rw [← e]
    simp only [y]
    gcongr
    exact_mod_cast hj
  have h3 := h f U hbd hf hd hU Q W hW K y (fun j hj => by
    obtain ⟨h4, h5, h6⟩ := hy j hj
    refine ⟨hp.trans h4, h6.trans hq, ?_, ?_⟩
    · change b ≤ T*_
      rw [h5, add_sub_cancel_left]; linarith
    · change T*_ ≤ _
      rw [h5, add_sub_cancel_left]; linarith)
    fun j hj => (Icc_subset_Icc (hy j hj).1 (hy j hj).2.2).trans hpq
  refine (measureReal_mono ?_).trans (h3.trans ?_)
  · intro ω hω j hj κ hk
    obtain ⟨h4, h5, h6⟩ := hy j hj
    refine hω ⟨κ, ⟨h4.trans_lt hk.1.1.1, hk.1.1.2.trans_le h6⟩, fun a b' ha hap hqb hb' => ?_⟩
    exact hk.1.2 a b' ha (hap.trans h4) (h6.trans hqb) hb'
  · have h7 : T*(q-p) ≤ 2*b*K := by
      have : q - p = K*ℓ := by linarith
      rw [this]; nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
    have h8 : √(T*(q-p))/√(2*b) ≤ √K := by
      rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul (Nat.cast_nonneg K)]
      exact Real.sqrt_le_sqrt (h7.trans (le_of_eq (mul_comm _ _)))
    have h9 : c/√(2*b)*√(T*(q-p)) = c*(√(T*(q-p))/√(2*b)) := by ring
    rw [h9]
    gcongr

/-- The identity has the counts of the sample. -/
theorem hasCounts_id (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    HasCounts (poissonSample μ n) id μ n :=
  ⟨fun _ hE => countField_le _ _ hE, fun _ _ => rfl⟩

/-- **The coupling.** The data of (f,n) in a part, in other units, and new data outside. -/
theorem zoom_couple (h : Zoomed f φ n N t s c d) (hf : H1Density f) (hφ : H1Density φ)
    [IsProbabilityMeasure (densLaw f)] [IsProbabilityMeasure (densLaw φ)] :
    HasCounts ((poissonSample (densLaw f) n).prod (poissonSample (densLaw φ) N))
      (fun ω => mix (Ico (t+s*c) (t+s*d)) (zoom t s ω.1, ω.2)) (densLaw φ) N := by
  set A := Ico (t+s*c) (t+s*d)
  have hA : MeasurableSet A := measurableSet_Ico
  have hz : Measurable fun ω : Batch × Batch => (zoom t s ω.1, ω.2) :=
    ((zoom_meas t s).comp measurable_fst).prodMk measurable_snd
  have hm := (measurable_mix hA (Ico (0:ℝ) 1)).comp hz
  have h1 : SameOn A (densLaw φ) (densLaw φ) := fun _ _ _ => rfl
  have h2 := h1.couple hA N
  refine ⟨hm, fun E hE => ?_⟩
  rw [← h2.2 E hE]
  have e1 : MeasurableSet ((fun ω : Batch × Batch => mix A (zoom t s ω.1, ω.2)) ⁻¹' E) := hm hE
  have e2 : MeasurableSet (mix A ⁻¹' E) := h2.1 hE
  rw [Measure.prod_apply_symm e1, Measure.prod_apply_symm e2]
  refine lintegral_congr fun v => ?_
  have h3 : MeasurableSet[countField A] ((fun w => mix A (w, v)) ⁻¹' E) :=
    measurable_mix_left hA _ v hE
  have h4 := h.law hf hφ (Φ := fun w => w ∈ (fun w => mix A (w, v)) ⁻¹' E)
    ((@measurable_mem _ _ (countField A)).mpr h3)
  have h5 := congrArg (fun m => m {True}) h4
  have h6 : Measurable fun w => w ∈ (fun w => mix A (w, v)) ⁻¹' E :=
    (measurable_mem.mpr (countField_le _ _ h3))
  rw [Measure.map_apply (h6.comp (zoom_meas t s)) (measurableSet_singleton _),
    Measure.map_apply h6 (measurableSet_singleton _)] at h5
  convert h5 using 2 <;> · ext w; simp

/-- **Cuts in a part, in other units.** -/
theorem exists_zoom_row {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ b C c' : ℝ, 0 < b ∧ 0 < C ∧ 0 < c' ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f φ : ℝ → ℝ) (n : ℕ) (t s c d : ℝ) (U : Set ℝ), Zoomed f φ n N t s c d → H1Density f →
        Bounds φ lo hi S → Continuous φ → H1Density φ → KinkedAt φ κ Λ U →
      ∀ p q, c ≤ p → p < q → q ≤ d → Icc (t+s*p) (t+s*q) ⊆ U → b ≤ (N:ℝ)^(1/3:ℝ)*(s*(q-p)) →
        (poissonSample (densLaw f) n).real {w | ¬ ∃ τ, LocalCut f n w c d p q τ} ≤
          C * Real.exp (-(c'*√((N:ℝ)^(1/3:ℝ)*(s*(q-p))))) := by
  obtain ⟨b, C, c', hb, hC, hc, h⟩ := exists_row (S := S) hlo hhi hκ hΛ
  refine ⟨b, C, c', hb, hC, hc, ?_⟩
  filter_upwards [h] with N h f φ n t s c d U hz hf hbd hφ hd hU p q hcp hpq hqd hsub hl
  have := hf.prob
  have := hd.prob
  have hm := (zoom_mono (t := t) hz.pos).monotone
  have e : t + s*q - (t + s*p) = s*(q-p) := by ring
  have h1 := h φ U hbd hφ hd hU _ _ (zoom_couple hz hf hd) (t+s*p) (t+s*q)
    (hz.low'.trans (hm hcp)) ((hm hqd).trans hz.high') hsub (by rwa [e])
  rw [e] at h1
  refine le_trans ?_ h1
  set A := Ico (t+s*c) (t+s*d)
  set F := {w : Batch | ¬ ∃ τ, LocalCut f n w c d p q τ}
  have h2 : (poissonSample (densLaw f) n).real F = ((poissonSample (densLaw f) n).prod
      (poissonSample (densLaw φ) N)).real (Prod.fst ⁻¹' F) := by
    simp only [Measure.real]
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  rw [h2]
  refine measureReal_mono fun ω hω => ?_
  rintro ⟨τ, hτ⟩
  refine hω ⟨_, hτ.back hz hpq fun S _ hS => ?_⟩
  rw [countIn_mix, inter_eq_left.mpr hS,
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr hS)]
  simp [countIn]

end Rigid
