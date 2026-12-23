module

public import CountClt.RunProb
public import CountClt.Glue
public import CountClt.PointsLaw
import Mathlib.Tactic

/-! # Cuts in a row of blocks, for a second law

A Poisson sample with law ν, and the target f in the loss. In a row of k blocks on which ν agrees
with the law of f there is a cut, up to a probability of C exp(-c√k) (`exists_sideCuts`). This is
`run_prob` for the sample w' with law ν and the sample w that has the data of w' in the row and new
data with law f outside (`SameOn.couple`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ}

/-! ### Two laws that agree on a set -/

/-- ν and μ agree on the subsets of A. -/
def SameOn (A : Set ℝ) (ν μ : Measure ℝ) : Prop :=
  ∀ S, MeasurableSet S → S ⊆ A → ν.real S = μ.real S

theorem SameOn.mono {A B : Set ℝ} {ν μ : Measure ℝ} (h : SameOn A ν μ) (hB : B ⊆ A) :
    SameOn B ν μ := fun S hS hs => h S hS (hs.trans hB)

section law
variable {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {A : Set ℝ}

/-- The data in A have the same law. -/
theorem SameOn.law (h : SameOn A ν μ) (hA : MeasurableSet A) (r : ℝ≥0) {E : Set Batch}
    (hE : MeasurableSet[countField A] E) : poissonSample ν r E = poissonSample μ r E :=
  move_law ν μ r r measurable_id hA (fun S hS hs => by rw [h S hS hs]; rfl) hE

theorem SameOn.map (h : SameOn A ν μ) (hA : MeasurableSet A) (r : ℝ≥0) {Φ : Batch → ℝ}
    (hΦ : Measurable[countField A] Φ) : (poissonSample ν r).map Φ = (poissonSample μ r).map Φ := by
  have hm : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  ext E hE
  rw [Measure.map_apply hm hE, Measure.map_apply hm hE]
  exact h.law hA r (hΦ hE)

/-- Statistics of the data in A have the same mean. -/
theorem SameOn.mean (h : SameOn A ν μ) (hA : MeasurableSet A) (r : ℝ≥0) {Φ : Batch → ℝ}
    (hΦ : Measurable[countField A] Φ) :
    ∫ w, Φ w ∂poissonSample ν r = ∫ w, Φ w ∂poissonSample μ r := by
  have hm : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  have h1 (ρ : Measure ℝ) : ∫ w, Φ w ∂poissonSample ρ r = ∫ x, x ∂(poissonSample ρ r).map Φ :=
    (integral_map hm.aemeasurable aestronglyMeasurable_id).symm
  rw [h1, h1, h.map hA r hΦ]

/-- The data of the first sample in A, and of the second sample outside A. -/
def mix (A : Set ℝ) (ω : Batch × Batch) : Batch := glue ![A, Aᶜ] ![ω.1, ω.2]

theorem countIn_mix (A S : Set ℝ) (ω : Batch × Batch) :
    countIn S (mix A ω) = countIn (S ∩ A) ω.1 + countIn (S ∩ Aᶜ) ω.2 := by
  rw [mix, countIn_glue, Fin.sum_univ_two]; rfl

theorem measurable_mix (hA : MeasurableSet A) (T : Set ℝ) :
    @Measurable _ _ _ (countField T) (mix A) := by
  refine measurable_comap_iff.mpr (Measurable.of_eval fun S => ?_)
  change Measurable fun ω => countIn S.1 (mix A ω)
  simp only [countIn_mix]
  exact ((measurable_countIn (S.2.1.inter hA)).comp measurable_fst).add
    ((measurable_countIn (S.2.1.inter hA.compl)).comp measurable_snd)

/-- For a fixed second sample, only the data in A count. -/
theorem measurable_mix_left (hA : MeasurableSet A) (T : Set ℝ) (v : Batch) :
    @Measurable _ _ (countField A) (countField T) fun w => mix A (w, v) := by
  refine (@measurable_comap_iff _ _ _ (countField A) _ _ _).mpr ?_
  let _ : MeasurableSpace Batch := countField A
  refine Measurable.of_eval fun S => ?_
  change Measurable fun w => countIn S.1 (mix A (w, v))
  simp only [countIn_mix]
  exact (countIn_field (S.2.1.inter hA) inter_subset_right).add_const _

/-- **The coupling.** The sample `mix A` has law μ, if the first sample has a law that agrees with μ
on A. -/
theorem SameOn.couple (h : SameOn A ν μ) (hA : MeasurableSet A) (n : ℕ) :
    HasCounts ((poissonSample ν n).prod (poissonSample μ n)) (mix A) μ n := by
  refine ⟨measurable_mix hA _, fun E hE => ?_⟩
  have hE' : MeasurableSet (mix A ⁻¹' E) := measurable_mix hA _ hE
  have h1 : ((poissonSample ν n).prod (poissonSample μ n)) (mix A ⁻¹' E) =
      ((poissonSample μ n).prod (poissonSample μ n)) (mix A ⁻¹' E) := by
    rw [Measure.prod_apply_symm hE', Measure.prod_apply_symm hE']
    exact lintegral_congr fun v => h.law hA n (measurable_mix_left hA _ v hE)
  have hs : ∀ i, MeasurableSet ((![A, Aᶜ] : Fin 2 → Set ℝ) i) := by
    intro i; fin_cases i
    exacts [hA, hA.compl]
  have hd : Pairwise fun i j => Disjoint ((![A, Aᶜ] : Fin 2 → Set ℝ) i) (![A, Aᶜ] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    exacts [disjoint_compl_right, disjoint_compl_left]
  have hu : (⋃ i, (![A, Aᶜ] : Fin 2 → Set ℝ) i) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases hx : x ∈ A
    exacts [⟨0, hx⟩, ⟨1, hx⟩]
  rw [h1, ← glue_law μ n hs hd (E := E) (by
    rw [hu]; exact countField_mono (subset_univ _) _ hE),
    ← (measurePreserving_finTwoArrow (poissonSample μ n)).measure_preimage hE'.nullMeasurableSet]
  congr 1
  ext ω
  have : (![ω 0, ω 1] : Fin 2 → Batch) = ω := by
    ext1 i; fin_cases i <;> rfl
  simp only [mem_preimage, mix, MeasurableEquiv.finTwoArrow_apply, this]

end law

/-! ### Cuts -/

/-- κ is a cut in the middle half of the block [c,d). -/
def CutIn (f : ℝ → ℝ) (n : ℕ) (c d κ : ℝ) (w : Batch) : Prop :=
  Splits f n w c d κ ∧ (3*c + d)/4 ≤ κ ∧ κ ≤ (c + 3*d)/4

/-- In a row of k blocks of length about b there is a cut, up to a probability of C exp(-c√k). The
law ν of the data agrees with the law of f on the row, and it has a drift of at most D. -/
def SideCuts (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ D : ℝ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (y : ℕ → ℝ),
    (∀ j < k, IsBlock n b (y j) (y (j+1))) →
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f →
      (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      SameOn (Ico (y 0) (y k)) ν (densLaw f) →
      (poissonSample ν n).real {w | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ w} ≤
        C * Real.exp (-(c*√k))

theorem exists_sideCuts (h : H1Density f) (hK : HasCutter f) : ∃ b, 0 < b ∧ SideCuts f b := by
  have := h.prob
  obtain ⟨B, hB, hrun⟩ := run_prob h
  obtain ⟨b, p, G, τ, hb, hp, hC⟩ := hK B hB
  refine ⟨b, hb, fun D => ?_⟩
  obtain ⟨C, c, hC0, hc0, hrun⟩ := hrun b p G τ hb hp D
  refine ⟨C, c, hC0, hc0, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with n hC hn k y hy ν _ hν hD hs
  set A := Ico (y 0) (y k)
  have hA : MeasurableSet A := measurableSet_Ico
  let Q := (poissonSample ν n).prod (poissonSample (densLaw f) n)
  have hW' : HasCounts Q Prod.fst ν n := by
    refine ⟨?_, fun E hE => ?_⟩
    · exact fun E hE => measurable_fst (countField_le _ _ hE)
    · rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have he : ∀ ω : Batch × Batch, ∀ S, MeasurableSet S → S ⊆ A →
      countIn S ω.1 = countIn S (mix A ω) := by
    intro ω S _ hS
    rw [countIn_mix, inter_eq_left.mpr hS,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr hS)]
    simp [countIn]
  have h1 := hrun n hn hC k y hy ν hν hD Q (mix A) Prod.fst (hs.couple hA n) hW' he
  refine le_trans ?_ h1
  set F := {w : Batch | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ w}
  have h2 : (poissonSample ν n).real F = Q.real (Prod.fst ⁻¹' F) := by
    simp only [Measure.real, Q]
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  rw [h2]
  refine measureReal_mono fun ω hω j hj hgood => ?_
  obtain ⟨g1, -, g3⟩ := hgood
  have hbl := hy j hj
  have he' : ∀ S, MeasurableSet S → S ⊆ Ico (y j) (y (j+1)) →
      countIn S ω.1 = countIn S (mix A ω) := fun S hS hs => he ω S hS (hs.trans
    (Ico_subset_Ico (row_mono hy hb (Nat.zero_le _) hj.le) (row_mono hy hb hj le_rfl)))
  have h3 : (ω.1 ∈ G n (y j) (y (j+1))) = (mix A ω ∈ G n (y j) (y (j+1))) :=
    field_congr (α := Prop) ((@measurable_mem _ _ (countField _)).mpr (hC.event _ _ hbl)) he'
  have h4 : ω.1 ∈ G n (y j) (y (j+1)) := h3.symm ▸ g1
  exact hω j hj _ ⟨hC.cut _ _ hbl _ h4 g3, hC.middle _ _ hbl _ h4⟩

end OracleCount.CLT
