import RandomCuts.Limit
import BrownianRange.Main

/-! # Greedy splitting with M random candidates has one constant

Section 5 of oracle/entries/greedy.md, in the Brownian model, and Theorem 1 of
oracle/notes/random-candidates.md. The constant is at least the constant of the best partition. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open AlmostSure SharpRisk BrownianC
variable {M : ℕ} {w : ℝ → ℝ} {l : ℝ}

/-- The final bins of every round form a partition. -/
theorem greedy_part (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → a < c →
    ∃ B : Bins, PartOn a c B ∧ greedy w d V a c = ∑ e ∈ B, pinCost w e := by
  have one {a c : ℝ} (h : a < c) : ∃ B : Bins, PartOn a c B ∧ cost w a c = ∑ e ∈ B, pinCost w e :=
    ⟨{(a,c)}, PartOn.single h, by simp [pinCost, cost]⟩
  induction d with
  | zero => exact fun _ h => one h
  | succ d ih =>
    intro V a c hV h
    rw [greedy]
    rcases atBest_cases (Best w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · have hp := place_mem h (hV [] i)
      obtain ⟨P, hP, eP⟩ := ih (hV.below false) hp.1
      obtain ⟨Q, hQ, eQ⟩ := ih (hV.below true) hp.2
      exact ⟨P ∪ Q, hP.union hQ hp.1.le hp.2.le, by rw [eP, eQ, Finset.sum_union (hP.disjoint hQ)]⟩
    · exact one h

theorem opt_le_final {V : Tree (Fin M → ℝ)} (hV : Inside V) (hl : 0 < l) : pinOpt l w ≤ final w V 0 l :=
  le_ciInf fun d => by
    obtain ⟨B, hB, e⟩ := greedy_part (w := w) d hV hl
    rw [e]; exact pinOpt_le w hB

/-- Greedy splitting costs at least as much as the best partition. -/
theorem sharp_le_mean (hl : 0 < l) : sharpC * l ≤ meanCost M l := by
  have h1 := sharpC_le_pin wiener_brownian hl
  have i1 := pinOpt_integrable wiener_brownian l
  have hpath (W : Path) {V : Tree (Fin M → ℝ)} (hV : Inside V) :
      final (path (fun (t : ℝ≥0) (W : Path) => W t) W) V 0 l = final W V 0 l := by
    have := final_move (w := W) (w' := path (fun (t : ℝ≥0) (W : Path) => W t) W) (x := 0) (k := 0) hV hl
      fun t ht => by simp [path, Real.coe_toNNReal t ht.1]
    simpa using this
  have good : ∀ᵐ p : Path × Tree (Fin M → ℝ) ∂wiener.prod (cutLaw M), Inside p.2 :=
    Measure.quasiMeasurePreserving_snd.ae inside_ae
  have fm : Measurable fun p : Path × Tree (Fin M → ℝ) => final p.1 p.2 0 l :=
    final_meas measurable_fst measurable_snd measurable_const measurable_const
  have i2 : Integrable (fun p : Path × Tree (Fin M → ℝ) => final p.1 p.2 0 l) (wiener.prod (cutLaw M)) := by
    refine ⟨fm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (good.mono fun p hp => final_nonneg hp hl),
      lintegral_prod_symm _ fm.ennreal_ofReal.aemeasurable]
    exact total_lt hl
  refine h1.trans ?_
  have e := integral_fun_fst (μ := wiener) (ν := cutLaw M)
    (fun W : Path => pinOpt l (path (fun (t : ℝ≥0) (W : Path) => W t) W))
  rw [probReal_univ, one_smul] at e
  rw [← e, meanCost]
  refine integral_mono_ae (i1.comp_fst _) i2 (good.mono fun p hp => ?_)
  change pinOpt l _ ≤ final p.1 p.2 0 l
  rw [← hpath p.1 hp]
  exact opt_le_final hp hl

/-- **One constant for M random candidates.** In the Brownian model with slope one, let every bin get M
independent uniform candidate cuts, and let greedy splitting use the best of them as long as it lowers
the cost. The mean cost on [0,l], divided by l, converges as l → ∞. The limit is not below the
constant of the best partition, so it is positive. -/
theorem random_cuts_constant (hM : 1 ≤ M) :
    ∃ C, sharpC ≤ C ∧ Tendsto (fun l => meanCost M l / l) atTop (𝓝 C) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  obtain ⟨C, _, h⟩ := mean_converges m
  refine ⟨C, ge_of_tendsto h ?_, h⟩
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (le_div_iff₀ hl).mpr (sharp_le_mean hl)

/-- The constant C_M. -/
def greedyConst (M : ℕ) (hM : 1 ≤ M) : ℝ := (random_cuts_constant hM).choose

theorem greedyConst_spec (hM : 1 ≤ M) : 0.11826 < greedyConst M hM ∧
    Tendsto (fun l => meanCost M l / l) atTop (𝓝 (greedyConst M hM)) :=
  ⟨BrownianRange.sharpC_gt.trans_le (random_cuts_constant hM).choose_spec.1,
    (random_cuts_constant hM).choose_spec.2⟩

/-- Two candidates per bin. -/
example : ∃ C, sharpC ≤ C ∧ Tendsto (fun l => meanCost 2 l / l) atTop (𝓝 C) :=
  random_cuts_constant (by norm_num)

end OracleCount.RandomCuts
