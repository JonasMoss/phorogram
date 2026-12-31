import RandomCuts.EarlyLimit
import RandomCuts.Main

/-! # One random cut per bin: stopping early is safe above 0.455, pruning by price is not below 3.69

Section 3 of oracle/entries/fitted-trees.md, Theorem 2 of oracle/notes/raw-trees.md and Theorem 5(b) of
oracle/notes/grow-and-prune.md, in the Brownian model. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open AlmostSure SharpRisk BrownianC
variable {w : ℝ → ℝ} {l t : ℝ}

/-- The seen gains at all nodes. -/
def gains (w : ℝ → ℝ) (V : Tree ℝ) (a c : ℝ) : List Bool → ℝ := fun v => gainAt w v V a c

/-- The true cost when stopping early at the price t and never for another reason. -/
def earlyCost (t : ℝ) (w : ℝ → ℝ) (V : Tree ℝ) (a c : ℝ) : ℝ := limUnder atTop fun d => run (early t) w d V a c

/-- The bins of a rule form a partition. -/
theorem run_part (R : Rule) (w : ℝ → ℝ) (d : ℕ) : ∀ {V : Tree ℝ} {a c : ℝ}, In V → a < c →
    ∃ B : Bins, PartOn a c B ∧ run R w d V a c = ∑ e ∈ B, pinCost w e := by
  have one {a c : ℝ} (h : a < c) : ∃ B : Bins, PartOn a c B ∧ cost w a c = ∑ e ∈ B, pinCost w e :=
    ⟨{(a,c)}, PartOn.single h, by simp [pinCost, cost]⟩
  induction d with
  | zero => exact fun _ h => one h
  | succ d ih =>
    intro V a c hV h
    rw [run]
    split_ifs
    · have hp := place_mem h (hV [])
      obtain ⟨P, hP, eP⟩ := ih (hV.below false) hp.1
      obtain ⟨Q, hQ, eQ⟩ := ih (hV.below true) hp.2
      exact ⟨P ∪ Q, hP.union hQ hp.1.le hp.2.le, by rw [eP, eQ, Finset.sum_union (hP.disjoint hQ)]⟩
    · exact one h

/-- The price rule keeps a tree with the largest total of gain minus t, among all trees with fewer than d
levels of cuts. A tree of cuts contains all ancestors of its nodes. -/
theorem price_optimal (t : ℝ) (w : ℝ → ℝ) (d : ℕ) {V : Tree ℝ} {a c : ℝ} (hV : In V) (h : a < c) :
    PricedTree.Pruned (cutSet (price t) d (gains w V a c)) ∧
      (∀ v ∈ cutSet (price t) d (gains w V a c), v.length < d) ∧
    IsGreatest {x | ∃ A : Finset (List Bool), PricedTree.Pruned A ∧ (∀ v ∈ A, v.length < d) ∧
      x = ∑ v ∈ A, (gains w V a c v - t)} (∑ v ∈ cutSet (price t) d (gains w V a c), (gains w V a c v - t)) := by
  have pos (v) : 0 ≤ gains w V a c v := by rw [gains, gainAt_eq w v hV h]; positivity
  refine ⟨(cut_tree _ d _).1, (cut_tree _ d _).2, ?_⟩
  rw [price_best d pos, score]
  have := PricedTree.gain_greatest t d fun v => √(gains w V a c v)
  simpa only [PricedTree.total, Real.sq_sqrt (pos _)] using this

/-- The true cost is a function of the set of cuts. -/
theorem run_sum (R : Rule) (w : ℝ → ℝ) (d : ℕ) {V : Tree ℝ} {a c : ℝ} (hV : In V) (h : a < c) :
    run R w d V a c = cost w a c + ∑ v ∈ cutSet R d (gains w V a c),
      (noiseAt w v V a c^2 - bent v V (c-a)^2) := by
  have e : gains w V a c = view V (c-a) fun v => noiseAt w v V a c := funext fun v => gainAt_eq w v hV h
  rw [run_eq R w d hV h, excess_sum R d _ hV (sub_pos.mpr h).le, e, cost]; ring

theorem opt_le_run {R : Rule} (hR : R.Meas) (hl : 0 < l) (d : ℕ) :
    sharpC * l ≤ ∫ p : Path × Tree ℝ, run R p.1 d p.2 0 l ∂wiener.prod cuts := by
  have i1 := pinOpt_integrable wiener_brownian l
  have e := integral_fun_fst (μ := wiener) (ν := cuts)
    (fun W : Path => pinOpt l (path (fun (t : ℝ≥0) (W : Path) => W t) W))
  rw [probReal_univ, one_smul] at e
  refine (sharpC_le_pin wiener_brownian hl).trans ?_
  rw [← e]
  refine integral_mono_ae (i1.comp_fst _) (run_mean hR d hl).1 ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae in_ae] with p hp
  obtain ⟨B, hB, eB⟩ := run_part R p.1 d hp hl
  change pinOpt l _ ≤ run R p.1 d p.2 0 l
  rw [eB]
  refine (pinOpt_le _ hB).trans_eq (Finset.sum_congr rfl fun b hb => ?_)
  have h1 := hB.proper b hb
  simp [pinCost, path, Real.coe_toNNReal _ h1.1, Real.coe_toNNReal _ (h1.1.trans h1.2.1.le)]

/-- **Stopping early above the critical price.** The data are x²/2 plus a Brownian path. Every bin has one
uniform candidate, and it is cut if the empirical squared error falls by more than t. If P(Z² > t) < 1/2,
then almost surely only finitely many cuts are made, the mean true cost on [0,l] is finite, and divided
by l it converges as l → ∞. -/
theorem early_safe (h0 : 0 ≤ t) (h : chance t 0 < 1/2) :
    (∀ l > 0, (∀ᵐ p : Path × Tree ℝ ∂wiener.prod cuts, ∃ m, ∀ d ≥ m,
        cutSet (early t) d (gains p.1 p.2 0 l) = cutSet (early t) m (gains p.1 p.2 0 l) ∧
          run (early t) p.1 d p.2 0 l = earlyCost t p.1 p.2 0 l) ∧
      Integrable (fun p : Path × Tree ℝ => earlyCost t p.1 p.2 0 l) (wiener.prod cuts)) ∧
    ∃ C, sharpC ≤ C ∧ Tendsto (fun l => (∫ p : Path × Tree ℝ, earlyCost t p.1 p.2 0 l ∂wiener.prod cuts) / l)
      atTop (𝓝 C) := by
  have settle (l : ℝ) (hl : 0 < l) : ∀ᵐ p : Path × Tree ℝ ∂wiener.prod cuts,
      (∃ m, ∀ d ≥ m, cutSet (early t) d (gains p.1 p.2 0 l) = cutSet (early t) m (gains p.1 p.2 0 l) ∧
        run (early t) p.1 d p.2 0 l = earlyCost t p.1 p.2 0 l) ∧
      earlyCost t p.1 p.2 0 l = (p.1 l - p.1 0)^2/(l-0) + limit t (p.2, fun v => noiseAt p.1 v p.2 0 l) l := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae in_ae,
      (to_base hl).quasiMeasurePreserving.ae (whole_ae h0 h hl)] with p hp hw
    have eg : gains p.1 p.2 0 l = view p.2 l fun v => noiseAt p.1 v p.2 0 l :=
      funext fun v => by have := gainAt_eq p.1 v hp hl; rwa [sub_zero] at this
    have er (d) : run (early t) p.1 d p.2 0 l = (p.1 l - p.1 0)^2/(l-0) +
        excess (early t) d p.2 l fun v => noiseAt p.1 v p.2 0 l := by
      have := run_eq (early t) p.1 d hp hl; rw [sub_zero] at this ⊢; exact this
    have lim : Tendsto (fun d => run (early t) p.1 d p.2 0 l) atTop (𝓝 ((p.1 l - p.1 0)^2/(l-0) +
        limit t (p.2, fun v => noiseAt p.1 v p.2 0 l) l)) := by
      simp only [er]; exact (excess_tendsto (q := (p.2, _)) hp hl.le hw).const_add _
    have ec : earlyCost t p.1 p.2 0 l = _ := lim.limUnder_eq
    refine ⟨?_, ec⟩
    obtain ⟨m, hm⟩ := tree_finite hw
    have hm' (d) (hd : d ≥ m) : run (early t) p.1 d p.2 0 l = run (early t) p.1 m p.2 0 l := by
      rw [run_sum _ _ _ hp hl, run_sum _ _ _ hp hl, eg]; exact congrArg _ (by rw [hm d hd])
    refine ⟨m, fun d hd => ⟨by rw [eg]; exact hm d hd, ?_⟩⟩
    rw [ec, hm' d hd]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop m] with d hd using (hm' d hd).symm)) lim
  have means (l : ℝ) (hl : 0 < l) : Integrable (fun p : Path × Tree ℝ => earlyCost t p.1 p.2 0 l) (wiener.prod cuts) ∧
      ∫ p : Path × Tree ℝ, earlyCost t p.1 p.2 0 l ∂wiener.prod cuts = 1 + meanLimit t l := by
    have s := (inc_sq le_rfl hl)
    have i1 : Integrable (fun p : Path × Tree ℝ => (p.1 l - p.1 0)^2/(l-0)) (wiener.prod cuts) := s.1.comp_fst cuts
    have i2 := (to_base hl).integrable_comp_of_integrable (mean_tendsto h0 h hl).2
    have e := (settle l hl).mono fun p hp => hp.2
    refine ⟨(i1.add i2).congr (e.mono fun p hp => hp.symm), ?_⟩
    rw [integral_congr_ae e]
    refine (integral_add i1 i2).trans ?_
    have e1 := integral_fun_fst (μ := wiener) (ν := cuts) fun W : Path => (W l - W 0)^2/(l-0)
    rw [probReal_univ, one_smul, s.2] at e1
    rw [e1, meanLimit]
    congr 1
    have := integral_map (to_base hl).measurable.aemeasurable (f := fun q => limit t q l)
      (by rw [(to_base hl).map_eq]; exact (mean_tendsto h0 h hl).2.1)
    rw [(to_base hl).map_eq] at this
    exact this.symm
  refine ⟨fun l hl => ⟨(settle l hl).mono fun p hp => hp.1, (means l hl).1⟩, ?_⟩
  obtain ⟨C, _, hC⟩ := early_converges h0 h
  have lim : Tendsto (fun l => (∫ p : Path × Tree ℝ, earlyCost t p.1 p.2 0 l ∂wiener.prod cuts) / l) atTop (𝓝 C) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add hC
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    rw [(means l hl).2]; field_simp
  refine ⟨C, ge_of_tendsto lim ?_, lim⟩
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [le_div_iff₀ hl, (means l hl).2]
  refine ge_of_tendsto' (((mean_tendsto h0 h hl).1).const_add 1) fun d => ?_
  rw [← (run_mean (early_meas t) d hl).2]
  exact opt_le_run (early_meas t) hl d

/-- Every price from 0.455 on is safe for stopping early. -/
theorem early_safe_at (ht : 0.455 ≤ t) :
    (∀ l > 0, (∀ᵐ p : Path × Tree ℝ ∂wiener.prod cuts, ∃ m, ∀ d ≥ m,
        cutSet (early t) d (gains p.1 p.2 0 l) = cutSet (early t) m (gains p.1 p.2 0 l) ∧
          run (early t) p.1 d p.2 0 l = earlyCost t p.1 p.2 0 l) ∧
      Integrable (fun p : Path × Tree ℝ => earlyCost t p.1 p.2 0 l) (wiener.prod cuts)) ∧
    ∃ C, sharpC ≤ C ∧ Tendsto (fun l => (∫ p : Path × Tree ℝ, earlyCost t p.1 p.2 0 l ∂wiener.prod cuts) / l)
      atTop (𝓝 C) :=
  early_safe (le_trans (by norm_num) ht) (chance_lt ht)

/-- **Stopping early at a lower price.** If P(Z² > t) ≥ 1/2, the mean true cost after d rounds of cuts
tends to infinity with d, on every interval. -/
theorem early_unsafe (h : 1/2 ≤ chance t 0) (hl : 0 < l) :
    Tendsto (fun d => ∫ p : Path × Tree ℝ, run (early t) p.1 d p.2 0 l ∂wiener.prod cuts) atTop atTop := by
  simp only [(run_mean (early_meas t) _ hl).2]
  exact tendsto_atTop_add_const_left _ _ (early_grows h hl.le)

theorem early_unsafe_at (ht : t ≤ 0.4549) (hl : 0 < l) :
    Tendsto (fun d => ∫ p : Path × Tree ℝ, run (early t) p.1 d p.2 0 l ∂wiener.prod cuts) atTop atTop :=
  early_unsafe (chance_half ht) hl

/-- **Pruning by price is not safe up to 3.69.** Grow d levels of the same tree and keep the subtree with the
largest total gain minus t per cut. Its mean true cost tends to infinity with d, on every interval. -/
theorem price_unsafe (h0 : 0 ≤ t) (ht : t ≤ 3.69) (hl : 0 < l) :
    Tendsto (fun d => ∫ p : Path × Tree ℝ, run (price t) p.1 d p.2 0 l ∂wiener.prod cuts) atTop atTop := by
  simp only [(run_mean (price_meas t) _ hl).2]
  exact tendsto_atTop_add_const_left _ _ (price_grows h0 (unbounded_at ht) hl.le)

/-- At AIC's price 2, stopping early has a constant, and pruning on [0,1] has unbounded mean cost. -/
example : (∃ C, sharpC ≤ C ∧
      Tendsto (fun l => (∫ p : Path × Tree ℝ, earlyCost 2 p.1 p.2 0 l ∂wiener.prod cuts) / l) atTop (𝓝 C)) ∧
    Tendsto (fun d => ∫ p : Path × Tree ℝ, run (price 2) p.1 d p.2 0 1 ∂wiener.prod cuts) atTop atTop :=
  ⟨(early_safe_at (by norm_num)).2, price_unsafe (by norm_num) (by norm_num) one_pos⟩

end OracleCount.RandomCuts
