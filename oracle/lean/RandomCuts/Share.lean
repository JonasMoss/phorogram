import RandomCuts.Junction

/-! # The best partition of [0,2m] saves a constant against two halves -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast
open AlmostSure BrownianC SharpRisk
variable {w : ℝ → ℝ} {a b c m p r s u C : ℝ}

/-- What is seen of the path away from m: linear growth on both sides. -/
def Calm (C m : ℝ) (W : Path) : Prop :=
  (∀ s ∈ Icc 0 (m-1), |W (m-1) - W s| ≤ C*(1+(m-1-s))) ∧
  (∀ s, m+1 ≤ s → |W (m+1) - W s| ≤ C*(1+(s-(m+1)))) ∧ |W (m+1) - W (m-1)| ≤ C

/-- Uniformly in m, the path is calm away from m and high at m with a positive probability. -/
theorem calm_peak : ∃ C q : ℝ, 1 ≤ C ∧ 0 < q ∧ ∀ m, 1 < m →
    ∃ E : Set Path, MeasurableSet E ∧ q ≤ wiener.real E ∧ ∀ W ∈ E, Calm C m W ∧ 240*C^2 + 4*C ≤ peak m W := by
  have m0 : 0 ≤ WienerClock.moment 4 := integral_nonneg fun W => by positivity
  obtain ⟨C₀, h1, hm4⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ 2*WienerClock.moment 4/C₀^4 ≤ 1/6 := by
    refine ⟨12*WienerClock.moment 4 + 1, by linarith, ?_⟩
    have : 12*WienerClock.moment 4 + 1 ≤ (12*WienerClock.moment 4 + 1)^4 := le_self_pow₀ (by linarith) (by norm_num)
    rw [div_le_iff₀ (by positivity)]; linarith
  have c0 : 0 < C₀ := by linarith
  set C := 6*C₀ with hCdef
  set A := 240*C^2 + 4*C
  set g : ℝ := (gaussianReal 0 2).real (Ici A)
  have hg : 0 < g := by
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have := gaussianReal_absolutelyContinuous' 0 (v := 2) (by norm_num) h
    simp at this
  refine ⟨C, 1/2*g, by linarith, by positivity, fun m hm => ?_⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let p : ℝ≥0 := ⟨m-1, by linarith⟩
  let p' : ℝ≥0 := ⟨m+1, by linarith⟩
  let T : Set ℝ≥0 := insert p (insert p' D) ∩ {t | (t:ℝ) ≤ m-1 ∨ m+1 ≤ (t:ℝ)}
  have hTc : Countable T := ((hDc.insert p').insert p).mono inter_subset_left |>.to_subtype
  have pT : p ∈ T := ⟨mem_insert _ _, Or.inl le_rfl⟩
  have pT' : p' ∈ T := ⟨mem_insert_of_mem _ (mem_insert _ _), Or.inr le_rfl⟩
  let X : Path → T → ℝ := fun W t => W ((t:ℝ≥0):ℝ)
  have mX : Measurable X := Measurable.of_eval fun t => ContinuousMap.measurable_eval _
  let O : Set (T → ℝ) := {x | (∀ t : T, ((t:ℝ≥0):ℝ) ≤ m-1 → |x ⟨p, pT⟩ - x t| ≤ C*(1+(m-1-(t:ℝ≥0)))) ∧
    (∀ t : T, m+1 ≤ ((t:ℝ≥0):ℝ) → |x ⟨p', pT'⟩ - x t| ≤ C*(1+((t:ℝ≥0)-(m+1)))) ∧ |x ⟨p', pT'⟩ - x ⟨p, pT⟩| ≤ C}
  have mO : MeasurableSet O := by
    have me (t : T) : Measurable fun x : T → ℝ => x t := measurable_pi_apply t
    have mab (t t' : T) (c : ℝ) : MeasurableSet {x : T → ℝ | |x t - x t'| ≤ c} :=
      measurableSet_le (continuous_abs.measurable.comp ((me t).sub (me t'))) measurable_const
    have a1 (Q : T → Prop) (t₀ : T) (c : T → ℝ) : MeasurableSet {x : T → ℝ | ∀ t, Q t → |x t₀ - x t| ≤ c t} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => mab _ _ _
    exact (a1 _ _ _).inter ((a1 _ _ _).inter (mab _ _ _))
  -- the countable set is enough
  have calm (W : Path) (hW : X W ∈ O) : Calm C m W := by
    obtain ⟨k1, k2, k3⟩ := hW
    refine ⟨fun s hs => ?_, fun s hs => ?_, k3⟩
    · rcases hs.2.eq_or_lt with h | h
      · rw [h]; simp only [sub_self, abs_zero]; linarith
      have hcl : IsClosed {t : ℝ≥0 | |W (m-1) - W (t:ℝ)| ≤ C*(1+(m-1-(t:ℝ)))} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hsub : Iio p ∩ D ⊆ {t : ℝ≥0 | |W (m-1) - W (t:ℝ)| ≤ C*(1+(m-1-(t:ℝ)))} := fun t ht =>
        have h' : (t:ℝ) ≤ m-1 := le_of_lt (show (t:ℝ) < (p:ℝ) from NNReal.coe_lt_coe.mpr ht.1)
        k1 ⟨t, mem_insert_of_mem _ (mem_insert_of_mem _ ht.2), Or.inl h'⟩ h'
      exact (hDd.open_subset_closure_inter isOpen_Iio |>.trans (hcl.closure_subset_iff.mpr hsub))
        (show (⟨s, hs.1⟩ : ℝ≥0) ∈ Iio p from h)
    · rcases hs.eq_or_lt with h | h
      · rw [← h]; simp only [sub_self, abs_zero]; linarith
      have hcl : IsClosed {t : ℝ≥0 | |W (m+1) - W (t:ℝ)| ≤ C*(1+((t:ℝ)-(m+1)))} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hsub : Ioi p' ∩ D ⊆ {t : ℝ≥0 | |W (m+1) - W (t:ℝ)| ≤ C*(1+((t:ℝ)-(m+1)))} := fun t ht =>
        have h' : m+1 ≤ (t:ℝ) := le_of_lt (show (p':ℝ) < (t:ℝ) from NNReal.coe_lt_coe.mpr ht.1)
        k2 ⟨t, mem_insert_of_mem _ (mem_insert_of_mem _ ht.2), Or.inr h'⟩ h'
      exact (hDd.open_subset_closure_inter isOpen_Ioi |>.trans (hcl.closure_subset_iff.mpr hsub))
        (show (⟨s, by linarith⟩ : ℝ≥0) ∈ Ioi p' from h)
  have pO : 1/2 ≤ wiener.real (X ⁻¹' O) := by
    have b1 := grow_left c0 (p := m-1) (by linarith)
    have b2 := grow_right c0 (p := m+1) (by linarith)
    have b3 := grow_right c0 (p := m-1) (by linarith)
    have hsub : (X ⁻¹' O)ᶜ ⊆ {W : Path | ¬∀ s ∈ Icc 0 (m-1), |W (m-1) - W s| ≤ 4*C₀*(1+(m-1-s))} ∪
        ({W : Path | ¬∀ s, m+1 ≤ s → |W (m+1) - W s| ≤ 2*C₀*(1+(s-(m+1)))} ∪
         {W : Path | ¬∀ s, m-1 ≤ s → |W (m-1) - W s| ≤ 2*C₀*(1+(s-(m-1)))}) := by
      intro W hW
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
      obtain ⟨n1, n2, n3⟩ := hn
      refine hW ⟨fun t ht => (n1 ((t:ℝ≥0):ℝ) ⟨NNReal.coe_nonneg _, ht⟩).trans ?_, fun t ht => (n2 _ ht).trans ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) (by linarith)
      · exact mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) (by linarith)
      · have := n3 (m+1) (by linarith)
        rw [abs_sub_comm] at this
        exact this.trans (by rw [hCdef]; linarith)
    have h6 : ENNReal.ofReal (2*WienerClock.moment 4/C₀^4) ≤ ENNReal.ofReal (1/6) := ENNReal.ofReal_le_ofReal hm4
    have h7 : wiener (X ⁻¹' O)ᶜ ≤ ENNReal.ofReal (1/2) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (b1.trans h6)
        ((measure_union_le _ _).trans (add_le_add (b2.trans h6) (b3.trans h6)))).trans ?_))
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h8 := ENNReal.toReal_le_of_le_ofReal (by norm_num) h7
    have h9 := probReal_compl_eq_one_sub (μ := wiener) (mX mO)
    rw [measureReal_def] at h9
    linarith
  have ind := (peak_indep (by linarith : 1 ≤ m) T fun t ht => ht.2).measure_inter_preimage_eq_mul O {x | A ≤ x ()} mO
    (measurableSet_le measurable_const (measurable_pi_apply ()))
  have mZ := (peak_lin (by linarith : 1 ≤ m)).meas
  refine ⟨X ⁻¹' O ∩ {W | A ≤ peak m W}, (mX mO).inter (measurableSet_le measurable_const mZ), ?_,
    fun W hW => ⟨calm W hW.1, hW.2⟩⟩
  have e1 : wiener.real {W | A ≤ peak m W} = g := by
    simp only [g]
    rw [← peak_law (by linarith : 1 ≤ m), map_measureReal_apply mZ measurableSet_Ici]; rfl
  have e2 : wiener.real (X ⁻¹' O ∩ {W | A ≤ peak m W}) = wiener.real (X ⁻¹' O) * wiener.real {W | A ≤ peak m W} := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal ind
  rw [e2, e1]
  gcongr

/-- A partition of [0,m] moved to [m,2m]. -/
theorem move_right (hm : 0 < m) {Q : Bins} (hQ : PartOn 0 m Q) (W : Path) : ∃ Q', PartOn m (2*m) Q' ∧
    total' W Q' = total' (WienerClock.look m 1 W) Q := by
  have mono : StrictMonoOn (fun t => m+t) univ := fun x _ y _ h => by simpa using h
  have h := hQ.move hm.le mono (mem_univ _) (mem_univ _) fun _ _ => mem_univ _
  refine ⟨move (fun t => m+t) Q, by simpa [two_mul] using h, ?_⟩
  unfold total' AlmostSure.move
  rw [Finset.sum_image fun e he d hd hed => move_inj (mono.mono (subset_univ _)) he hd hed]
  refine Finset.sum_congr rfl fun e he => ?_
  have hp := hQ.proper e he
  have e1 : max e.1 0 = e.1 := max_eq_left hp.1
  have e2 : max e.2 0 = e.2 := max_eq_left (hp.1.trans hp.2.1.le)
  simp only [pinCost, WienerClock.look, ContinuousMap.coe_mk, Real.sqrt_one, div_one, one_mul, e1, e2,
    add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]

/-- The mean cost of the best partition of [0,l]. -/
def bestMean (l : ℝ) : ℝ := ∫ W : Path, pinOpt l W ∂wiener

theorem pinOpt_int (l : ℝ) : Integrable (fun W : Path => pinOpt l W) wiener := by
  have h := pinOpt_integrable wiener_brownian l
  refine h.congr (ae_of_all _ fun W => ?_)
  unfold pinOpt
  refine iInf_congr fun B => Finset.sum_congr rfl fun e he => ?_
  have hp := B.2.proper e he
  simp only [pinCost, path, Real.coe_toNNReal _ hp.1, Real.coe_toNNReal _ (hp.1.trans hp.2.1.le)]

theorem sharpC_le_best {l : ℝ} (hl : 0 < l) : sharpC * l ≤ bestMean l := by
  refine (sharpC_le_pin wiener_brownian hl).trans_eq (integral_congr_ae (ae_of_all _ fun W => ?_))
  unfold pinOpt
  refine iInf_congr fun B => Finset.sum_congr rfl fun e he => ?_
  have hp := B.2.proper e he
  simp only [pinCost, path, Real.coe_toNNReal _ hp.1, Real.coe_toNNReal _ (hp.1.trans hp.2.1.le)]

/-- **A forced knot has a positive price**, uniformly in the length. -/
theorem best_double : ∃ q : ℝ, 0 < q ∧ ∀ m, 1 < m → bestMean (2*m) + q ≤ 2*bestMean m := by
  obtain ⟨C, q, hC, hq, h⟩ := calm_peak
  refine ⟨q, hq, fun m hm => ?_⟩
  have m0 : 0 < m := by linarith
  obtain ⟨E, mE, pE, hE⟩ := h m hm
  have law := WienerClock.law (a := m) (d := 1) m0.le one_pos
  have nonempty : Nonempty {B : Bins // PartOn 0 m B} := ⟨⟨_, PartOn.single m0⟩⟩
  have key (W : Path) : pinOpt (2*m) W + E.indicator (fun _ => (1:ℝ)) W ≤
      pinOpt m W + pinOpt m (WienerClock.look m 1 W) := by
    have h1 : ∀ P Q : {B : Bins // PartOn 0 m B}, pinOpt (2*m) W + E.indicator (fun _ => (1:ℝ)) W ≤
        total' W P + total' (WienerClock.look m 1 W) Q := by
      rintro ⟨P, hP⟩ ⟨Q, hQ⟩
      obtain ⟨Q', hQ', e⟩ := move_right m0 hQ W
      rw [← e]
      by_cases hW : W ∈ E
      · obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hE W hW
        rw [indicator_of_mem hW]
        refine spike_gain hC hm hP hQ' g1 (fun s hs => g2 s hs.1) g3 ?_
        have := abs_le.mp g3
        unfold peak at g4
        linarith
      · rw [indicator_of_notMem hW, add_zero]
        have := pinOpt_le (T := 2*m) W (hP.union hQ' m0.le (by linarith))
        rwa [Finset.sum_union (hP.disjoint hQ')] at this
    have h2 (Q : {B : Bins // PartOn 0 m B}) : pinOpt (2*m) W + E.indicator (fun _ => (1:ℝ)) W -
        total' (WienerClock.look m 1 W) Q ≤ pinOpt m W := le_ciInf fun P => by have := h1 P Q; linarith
    have h3 : pinOpt (2*m) W + E.indicator (fun _ => (1:ℝ)) W - pinOpt m W ≤ pinOpt m (WienerClock.look m 1 W) :=
      le_ciInf fun Q => by have := h2 Q; linarith
    linarith
  have i1 := pinOpt_int m
  have i2 : Integrable (fun W => pinOpt m (WienerClock.look m 1 W)) wiener := law.integrable_comp_of_integrable i1
  have i3 : Integrable (E.indicator fun _ => (1:ℝ)) wiener := (integrable_const _).indicator mE
  have h4 := integral_mono ((pinOpt_int (2*m)).add i3) (i1.add i2) key
  rw [integral_add' (pinOpt_int (2*m)) i3, integral_add' i1 i2, integral_indicator_const _ mE,
    WienerClock.avg law i1, smul_eq_mul, mul_one] at h4
  unfold bestMean; linarith

/-- **The best partition of a finite interval costs more than its share, by a constant.** -/
theorem best_excess : ∃ q : ℝ, 0 < q ∧ ∀ l, 1 < l → sharpC * l + q ≤ bestMean l := by
  obtain ⟨q, hq, h⟩ := best_double
  refine ⟨q, hq, fun l hl => ?_⟩
  have h1 (n : ℕ) : bestMean (2^n*l) + (2^n-1)*q ≤ 2^n*bestMean l := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (2^n*l) (by nlinarith [one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2)])
      rw [show 2^(n+1)*l = 2*(2^n*l) by ring, pow_succ]
      linarith
  have h2 (n : ℕ) : sharpC*l + q ≤ bestMean l + q*(1/2)^n := by
    have h3 := h1 n
    have h4 := sharpC_le_best (l := 2^n*l) (by positivity)
    have p : (0:ℝ) < 2^n := by positivity
    have e : (2:ℝ)^n*(1/2)^n = 1 := by rw [← mul_pow]; norm_num
    refine le_of_mul_le_mul_left ?_ p
    have : (2:ℝ)^n*(bestMean l + q*(1/2)^n) = 2^n*bestMean l + q*(2^n*(1/2)^n) := by ring
    rw [this, e]; linarith
  have h5 : Tendsto (fun n : ℕ => bestMean l + q*(1/2)^n) atTop (𝓝 (bestMean l + q*0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul q).const_add _
  have := ge_of_tendsto' h5 h2
  linarith

end OracleCount.RandomCuts
