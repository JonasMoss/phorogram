module

public import BrownianRange.OneSign
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

/-! # The smaller of the two signs

`both_mean`: the mean of the smaller of `best` for (p,q) and for (-p,-q) is at least the integral of
(min(-log(uv), -log((1-u)(1-v)))/(2H))² over the unit square. No joint law is used, only the tail of
each maximum. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {d H r u v : ℝ} {W p q : Path}

theorem up_congr (h : ∀ t : ℝ, 0 ≤ t → p t = q t) (d : ℝ) : up d p = up d q := by
  unfold up upE
  congr 2; funext s
  rw [h s s.2]

/-- Minus a Brownian motion. -/
theorem neg_mean {F : Path → ℝ≥0∞} (hF : Measurable F)
    (h : ∀ p q : Path, (∀ t : ℝ, 0 ≤ t → p t = q t) → F p = F q) :
    ∫⁻ W, F (-W) ∂wiener = ∫⁻ W, F W ∂wiener := by
  have hB : IsBrownianReal (fun (t : ℝ≥0) (W : Path) => -(W t)) wiener := by
    simpa [Pi.neg_def] using wiener_brownian.neg
  rw [← copy_mean hB hF]
  refine lintegral_congr_ae ?_
  filter_upwards [Penalised.Local.scaledPath_ae hB le_rfl one_pos, start_zero] with W hW h0
  refine h _ _ fun t ht => ?_
  rw [hW t ht]; simp [h0, Real.coe_toNNReal _ ht]

theorem up_neg_meas (d : ℝ) : Measurable fun W : Path => up d (-W) := by
  refine (up_meas d).comp ?_
  exact continuous_neg.measurable

/-- All values above r: only the largest drift matters. -/
theorem all_gt (hH : 0 < H) (hr : 0 ≤ r) {G : Finset ℝ} (hG : G.Nonempty) (h0 : ∀ d ∈ G, 0 < d) :
    ∃ d ∈ G, ENNReal.ofReal (exp (-(2*r*H*d))) ≤ wiener {W | ∀ e ∈ G, r < up (e*H) W} ∧
      ENNReal.ofReal (exp (-(2*r*H*d))) ≤ wiener {W : Path | ∀ e ∈ G, r < up (e*H) (-W)} := by
  have hd := G.max'_mem hG
  set d := G.max' hG
  have hdH := mul_pos (h0 d hd) hH
  have h1 : ENNReal.ofReal (exp (-(2*r*H*d))) ≤ wiener {W | ∀ e ∈ G, r < up (e*H) W} := by
    rw [show 2*r*H*d = 2*(d*H)*r by ring]
    refine (up_gt hdH hr).trans (measure_mono_ae ?_)
    filter_upwards [(ae_ball_iff G.countable_toSet).2 fun e he => upE_finite (mul_pos (h0 e he) hH)]
      with W hW h e he
    exact lt_of_lt_of_le h (up_anti (hW e he) (mul_le_mul_of_nonneg_right (G.le_max' e he) hH.le))
  refine ⟨d, hd, h1, h1.trans (le_of_eq ?_)⟩
  have hm : MeasurableSet {W : Path | ∀ e ∈ G, r < up (e*H) W} := by
    have : {W : Path | ∀ e ∈ G, r < up (e*H) W} = ⋂ e ∈ G, {W | r < up (e*H) W} := by ext; simp
    rw [this]
    exact G.measurableSet_biInter fun e _ => measurableSet_lt measurable_const (up_meas _)
  have h2 := neg_mean (F := {W : Path | ∀ e ∈ G, r < up (e*H) W}.indicator 1)
    (measurable_one.indicator hm) fun p q hpq => by
      simp only [indicator, mem_ofPred_eq, up_congr hpq, Pi.one_apply]
  rw [lintegral_indicator_one hm] at h2
  have hm' : MeasurableSet {W : Path | ∀ e ∈ G, r < up (e*H) (-W)} :=
    hm.preimage continuous_neg.measurable
  rw [← h2, ← lintegral_indicator_one hm']
  rfl

/-- Two events of given probabilities overlap at least as much as two ends of (0,1). -/
theorem two_low {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω}
    (hB : MeasurableSet B) {s s' : ℝ} (hA : ENNReal.ofReal (min 1 s) ≤ μ A)
    (hB' : ENNReal.ofReal (min 1 s') ≤ μ B) :
    volume {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ u < s ∧ 1-u < s'} ≤ μ (A ∩ B) := by
  have h1 : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ u < s ∧ 1-u < s'} ⊆ Ioo (1 - min 1 s') (min 1 s) :=
    fun u ⟨h, h2, h3⟩ => ⟨by linarith [lt_min (by linarith [h.1] : 1-u < 1) h3], lt_min h.2 h2⟩
  refine (measure_mono h1).trans ?_
  rw [Real.volume_Ioo]
  rcases le_or_gt (min 1 s) 0 with h2 | h2
  · rw [ENNReal.ofReal_of_nonpos (by linarith [min_le_left 1 s'])]; exact zero_le
  rcases le_or_gt (min 1 s') 0 with h3 | h3
  · rw [ENNReal.ofReal_of_nonpos (by linarith [min_le_left 1 s])]; exact zero_le
  have h4 : μ (A ∩ B) + μ (A ∪ B) = μ A + μ B := by rw [add_comm]; exact measure_union_add_inter A hB
  have h5 : ENNReal.ofReal (min 1 s) + ENNReal.ofReal (min 1 s') ≤ μ (A ∩ B) + 1 :=
    (add_le_add hA hB').trans (h4.symm.trans_le (add_le_add_right prob_le_one _))
  rw [← ENNReal.ofReal_add h2.le h3.le] at h5
  rw [show min 1 s - (1 - min 1 s') = min 1 s + min 1 s' - 1 by ring, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 h5

variable {D : Finset ℝ}

/-- The first path, for a fixed second path. -/
private theorem step_one (hH : 0 < H) (hr : 0 ≤ r) (h0 : ∀ d ∈ D, 0 < d) (P Q : ℝ → Prop) :
    volume {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ (∀ d ∈ D, P d → u < exp (-(2*r*H*d))) ∧
        ∀ d ∈ D, Q d → 1-u < exp (-(2*r*H*d))} ≤
      wiener ({W | ∀ d ∈ D, P d → r < up (d*H) W} ∩ {W : Path | ∀ d ∈ D, Q d → r < up (d*H) (-W)}) := by
  classical
  have key (P : ℝ → Prop) : ∃ s, (∀ u < 1, (∀ d ∈ D, P d → u < exp (-(2*r*H*d))) → u < s) ∧
      ENNReal.ofReal (min 1 s) ≤ wiener {W | ∀ d ∈ D, P d → r < up (d*H) W} ∧
      ENNReal.ofReal (min 1 s) ≤ wiener {W : Path | ∀ d ∈ D, P d → r < up (d*H) (-W)} := by
    rcases (D.filter P).eq_empty_or_nonempty with h | h
    · have h1 : ∀ d ∈ D, ¬ P d := Finset.filter_eq_empty_iff.1 h
      refine ⟨1, fun u hu _ => hu, ?_, ?_⟩
      · rw [show {W : Path | ∀ d ∈ D, P d → r < up (d*H) W} = univ from
          eq_univ_of_forall fun W d hd hP => absurd hP (h1 d hd)]
        simp
      · rw [show {W : Path | ∀ d ∈ D, P d → r < up (d*H) (-W)} = univ from
          eq_univ_of_forall fun W d hd hP => absurd hP (h1 d hd)]
        simp
    · obtain ⟨d, hd, h2, h3⟩ := all_gt hH hr h fun d hd => h0 d (Finset.mem_filter.1 hd).1
      simp only [Finset.mem_filter, and_imp] at h2 h3
      have h4 := Finset.mem_filter.1 hd
      exact ⟨_, fun u _ hu => hu d h4.1 h4.2, (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans h2,
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans h3⟩
  obtain ⟨s, hs, hs1, _⟩ := key P
  obtain ⟨s', hs', _, hs1'⟩ := key Q
  have hB : MeasurableSet {W : Path | ∀ d ∈ D, Q d → r < up (d*H) (-W)} := by
    have : {W : Path | ∀ d ∈ D, Q d → r < up (d*H) (-W)} =
        ⋂ d ∈ D.filter Q, {W : Path | r < up (d*H) (-W)} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun e _ => measurableSet_lt measurable_const (up_neg_meas _)
  refine le_trans (measure_mono fun u ⟨hu, h1, h2⟩ => ?_) (two_low hB hs1 hs1')
  exact ⟨hu, hs u hu.2 h1, hs' (1-u) (by linarith [hu.1]) h2⟩

/-- The second path, for a fixed u. -/
private theorem step_two (hH : 0 < H) (hr : 0 ≤ r) (h1 : ∀ d ∈ D, d < 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    volume {v : ℝ | v ∈ Ioo (0:ℝ) 1 ∧ u*v < exp (-(2*r*H)) ∧ (1-u)*(1-v) < exp (-(2*r*H))} ≤
      wiener ({W | ∀ d ∈ D, up ((1-d)*H) W ≤ r → u < exp (-(2*r*H*d))} ∩
        {W : Path | ∀ d ∈ D, up ((1-d)*H) (-W) ≤ r → 1-u < exp (-(2*r*H*d))}) := by
  classical
  have key {u : ℝ} (hu : 0 < u) :
      ENNReal.ofReal (min 1 (exp (-(2*r*H))/u)) ≤
        wiener {W | ∀ d ∈ D, up ((1-d)*H) W ≤ r → u < exp (-(2*r*H*d))} ∧
      ENNReal.ofReal (min 1 (exp (-(2*r*H))/u)) ≤
        wiener {W : Path | ∀ d ∈ D, up ((1-d)*H) (-W) ≤ r → u < exp (-(2*r*H*d))} := by
    let G := (D.filter fun d => exp (-(2*r*H*d)) ≤ u).image fun d => 1-d
    have e (σ : Path → Path) : {W : Path | ∀ d ∈ D, up ((1-d)*H) (σ W) ≤ r → u < exp (-(2*r*H*d))} =
        {W : Path | ∀ e ∈ G, r < up (e*H) (σ W)} := by
      ext W
      simp only [G, mem_ofPred_eq, Finset.mem_image, Finset.mem_filter, forall_exists_index, and_imp]
      constructor
      · rintro h _ d hd h2 rfl
        by_contra hc
        exact (h d hd (not_lt.1 hc)).not_ge h2
      · intro h d hd h2
        by_contra hc
        exact (h _ d hd (not_lt.1 hc) rfl).not_ge h2
    rw [show {W : Path | ∀ d ∈ D, up ((1-d)*H) W ≤ r → u < exp (-(2*r*H*d))} = _ from e id,
      show {W : Path | ∀ d ∈ D, up ((1-d)*H) (-W) ≤ r → u < exp (-(2*r*H*d))} = _ from e Neg.neg]
    rcases G.eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · have h0 : ∀ e ∈ G, 0 < e := fun e he => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
        exact sub_pos.2 (h1 d (Finset.mem_filter.1 hd).1)
      obtain ⟨_, he, h2, h3⟩ := all_gt hH hr h h0
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
      have h4 := (Finset.mem_filter.1 hd).2
      have h5 : min 1 (exp (-(2*r*H))/u) ≤ exp (-(2*r*H*(1-d))) := by
        refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ hu]
        calc exp (-(2*r*H)) = exp (-(2*r*H*(1-d))) * exp (-(2*r*H*d)) := by
              rw [← exp_add]; ring_nf
          _ ≤ _ := by gcongr
      exact ⟨(ENNReal.ofReal_le_ofReal h5).trans h2, (ENNReal.ofReal_le_ofReal h5).trans h3⟩
  have hB : MeasurableSet {W : Path | ∀ d ∈ D, up ((1-d)*H) (-W) ≤ r → 1-u < exp (-(2*r*H*d))} := by
    have : {W : Path | ∀ d ∈ D, up ((1-d)*H) (-W) ≤ r → 1-u < exp (-(2*r*H*d))} =
        ⋂ d ∈ D, ({W : Path | up ((1-d)*H) (-W) ≤ r}ᶜ ∪ {_W | 1-u < exp (-(2*r*H*d))}) := by
      ext; simp [imp_iff_not_or]
    rw [this]
    exact Finset.measurableSet_biInter _ fun e _ => (measurableSet_le (up_neg_meas _)
      measurable_const).compl.union (MeasurableSet.const _)
  refine le_trans (measure_mono fun v ⟨hv, h2, h3⟩ => ?_) (two_low hB (key hu.1).1
    (key (sub_pos.2 hu.2)).2)
  exact ⟨hv, by rw [lt_div_iff₀ hu.1]; linarith, by rw [lt_div_iff₀ (sub_pos.2 hu.2)]; linarith⟩

/-- The smaller of the two signs for the worst joint law. -/
def less (H u v : ℝ) : ℝ := (min (-Real.log (u*v)) (-Real.log ((1-u)*(1-v))) / (2*H))^2

theorem less_nonneg (H u v : ℝ) : 0 ≤ less H u v := sq_nonneg _

theorem less_meas (H : ℝ) : Measurable fun z : ℝ × ℝ => less H z.2 z.1 := by unfold less; fun_prop

private theorem less_lt (hH : 0 < H) (hr : 0 ≤ r) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h : r^2 < less H u v) : u*v < exp (-(2*r*H)) ∧ (1-u)*(1-v) < exp (-(2*r*H)) := by
  have hu' := sub_pos.2 hu.2
  have hv' := sub_pos.2 hv.2
  have h1 : 0 < u*v := mul_pos hu.1 hv.1
  have h2 : 0 < (1-u)*(1-v) := mul_pos hu' hv'
  have l1 : Real.log (u*v) ≤ 0 := Real.log_nonpos h1.le (mul_le_one₀ hu.2.le hv.1.le hv.2.le)
  have l2 : Real.log ((1-u)*(1-v)) ≤ 0 := Real.log_nonpos h2.le
    (mul_le_one₀ (by linarith [hu.1]) hv'.le (by linarith [hv.1]))
  have h0 : 0 ≤ min (-Real.log (u*v)) (-Real.log ((1-u)*(1-v))) / (2*H) :=
    div_nonneg (le_min (by linarith) (by linarith)) (by positivity)
  have h3 := lt_of_pow_lt_pow_left₀ 2 h0 h
  rw [lt_div_iff₀ (by positivity), lt_min_iff] at h3
  rw [← Real.log_lt_iff_lt_exp h1, ← Real.log_lt_iff_lt_exp h2]
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

private theorem best_gt (hD : D.Nonempty) {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ d ∈ D, up ((1-d)*H) q ≤ √y → √y < up (d*H) p) : y < best D hD H p q := by
  change y < D.inf' hD fun d => up (d*H) p^2 + up ((1-d)*H) q^2
  refine (Finset.lt_inf'_iff hD).2 fun d hd => ?_
  have hs := Real.sqrt_nonneg y
  rcases le_or_gt (up ((1-d)*H) q) √y with h1 | h1
  · have h2 := h d hd h1
    exact ((Real.sqrt_lt' (hs.trans_lt h2)).1 h2).trans_le (le_add_of_nonneg_right (sq_nonneg _))
  · exact ((Real.sqrt_lt' (hs.trans_lt h1)).1 h1).trans_le (le_add_of_nonneg_left (sq_nonneg _))

theorem best_nonneg (hD : D.Nonempty) (H : ℝ) (p q : Path) : 0 ≤ best D hD H p q :=
  least_nonneg hD fun _ => sq_nonneg _

/-- The smaller of the two signs. -/
def lower (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) (z : Path × Path) : ℝ :=
  min (best D hD H z.2 z.1) (best D hD H (-z.2) (-z.1))

theorem best_swap_meas (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) :
    Measurable fun z : Path × Path => best D hD H z.2 z.1 := by
  unfold best
  exact least_measurable hD (A := fun (z : Path × Path) d => up (d*H) z.2)
    (g := fun z d => up ((1-d)*H) z.1^2) (fun d => (up_meas _).comp measurable_snd)
    fun d => ((up_meas _).comp measurable_fst).pow_const 2

theorem best_neg_meas (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) :
    Measurable fun z : Path × Path => best D hD H (-z.2) (-z.1) := by
  unfold best
  exact least_measurable hD (A := fun (z : Path × Path) d => up (d*H) (-z.2))
    (g := fun z d => up ((1-d)*H) (-z.1)^2) (fun d => (up_neg_meas _).comp measurable_snd)
    fun d => ((up_neg_meas _).comp measurable_fst).pow_const 2

theorem lower_meas (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) : Measurable (lower D hD H) :=
  (best_swap_meas D hD H).min (best_neg_meas D hD H)

theorem lower_nonneg (hD : D.Nonempty) (H : ℝ) (z : Path × Path) : 0 ≤ lower D hD H z :=
  le_min (best_nonneg ..) (best_nonneg ..)

private theorem both_level (hD : D.Nonempty) (h0 : ∀ d ∈ D, 0 < d ∧ d < 1) (hH : 0 < H) {y : ℝ}
    (hy : 0 < y) {S : Set (Path × Path)} (hS : S = {z | y < lower D hD H z}) :
    ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1)))
      {z | y < less H z.2 z.1} ≤ (wiener.prod wiener) S := by
  have hL := less_meas H
  have hSm : MeasurableSet S := by rw [hS]; exact measurableSet_lt measurable_const (lower_meas D hD H)
  set r := √y with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  let E : Set (Path × ℝ) := {z | (∀ d ∈ D, up ((1-d)*H) z.1 ≤ r → z.2 < exp (-(2*r*H*d))) ∧
    ∀ d ∈ D, up ((1-d)*H) (-z.1) ≤ r → 1-z.2 < exp (-(2*r*H*d))}
  have hE : MeasurableSet E := by
    have : E = ⋂ d ∈ D, (({z : Path × ℝ | up ((1-d)*H) z.1 ≤ r}ᶜ ∪ {z | z.2 < exp (-(2*r*H*d))}) ∩
        ({z : Path × ℝ | up ((1-d)*H) (-z.1) ≤ r}ᶜ ∪ {z | 1-z.2 < exp (-(2*r*H*d))})) := by
      ext z
      simp only [E, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff]
      exact ⟨fun h d hd => ⟨imp_iff_not_or.1 (h.1 d hd), imp_iff_not_or.1 (h.2 d hd)⟩,
        fun h => ⟨fun d hd => imp_iff_not_or.2 (h d hd).1, fun d hd => imp_iff_not_or.2 (h d hd).2⟩⟩
    rw [this]
    refine D.measurableSet_biInter fun d _ => ?_
    have h1 : Measurable fun z : Path × ℝ => up ((1-d)*H) z.1 := (up_meas _).comp measurable_fst
    have h2 : Measurable fun z : Path × ℝ => up ((1-d)*H) (-z.1) := (up_neg_meas _).comp measurable_fst
    exact ((measurableSet_le h1 measurable_const).compl.union
      (measurableSet_lt measurable_snd measurable_const)).inter
      ((measurableSet_le h2 measurable_const).compl.union
        (measurableSet_lt (measurable_snd.const_sub 1) measurable_const))
  calc _ = ∫⁻ u in Ioo (0:ℝ) 1, (volume.restrict (Ioo 0 1)) {v | y < less H u v} :=
        Measure.prod_apply_symm (measurableSet_lt measurable_const hL)
    _ ≤ ∫⁻ u in Ioo (0:ℝ) 1, wiener ((fun q => (q,u)) ⁻¹' E) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hm : MeasurableSet {v | y < less H u v} :=
          measurableSet_lt measurable_const (by unfold less; fun_prop)
        rw [Measure.restrict_apply hm]
        refine le_trans (measure_mono ?_) (step_two hH hr0 (fun d hd => (h0 d hd).2) hu)
        intro v hv
        exact ⟨hv.2, less_lt hH hr0 hu hv.2 (by rw [hr, Real.sq_sqrt hy.le]; exact hv.1)⟩
    _ = (wiener.prod (volume.restrict (Ioo (0:ℝ) 1))) E := (Measure.prod_apply_symm hE).symm
    _ = ∫⁻ q, (volume.restrict (Ioo (0:ℝ) 1)) (Prod.mk q ⁻¹' E) ∂wiener := Measure.prod_apply hE
    _ ≤ ∫⁻ q, wiener (Prod.mk q ⁻¹' S) ∂wiener := by
        refine lintegral_mono fun q => ?_
        rw [Measure.restrict_apply (measurable_prodMk_left hE)]
        have s1 := step_one hH hr0 (fun d hd => (h0 d hd).1)
          (fun d => up ((1-d)*H) q ≤ r) fun d => up ((1-d)*H) (-q) ≤ r
        refine le_trans (measure_mono ?_) (s1.trans (measure_mono ?_))
        · intro u hu; exact ⟨hu.2, hu.1.1, hu.1.2⟩
        · intro p hp
          rw [hS]
          exact lt_min (best_gt hD hy.le hp.1) (best_gt hD hy.le hp.2)
    _ = _ := (Measure.prod_apply hSm).symm

private theorem layers {μ : Measure ℝ} [SFinite μ] {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) : ∫⁻ v, ∫⁻ u, ENNReal.ofReal (f (v,u)) ∂μ ∂μ =
      ∫⁻ y in Ioi (0:ℝ), (μ.prod μ) {z | y < f z} := by
  rw [← lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall h0) hf.aemeasurable,
    lintegral_prod _ hf.ennreal_ofReal.aemeasurable]

private theorem lower_layers (hD : D.Nonempty) (H : ℝ) :
    ∫⁻ z, ENNReal.ofReal (lower D hD H z) ∂wiener.prod wiener =
      ∫⁻ y in Ioi (0:ℝ), (wiener.prod wiener) {z | y < lower D hD H z} := by
  have hL := lower_meas D hD H
  have h0 (z) := lower_nonneg hD H z
  generalize lower D hD H = f at *
  exact lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall h0) hL.aemeasurable

/-- **The smaller of the two signs.** -/
theorem both_mean (hD : D.Nonempty) (h0 : ∀ d ∈ D, 0 < d ∧ d < 1) (hH : 0 < H) :
    ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (less H u v) ≤
      ∫⁻ z, ENNReal.ofReal (lower D hD H z) ∂wiener.prod wiener := by
  refine (layers (less_meas H) fun z => less_nonneg H z.2 z.1).trans_le ?_
  rw [lower_layers]
  exact setLIntegral_mono' measurableSet_Ioi fun y hy => both_level hD h0 hH hy rfl

end OracleCount.BrownianRange
