module
public import HistogramAIC.LikelihoodSpacingLabels
import PseudoRegular.PoissonSquare
import Mathlib.Tactic
/-! A moderate-deviation transfer for the exceptional broad energy.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing

open Rate PoissonGrid Broad Growth MeasureTheory ProbabilityTheory Transfer

theorem moderate : ∀ᶠ n : ℕ in atTop, ∀ i : Activation.Block n,
    let r := intensity n (Transfer.region i)
    (poissonMeasure r).real {k : ℕ | (n:ℝ) < ((k:ℝ)-r)^2} ≤ 2/(n:ℝ)^4 := by
  have hl : Bound (fun n => log n) 0 1 := by simpa using logPower 1
  have hu := ((block_upper.mul hl).scale 32).vanish (by norm_num)
  have hv := (((hl.scale 4).mul invSample).mul block_lower).vanish (by norm_num)
  filter_upwards [Growth.pos,hu.eventually (ge_mem_nhds zero_lt_one),
    hv.eventually (ge_mem_nhds zero_lt_one)] with n hn ht hs
  intro i r
  have hpos := hn.1
  have hb := (Sizes.length_mem n).1
  have hx : 0 < 4*log n := mul_pos (by norm_num) hn.2
  have hm : (r:ℝ) ≤ n*(2*Broad.block n) := (means n i).2
  have hle : 4*log n ≤ n*(2*Broad.block n) := by
    change 4*log n * (n:ℝ)⁻¹ * (Broad.block n)⁻¹ ≤ 1 at hs
    rw [← div_eq_mul_inv,div_le_iff₀ hb,one_mul,← div_eq_mul_inv,div_le_iff₀ hpos] at hs
    nlinarith
  have he : 4*(n*(2*Broad.block n))*(4*log n) ≤ (n:ℝ) := by
    change 32*(Broad.block n*log n) ≤ 1 at ht
    linarith [mul_le_mul_of_nonneg_left ht hpos.le]
  refine (measureReal_mono ?_).trans ((PseudoRegular.poisson_square_tail hm hx hle).trans_eq ?_)
  · exact fun k hk => he.trans (le_of_lt hk)
  rw [exp_neg,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log hpos,div_eq_mul_inv]

def errorProb (C : ℝ) (n : ℕ) :=
  2/(n:ℝ)^4 + n*(C*√n*exp 2*(4/(n:ℝ)^4))

theorem strong_transfer : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ i : Activation.Block n,
    ∀ G : Set (ℝ → ℕ), MeasurableSet G →
    (iid n).real ((record i ∘ draw n) ⁻¹' G) ≤ 4/(n:ℝ)^4 →
      (law n).real (record i ⁻¹' G) ≤ errorProb C n := by
  obtain ⟨C,hC,hc⟩ := atom_bound
  refine ⟨C,?_⟩
  have small := block_upper.vanish (by norm_num)
  filter_upwards [moderate,small.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (16:ℝ)] with n ht hw hn
  intro i G hg hp
  let r := intensity n (Transfer.region i)
  let S := {k : ℕ | (n:ℝ) < ((k:ℝ)-r)^2}
  let I := (Finset.range n).filter (· ∉ S)
  have htail : (law n).real (countIn (Transfer.region i) ⁻¹' S) ≤ 2/(n:ℝ)^4 := by
    rw [count_law (show MeasurableSet (Transfer.region i) from measurableSet_Ioc)]
    exact ht i
  have bd (k : ℕ) (hk : k ∉ S) := slice_bound hC hc hn hw hg hp (k:=k) (le_of_not_gt hk)
  have sub : record i ⁻¹' G ⊆ (countIn (Transfer.region i) ⁻¹' S) ∪ ⋃ k ∈ I, slice i G k := by
    intro w hw'
    by_cases h : record i w (stop i) ∈ S
    · left
      simpa only [record,PoissonGrid.cell,min_self,mem_preimage,Transfer.region] using h
    right
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bd _ h).1,h⟩,hw',rfl⟩
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  unfold errorProb
  refine add_le_add htail ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply (Finset.sum_le_sum (s:=I) (fun k hk => (bd k (Finset.mem_filter.mp hk).2).2)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc' : I.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have := zero_lt_one.trans_le hC
  gcongr


variable {n k : ℕ} (p : Plan n k) (l r d B D : ℝ)

theorem node_meas (a : Node n) : Measurable (fun X : Sample n => atNode l r X a) := by
  rcases a with a|(_|_) <;> simp only [atNode,Broad.clamp] <;> fun_prop

theorem bridge_meas (a : Fin k) : Measurable (fun X : Sample n => bridge p l r X a) := by
  have hm := node_meas l r (p.boundary a)
  unfold bridge Broad.residual cdf density
  fun_prop

theorem delta_meas (a : Fin (k+1)) : Measurable (fun X : Sample n => delta p X l r a) := by
  apply Measurable.sub
  · cases a using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_const
    | cast j => simp only [Fin.snoc_castSucc]; exact bridge_meas p l r j
  cases a using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_const
  | succ j => simp only [Fin.cons_succ]; exact bridge_meas p l r j

private theorem all_meas {ι : Type} [Countable ι] {P : Sample n → ι → Prop}
    (h : ∀ j, MeasurableSet {X | P X j}) : MeasurableSet {X | ∀ j, P X j} := by
  rw [show {X | ∀ j, P X j} = ⋂ j, {X | P X j} by ext; simp]
  exact MeasurableSet.iInter h

theorem witness_meas : MeasurableSet {X : Sample n | Witnesses p X l r d} := by
  apply all_meas
  intro a
  apply measurableSet_le measurable_const
  apply (show Measurable (fun k : ℕ => (k:ℝ)) from measurable_of_countable _).comp
  simp only [Finset.card_filter]
  apply Finset.measurable_sum
  intro e _
  exact Measurable.ite (measurableSet_le measurable_const
    ((node_meas l r e.2).sub (node_meas l r e.1))) measurable_const measurable_const

theorem init_meas : MeasurableSet {X : Sample n | Initial p X l r B D} := by
  let H := 0 ≤ l ∧ r ≤ 1 ∧ 0 ≤ B ∧ |Broad.residual l n p.count r/(r-l)| ≤ 1
  have hm : MeasurableSet {X : Sample n | H} := by by_cases h : H <;> simp [h]
  have h : ∀ X, Initial p X l r B D ↔ H ∧
      (∀ j, |Broad.residual l n (p.rank j) (atNode l r X (p.boundary j))| ≤ 2) ∧
      (∀ j, |bridge p l r X j| ≤ B) ∧ ∀ a, |delta p X l r a| ≤ D := by
    intro X
    exact ⟨fun u => ⟨⟨u.left,u.right,u.nonneg,u.slope⟩,u.localBound,u.size,u.increments⟩,
      fun ⟨⟨a,b,c,d⟩,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩
  simp only [h,ofPred_and]
  refine hm.inter ((all_meas ?_).inter ((all_meas ?_).inter (all_meas ?_)))
  · intro j
    have he := node_meas l r (p.boundary j)
    apply measurableSet_le _ measurable_const
    unfold Broad.residual cdf density
    fun_prop
  · exact fun j => measurableSet_le (continuous_abs.measurable.comp (bridge_meas p l r j)) measurable_const
  exact fun j => measurableSet_le (continuous_abs.measurable.comp (delta_meas p l r j)) measurable_const

def bad (i : Activation.Block n) : Set (ℝ → ℕ) :=
  {z | let X := decode n z
       let p := activePlan n (binCount X (start i) (stop i))
       ¬ (Initial p X (start i) (stop i) (amplitude n) (increment n) ∧
         Witnesses p X (start i) (stop i) (floorWeight n))}

theorem bad_meas (i : Activation.Block n) : MeasurableSet (bad i) := by
  let S (N : ℕ) := {X : Sample n | Initial (activePlan n N) X (start i) (stop i)
      (amplitude n) (increment n) ∧ Witnesses (activePlan n N) X (start i) (stop i) (floorWeight n)}
  have hs (N : ℕ) : MeasurableSet (S N) := (init_meas ..).inter (witness_meas ..)
  have he : bad i = (decode n ⁻¹' ⋃ N : ℕ,
      ({X : Sample n | binCount X (start i) (stop i) = N} ∩ S N))ᶜ := by
    ext z
    simp only [bad,mem_ofPred_eq,mem_compl_iff,mem_preimage,mem_iUnion,mem_inter_iff,exists_eq_left',S]
  rw [he]
  exact ((MeasurableSet.iUnion (fun N => (measurableSet_eq_fun
    (PoissonGrid.count_meas measurable_const measurable_const) measurable_const).inter
      (hs N))).preimage (decode_meas n)).compl


theorem exception : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ i : Activation.Block n,
    (law n).real (record i ⁻¹' bad i) ≤ errorProb C n := by
  obtain ⟨C,hC⟩ := strong_transfer
  refine ⟨C,?_⟩
  filter_upwards [hC,scheduled_event] with n ht hs
  intro inst i
  obtain ⟨h,he⟩ := hs
  obtain ⟨E,hE,hp,hx⟩ := he
  apply ht i _ (bad_meas i)
  refine (measureReal_mono (μ:=iid n) (s₂:=E) ?_).trans (hp.trans ?_)
  · intro X hX
    by_contra h'
    have h0 := (hx X h').2.2 i
    exact hX ⟨h0.1,h0.2.1⟩
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem mixture_bad (i : Activation.Block n) :
    HasSum (fun m => MotionTest.weight n m *
      (iid m).real ((record i ∘ draw m) ⁻¹' bad i)) ((law n).real (record i ⁻¹' bad i)) := by
  let S := record i ⁻¹' bad i
  have hs : MeasurableSet S := (bad_meas i).preimage (record_meas i)
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb : ∀ w, |f w| ≤ 1 := by intro w; unfold f Set.indicator; split <;> simp
  have h := MotionTest.mixture (n:=n) hf hb
  have he (m : ℕ) : (∫ X, f (draw m X) ∂iid m) =
      (iid m).real ((record i ∘ draw m) ⁻¹' bad i) := by
    have he' : (fun X => f (draw m X)) = (draw m ⁻¹' S).indicator (fun _ => (1:ℝ)) := rfl
    rw [he',integral_indicator_const _ (hs.preimage (measurable_draw m)),smul_eq_mul,mul_one]
    rfl
  simp only [he] at h
  unfold f at h
  rw [integral_indicator_const _ hs,smul_eq_mul,mul_one] at h
  exact h

open Trace
variable [NeZero n] (A : Config n) (i : Activation.Block n)

theorem mean_energy (m : ℕ) (hc : cutoff n < n) :
    (∫ X, energy (MotionTest.velocity A 0 i) X ∂iid m) ≤ ordinaryCost n +
      (iid m).real ((record i ∘ draw m) ⁻¹' bad i)*roughCost n := by
  let S := (record i ∘ draw m) ⁻¹' bad i
  have hs : MeasurableSet S := (bad_meas i).preimage ((record_meas i).comp (measurable_draw m))
  let f := S.indicator (fun _ => roughCost n)
  have hf : Integrable f (iid m) := (integrable_const _).indicator hs
  have ho : 0 ≤ ordinaryCost n := by unfold ordinaryCost; positivity
  refine (integral_mono_ae (Trace.moment_le A 0 i m).1
    ((integrable_const (ordinaryCost n)).add hf) ?_).trans_eq ?_
  · filter_upwards [scheduled_energy A i m hc] with X hx
    by_cases h : X ∈ S
    · simp only [Pi.add_apply,f,indicator_of_mem h]
      exact hx.1.trans (le_add_of_nonneg_left ho)
    simp only [Pi.add_apply,f,indicator_of_notMem h,add_zero]
    exact hx.2 (by_contra fun hh => h hh)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hf,integral_const]
  unfold f
  rw [integral_indicator_const _ hs]
  simp [S]


theorem poisson_energy {C : ℝ} (hc : cutoff n < n)
    (he : (law n).real (record i ⁻¹' bad i) ≤ errorProb C n) (s : Finset ℕ) :
    ∑ m ∈ s, MotionTest.weight n m *
      (∫ X, energy (MotionTest.velocity A 0 i) X ∂iid m) ≤
      ordinaryCost n + errorProb C n * roughCost n := by
  have hw : HasSum (fun m => MotionTest.weight n m) 1 := by
    simpa only [MotionTest.weight,poissonMeasure_real_singleton] using
      hasSum_one_poissonMeasure (n:ℝ≥0)
  have hh := (hw.mul_right (ordinaryCost n)).add ((mixture_bad i).mul_right (roughCost n))
  rw [one_mul] at hh
  have hr : 0 ≤ roughCost n := by unfold roughCost; positivity
  have ho : 0 ≤ ordinaryCost n := by unfold ordinaryCost; positivity
  refine le_trans ?_ (add_le_add (le_refl (ordinaryCost n)) (mul_le_mul_of_nonneg_right he hr))
  refine le_trans ?_ ((hh.summable.sum_le_tsum s ?_).trans_eq hh.tsum_eq)
  · apply Finset.sum_le_sum
    intro m _
    apply (mul_le_mul_of_nonneg_left (mean_energy A i m hc)
      (show 0 ≤ MotionTest.weight n m from measureReal_nonneg)).trans_eq
    simp [mul_add,mul_assoc]
  intro m _
  have hw' : 0 ≤ MotionTest.weight n m := measureReal_nonneg
  positivity

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing
