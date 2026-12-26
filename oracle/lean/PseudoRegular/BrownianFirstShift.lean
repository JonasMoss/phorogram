module

public import PseudoRegular.ZeroHausdorff
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Tactic

/-!
# Fresh Brownian increments immediately after a first visit

Approximate the first visit from strictly above by the next grid point.
Its choice is determined by the path up to the grid point. Summing over
the grid gives exactly the Brownian law for the following unit window.
Continuity of each path then passes the identity to the first visit.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

private theorem firstAt_past (h : IsBrownianReal W P) (b : ℝ) {t q : ℝ}
    (ht : 0 < t) (hq : q ≤ t) :
    ∀ᵐ ω ∂P, firstAt b (windowMk h 0 1 ω) < q ↔
      1 < q ∨ t * firstAt b (windowMk h 0 t ω) < q := by
  filter_upwards [windowMk_ae h 0 1,windowMk_ae h 0 t] with ω hw hv
  have he (u v : I) (hu : u.val = t*v.val) :
      windowMk h 0 1 ω u = windowMk h 0 t ω v := by simp [hw,hv,hu]
  have hf := firstAt_least b (windowMk h 0 1 ω)
  have hg := firstAt_least b (windowMk h 0 t ω)
  by_cases ha : 1 < q
  · exact iff_of_true ((firstAt_mem b _).2.trans_lt ha) (Or.inl ha)
  rw [or_iff_right ha]
  constructor
  · intro hx
    rcases hf.1 with h1 | ⟨u,hu,hu'⟩
    · exact (ha (h1 ▸ hx)).elim
    rw [← hu'] at hx
    let v : I := ⟨u.val/t,div_nonneg u.property.1 ht.le,(div_le_one ht).mpr (hx.le.trans hq)⟩
    have hv' : u.val = t*v.val := (mul_div_cancel₀ _ ht.ne').symm
    have hy : windowMk h 0 t ω v = b := (he u v hv').symm.trans hu
    exact (mul_le_mul_of_nonneg_left (hg.2 (Or.inr ⟨v,hy,rfl⟩)) ht.le).trans_lt (hv' ▸ hx)
  intro hx
  rcases hg.1 with h1 | ⟨v,hv',hv''⟩
  · rw [h1,mul_one] at hx
    exact (hx.not_ge hq).elim
  rw [← hv''] at hx
  let u : I := ⟨t*v.val,mul_nonneg ht.le v.property.1,hx.le.trans (not_lt.mp ha)⟩
  have hy : windowMk h 0 1 ω u = b := (he u v rfl).trans hv'
  exact (hf.2 (Or.inr ⟨u,hy,rfl⟩)).trans_lt hx

private def firstIndex (b A : ℝ) (f : Path) : ℕ := ⌊firstAt b f * A⌋₊

private theorem firstIndex_meas (b A : ℝ) : Measurable (firstIndex b A) := by
  have hm : Measurable (fun x : ℝ => ⌊x⌋₊) := Monotone.measurable fun _ _ h => Nat.floor_mono h
  exact hm.comp ((firstAt_meas b).mul_const _)

private theorem firstIndex_stop (h : IsBrownianReal W P) (b : ℝ) {A : ℝ} (hA : 0 < A)
    (i : ℕ) :
    ∃ E : Set Path, MeasurableSet E ∧ {ω | firstIndex b A (windowMk h 0 1 ω) = i} =ᵐ[P]
      windowMk h 0 (((i:ℝ)+1)/A) ⁻¹' E := by
  let t := ((i:ℝ)+1)/A
  have ht : 0 < t := by unfold t; positivity
  have hl : (i:ℝ)/A ≤ t := div_le_div_of_nonneg_right (by linarith) hA.le
  let F := fun q : ℝ => {x : Path | 1 < q ∨ t * firstAt b x < q}
  have hm (q) : MeasurableSet (F q) := by
    simp only [F,ofPred_or]
    exact (measurableSet_lt measurable_const measurable_const).union
      (measurableSet_lt ((firstAt_meas b).const_mul t) measurable_const)
  refine ⟨(F (i/A))ᶜ ∩ F t,(hm _).compl.inter (hm _),?_⟩
  filter_upwards [firstAt_past h b ht hl,firstAt_past h b ht le_rfl] with ω h1 h2
  simp only [mem_ofPred_eq,mem_preimage,mem_inter_iff,mem_compl_iff,F]
  rw [← h1,← h2,not_lt,div_le_iff₀ hA]
  unfold t firstIndex
  rw [lt_div_iff₀ hA,Nat.floor_eq_iff (mul_nonneg (firstAt_mem _ _).1 hA.le)]

private theorem firstIndex_indep (h : IsBrownianReal W P) (b : ℝ) {A : ℝ} (hA : 0 < A)
    (i : ℕ) {S : Set Path} (hS : MeasurableSet S) :
    P ({ω | firstIndex b A (windowMk h 0 1 ω) = i} ∩ windowMk h (((i:ℝ)+1)/A) 1 ⁻¹' S) =
      P {ω | firstIndex b A (windowMk h 0 1 ω) = i} * P.map (windowMk h 0 1) S := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let t := ((i:ℝ)+1)/A
  have ht : 0 ≤ t := by unfold t; positivity
  let a := fun i : Bool => if i then t else 0
  let d := fun i : Bool => if i then 1 else t
  have hd : ∀ i, 0 ≤ d i := by intro i; cases i <;> simp [d,ht]
  have hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i := by
    intro i j
    cases i <;> cases j <;> simp [a,d]
  have hi : IndepFun (windowMk h 0 t) (windowMk h t 1) P := by
    simpa only [a,d,Bool.false_eq_true, ite_false, ite_true] using
      (windowMk_indep h hd hs).indepFun (by decide : false ≠ true)
  obtain ⟨E,hE,he⟩ := firstIndex_stop h b hA i
  have hv : (windowMk h t 1 ⁻¹' S) =ᵐ[P] (windowMk h t 1 ⁻¹' S) := by rfl
  rw [measure_congr (he.inter hv), measure_congr he,
    hi.measure_inter_preimage_eq_mul _ _ hE hS,← Measure.map_apply (windowMk_meas h _ _) hS,
    windowMk_law h ht zero_lt_one,windowMk_law h le_rfl zero_lt_one]

/-- A countably valued stopping index, with the same fresh law in every cell. -/
private theorem fresh_law {J : Ω → ℕ} {T : ℕ → Ω → Path}
    [IsProbabilityMeasure P] {μ : Measure Path}
    (hj : Measurable J) (ht : ∀ i, Measurable (T i))
    (hi : ∀ i : ℕ, ∀ S, MeasurableSet S →
      P ({ω | J ω = i} ∩ T i ⁻¹' S) = P {ω | J ω = i} * μ S) :
    MeasurePreserving (fun ω => T (J ω) ω) P μ := by
  have hm : Measurable (fun ω => T (J ω) ω) :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × Ω => T p.1 p.2) ht).comp
      (hj.prodMk measurable_id)
  refine ⟨hm,?_⟩
  ext S hS
  let A := fun i => {ω | J ω = i}
  have ha : ∀ i, MeasurableSet (A i) := fun _ => measurableSet_eq_fun hj measurable_const
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j h
    exact disjoint_left.mpr fun _ hi hj => h (Eq.trans hi.symm hj)
  have he : (fun ω => T (J ω) ω) ⁻¹' S = ⋃ i, A i ∩ T i ⁻¹' S := by
    ext ω
    simp [A]
  have he' : (⋃ i, A i) = univ := by ext ω; simp [A]
  rw [Measure.map_apply hm hS,he,measure_iUnion
    (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
    (fun i => (ha i).inter (ht i hS))]
  simp_rw [show ∀ i, P (A i ∩ T i ⁻¹' S) = P (A i) * μ S from fun i => hi i S hS]
  rw [ENNReal.tsum_mul_right,← measure_iUnion hd ha,he',measure_univ,one_mul]

private def freshApprox (h : IsBrownianReal W P) (b : ℝ) (n : ℕ) (ω : Ω) : Path :=
  let A := (n:ℝ)+1
  windowMk h (((firstIndex b A (windowMk h 0 1 ω):ℝ)+1)/A) 1 ω

private theorem freshApprox_law (h : IsBrownianReal W P) (b : ℝ) (n : ℕ) :
    MeasurePreserving (freshApprox h b n) P (P.map (windowMk h 0 1)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let A := (n:ℝ)+1
  refine fresh_law (T := fun i => windowMk h (((i:ℝ)+1)/A) 1)
    ((firstIndex_meas b A).comp (windowMk_meas h _ _)) (fun _ => windowMk_meas h _ _)
    (fun i S hS => firstIndex_indep h b (show 0 < A by unfold A; positivity) i hS)

private theorem index_tendsto (b : ℝ) (x : Path) : Tendsto
    (fun n : ℕ => ((firstIndex b (n+1) x:ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 (firstAt b x)) := by
  have hb := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (firstAt b x)
  rw [add_zero] at hb
  have hn (i : ℕ) : (firstIndex b (i+1) x : ℝ) ≤ firstAt b x * (i+1) ∧
      firstAt b x * (i+1) < (firstIndex b (i+1) x : ℝ)+1 :=
    (Nat.floor_eq_iff (mul_nonneg (firstAt_mem b x).1 (by positivity))).mp rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb ?_ ?_
  · exact fun i => (le_div_iff₀ (by positivity)).mpr (hn i).2.le
  intro i
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact add_le_add_left (hn i).1 _

/-- The first unit window after the first visit (or after time 1 if
unvisited) has the original Brownian law. -/
theorem brownian_first_shift (h : IsBrownianReal W P) (b : ℝ) :
    IdentDistrib (fun ω => brownianWindow W (firstAt b (windowMk h 0 1 ω)) 1 ω)
      (windowMk h 0 1) P P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let Y := fun ω => brownianWindow W (firstAt b (windowMk h 0 1 ω)) 1 ω
  have hm (n) := (freshApprox_law h b n).measurable.aemeasurable (μ := P)
  have ha : ∀ᵐ ω ∂P, Tendsto (fun n => freshApprox h b n ω) atTop (𝓝 (Y ω)) := by
    have he := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun i : ℕ =>
      (brownianWindow_meas h (((i:ℝ)+1)/((n:ℝ)+1)) 1).ae_eq_mk
    filter_upwards [h.cont,he] with ω hc hw
    have ht : Continuous (fun t => brownianWindow W t 1 ω) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      simp only [brownianWindow,hc,dite_eq_left,ContinuousMap.coe_mk]
      fun_prop
    refine (ht.continuousAt.tendsto.comp (index_tendsto b (windowMk h 0 1 ω))).congr' ?_
    exact Eventually.of_forall fun n => hw n (firstIndex b (n+1) (windowMk h 0 1 ω))
  have hY := aemeasurable_of_tendsto_metrizable_ae atTop hm ha
  have hf := (windowMk_meas h 0 1).aemeasurable (μ := P)
  have hi (i) : IdentDistrib (freshApprox h b i) (windowMk h 0 1) P P :=
    ⟨hm i,hf,(freshApprox_law h b i).map_eq⟩
  exact ⟨hY,hf,tendstoInDistribution_unique (freshApprox h b)
    (tendstoInDistribution_of_ae_tendsto hm hY ha)
    (tendstoInDistribution_of_identDistrib 0 (fun j => (hi 0).trans (hi j).symm) (hi 0))⟩

end OracleCount.PseudoRegular
