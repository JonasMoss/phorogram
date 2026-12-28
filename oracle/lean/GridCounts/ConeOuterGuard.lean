module
public import GridCounts.ConeGuard
public import GridCounts.ConeOuter
public import PseudoRegular.ReverseWindow
import Mathlib.Data.Finset.Sort

/-!
# Linear guards for continuous Brownian wings

For the outer windows of Lemma 1 in oracle/notes/ratio-one-general.md,
§3. Apply the discrete exponential bound to any finite set of times.
Pass to a countable dense set and use continuity. Time reversal gives
the guard read from the opposite endpoint.
-/

open MeasureTheory ProbabilityTheory Set Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {a d : ℝ}

/-- A finite collection of sites can be visited by a nondecreasing walk
that starts at zero, allowing repeated endpoints. -/
private theorem visit (s : Finset I) :
    ∃ v : ℕ → I, v 0 = 0 ∧ Monotone v ∧ ∀ x ∈ s, ∃ i ≤ s.card, v i = x := by
  let e := s.orderEmbOfFin rfl
  let v : ℕ → I := fun i =>
    if i = 0 then 0 else if h : i-1 < s.card then e ⟨i-1,h⟩ else 1
  refine ⟨v, by simp [v], ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · have hv : v i = 0 := by simp [v, hi]
      rw [hv]
      exact (v j).property.1
    have hj : j ≠ 0 := by omega
    by_cases hj' : j-1 < s.card
    · have hi' : i-1 < s.card := by omega
      simp only [v, hi, hj, ite_false, hj', hi', dite_true]
      exact e.monotone (show (⟨i-1, hi'⟩ : Fin s.card) ≤ ⟨j-1, hj'⟩ from Nat.sub_le_sub_right hij _)
    · have hv : v j = 1 := by simp [v, hj, hj']
      rw [hv]
      exact (v i).property.2
  · intro x hx
    obtain ⟨k,rfl⟩ : x ∈ range e := by rw [s.range_orderEmbOfFin]; exact hx
    exact ⟨k.val+1,k.isLt,by simp [v,k.isLt]⟩

private theorem finite_guard (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d)
    (R : ℝ) (s : Finset I) :
    P.real {ω | ∃ u ∈ s, R ≤ d*u.val ∧
      20 + d*u.val < |windowMk h a d ω u - windowMk h a d ω 0|} ≤ 2*exp (-(20+R/2)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨v,hv0,hv,hvs⟩ := visit s
  let T := fun i => d * (v i).val
  let b := fun i => a + T i
  let Δ := fun i => T (i+1) - T i
  have ht : Monotone T := fun _ _ hij => mul_le_mul_of_nonneg_left (hv hij) hd.le
  have ht0 : T 0 = 0 := by simp [T,hv0]
  have hk (i : ℕ) : 0 ≤ T i := ht0 ▸ ht (Nat.zero_le i)
  have hΔ (i : ℕ) : 0 ≤ Δ i := sub_nonneg.mpr (ht (Nat.le_succ _))
  have hsep (i j : ℕ) (hne : i ≠ j) : b i + Δ i ≤ b j ∨ b j + Δ j ≤ b i := by
    unfold b Δ
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact Or.inl (by linarith only [ht hlt])
    · exact Or.inr (by linarith only [ht hgt])
  let X := fun (i : ℕ) (ω : Ω) => windowMk h a d ω (v i)
  let D := fun (i : ℕ) (ω : Ω) => windowMk h (b i) (Δ i) ω 1
  have he (i : ℕ) : step X i =ᵐ[P] D i := by
    filter_upwards [windowMk_ae h a d, windowMk_ae h (b i) (Δ i)] with ω h1 h2
    have hb : b i + Δ i = b (i+1) := by unfold b Δ; ring
    simp only [step, X, D, h1, h2, show (1 : I).val = 1 by rfl, mul_one, hb,
      sub_sub_sub_cancel_right, b, T]
  have hmx (i : ℕ) : Measurable (X i) :=
    (ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)
  have hm (i : ℕ) : Measurable (step X i) := (hmx _).sub (hmx _)
  have hi : iIndepFun (step X) P :=
    iIndepFun.congr (fun i => (he i).symm) ((windowMk_indep h hΔ hsep).comp
      (fun _ x => x 1) (fun _ => ContinuousMap.measurable_eval _))
  have hg (i : ℕ) (u : ℝ) : GuardMGF P (step X i) (Δ i) u (1/2) := by
    have hi' : HasLaw (D i) (gaussianReal 0 (Δ i).toNNReal) P :=
      ⟨((ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)).aemeasurable,
        window_endpoint h (add_nonneg ha (hk i)) (hΔ i)⟩
    exact GuardMGF.gaussian (hi'.congr (he i)) (by rw [Real.coe_toNNReal _ (hΔ i)]; linarith)
  have hb := GuardMGF.both_sides (N := s.card) (t := 1) (C := 1/2)
    hm hi ht ht0 (by norm_num) (by norm_num) (fun i _ u _ => hg i u) 20 R
  norm_num only [neg_mul, one_mul] at hb
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hb
  rintro ω ⟨u,hu,huR,hbad⟩
  obtain ⟨i,hi',rfl⟩ := hvs u hu
  exact ⟨i,hi',huR,by simpa only [X,hv0,T] using hbad.le⟩

/-- The linear barrier is imposed only after R units of physical time. -/
def rightGuardAfter (d R : ℝ) : Set Path :=
  {x | ∀ v : I, R ≤ d*v.val → |x v| ≤ 20 + d*v.val}

theorem rightGuardAfter_closed (d R : ℝ) : IsClosed (rightGuardAfter d R) := by
  simp only [rightGuardAfter, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

/-- Sample a dense set in the restricted time interval. This includes the
case where only the final endpoint is tested. -/
theorem rightGuardAfter_tail (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d)
    {R : ℝ} (hR : R ≤ d) :
    P.real {ω | windowMk h a d ω ∈ rightGuardAfter d R}ᶜ ≤ 2*exp (-(20+R/2)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let J := {v : I // R ≤ d*v.val}
  have : Nonempty J := ⟨⟨1,by simpa using hR⟩⟩
  let t (i : ℕ) : I := (denseSeq J i).val
  let s := fun n => (Finset.range n).image t
  let E := fun n : ℕ => {ω | ∃ u ∈ s n, R ≤ d*u.val ∧
    20 + d*u.val < |windowMk h a d ω u - windowMk h a d ω 0|}
  have hm : Monotone E := by
    rintro i j hij ω ⟨u, hu, hx⟩
    exact ⟨u,Finset.image_mono t (Finset.range_mono hij) hu,hx⟩
  have hs : {ω | windowMk h a d ω ∈ rightGuardAfter d R}ᶜ ≤ᵐ[P] ⋃ n, E n := by
    filter_upwards [windowMk_ae h a d] with ω hω
    intro hbad
    by_contra hn
    apply hbad
    intro v hv
    suffices ∀ w : J, |windowMk h a d ω w.val| ≤ 20+d*w.val.val from this ⟨v,hv⟩
    intro w
    have hc : IsClosed {w : J | |windowMk h a d ω w.val| ≤ 20+d*w.val.val} := by
      unfold J
      exact isClosed_le (by fun_prop) (by fun_prop)
    refine (denseRange_denseSeq J).induction_on w hc ?_
    intro i
    by_contra! hi
    apply hn
    have h0 : windowMk h a d ω 0 = 0 := by simp [hω]
    refine mem_iUnion.mpr ⟨i+1,t i,Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_self i)),(denseSeq J i).property,?_⟩
    simpa only [h0,sub_zero,t] using hi
  have hpos : 0 ≤ 2*exp (-(20+R/2)) := by positivity
  apply ENNReal.toReal_le_of_le_ofReal hpos
  refine (measure_mono_ae hs).trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hpos).mpr
    (finite_guard h ha hd R (s n))

/-- The right guard fails with probability at most twice exp(-20),
uniformly in the starting time and duration of the wing. -/
theorem rightGuard_tail (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    P.real {ω | windowMk h a d ω ∈ rightGuard d}ᶜ ≤ 2*exp (-20) := by
  have he : rightGuardAfter d 0 = rightGuard d :=
    Set.ext fun _ => ⟨fun hx v => hx v (mul_nonneg hd.le v.property.1), fun hx v _ => hx v⟩
  simpa only [he, zero_div, add_zero] using rightGuardAfter_tail h ha hd hd.le

theorem rightGuard_prob (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    1/2 ≤ P.real {ω | windowMk h a d ω ∈ rightGuard d} := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm : MeasurableSet {ω | windowMk h a d ω ∈ rightGuard d} :=
    (windowMk_meas h a d) (rightGuard_closed d).measurableSet
  have hb := rightGuard_tail h ha hd
  rw [probReal_compl_eq_one_sub hm, exp_neg, ← div_eq_mul_inv] at hb
  have he : (2:ℝ)/exp 20 ≤ 1/2 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp 20]
  linarith

private theorem reverse_unit (h : IsBrownianReal W P) :
    P.map (reverseWindow ∘ brownianWindow W 0 1) = P.map (brownianWindow W 0 1) := by
  have hm := brownianWindow_meas h 0 1
  refine window_unit_law (reverse_preBrownian h.toIsPreBrownianReal) h.toIsPreBrownianReal
    (reverseWindow_meas.comp_aemeasurable hm) hm ?_ (brownianWindow_unit h)
  filter_upwards [brownianWindow_unit h] with ω hω u
  have hu : u.val.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_mono u.property.2
  have he : (1-u.val).toNNReal = 1-u.val.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr u.property.2), NNReal.coe_sub hu,
      Real.coe_toNNReal _ u.property.1, NNReal.coe_one]
  simp only [Function.comp_apply, reverseWindow, ContinuousMap.coe_mk, hω,
    unitInterval.coe_symm_eq, he, show (1:I).val = 1 from rfl, Real.toNNReal_one, max_eq_right hu]

/-- A Brownian window has the same law read from either endpoint. -/
theorem windowMk_reverse_law (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    P.map (reverseWindow ∘ windowMk h a d) = P.map (windowMk h a d) := by
  have hs : Measurable (fun x : Path => √d • x) :=
    ((continuous_const (y := √d)).smul (continuous_id (X := Path))).measurable
  have he : reverseWindow ∘ (fun x : Path => √d • x) =
      (fun x : Path => √d • x) ∘ reverseWindow := by
    ext f u
    simp only [Function.comp_apply, reverseWindow, ContinuousMap.coe_mk, smul_apply, smul_sub]
  rw [← Measure.map_map reverseWindow_meas (windowMk_meas h _ _), windowMk_law h ha hd,
    Measure.map_map reverseWindow_meas hs, he, ← Measure.map_map hs reverseWindow_meas,
    AEMeasurable.map_map_of_aemeasurable reverseWindow_meas.aemeasurable
      (brownianWindow_meas h 0 1), reverse_unit h]

/-- Reading increments backwards makes the two guard probabilities equal. -/
theorem leftGuard_eq_rightGuard (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    P.real {ω | windowMk h a d ω ∈ leftGuard d} =
    P.real {ω | windowMk h a d ω ∈ rightGuard d} := by
  have he : {ω | windowMk h a d ω ∈ leftGuard d} =
      (reverseWindow ∘ windowMk h a d) ⁻¹' rightGuard d := by
    ext ω
    constructor
    · intro hw v
      have hv := hw (unitInterval.symm v)
      simpa only [Function.comp_apply, reverseWindow, ContinuousMap.coe_mk,
        unitInterval.coe_symm_eq, sub_sub_cancel] using hv
    · intro hw v
      have hv := hw (unitInterval.symm v)
      simpa only [Function.comp_apply, reverseWindow, ContinuousMap.coe_mk,
        unitInterval.coe_symm_eq, unitInterval.symm_symm] using hv
  have hm := (rightGuard_closed d).measurableSet
  rw [he, measureReal_def,
    ← Measure.map_apply (reverseWindow_meas.comp (windowMk_meas h _ _)) hm,
    windowMk_reverse_law h ha hd, Measure.map_apply (windowMk_meas h _ _) hm]
  rfl

theorem leftGuard_prob (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    1/2 ≤ P.real {ω | windowMk h a d ω ∈ leftGuard d} := by
  rw [leftGuard_eq_rightGuard h ha hd]
  exact rightGuard_prob h ha hd

end OracleCount.GridCone
