module

public import GridCounts.StepCell
public import GridCounts.StepSum

/-! A walk of Q cells that starts near a strip of height h meets the strip
with probability bounded below, once the expected time in the strip is at
least one. Second moments of the number of visits suffice. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem root_sum (Q : ℕ) : ∑ j ∈ Finset.range Q, 1/√((j:ℝ)+1) ≤ 2*√(Q:ℝ) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((Q:ℝ)+1) := sqrt_pos.mpr (by positivity)
    have h2 := sqrt_nonneg (Q:ℝ)
    have e1 := mul_self_sqrt (show (0:ℝ) ≤ (Q:ℝ)+1 by positivity)
    have e2 := mul_self_sqrt (show (0:ℝ) ≤ (Q:ℝ) by positivity)
    have : 1/√((Q:ℝ)+1) ≤ 2*√((Q:ℝ)+1) - 2*√(Q:ℝ) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((Q:ℝ)+1) - √(Q:ℝ))]
    push_cast
    linarith

theorem root_sum_after (Q i : ℕ) :
    ∑ j ∈ (Finset.Ioc (Q/2) Q).filter (fun j => i < j), 1/√((j:ℝ)-i) ≤ 2*√(Q:ℝ) := by
  refine le_trans ?_ (root_sum Q)
  have e : ∀ j ∈ (Finset.Ioc (Q/2) Q).filter (fun j => i < j), 1/√((j:ℝ)-i) = 1/√(((j-i-1:ℕ):ℝ)+1) := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    congr 2
    have : ((j-i-1+1:ℕ):ℝ) = (j:ℝ)-i := by rw [Nat.sub_add_cancel (by omega),Nat.cast_sub h.le]
    rw [← this]; push_cast; ring
  rw [Finset.sum_congr rfl e,← Finset.sum_image (f := fun j : ℕ => 1/√((j:ℝ)+1)) (g := fun j => j-i-1)]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
      have := (Finset.mem_Ioc.mp h1).2
      exact Finset.mem_range.mpr (by omega)
    · exact fun _ _ _ => by positivity
  · intro j hj j' hj' h
    have h1 := (Finset.mem_filter.mp hj).2
    have h2 := (Finset.mem_filter.mp hj').2
    simp only at h
    omega

/-- Upper bound for an interval of counts. -/
theorem countInterval_upper {P : Measure Batch} [IsProbabilityMeasure P] {A : Set ℝ} {p x h : ℝ}
    (hh : 0 ≤ h) (hp : ∀ k : ℕ, P.real {w | countIn A w = k} ≤ p) :
    P.real {w | x < (countIn A w:ℝ) ∧ (countIn A w:ℝ) < x+h} ≤ (h+1)*p := by
  let N := ⌈x+h⌉₊+1
  let S := (Finset.range N).filter fun k : ℕ => x ≤ (k:ℝ) ∧ (k:ℝ) ≤ x+h
  have hp0 : 0 ≤ p := measureReal_nonneg.trans (hp 0)
  have hsub : {w | x < (countIn A w:ℝ) ∧ (countIn A w:ℝ) < x+h} ⊆ ⋃ k ∈ S, {w | countIn A w = k} := by
    intro w hw
    refine mem_iUnion₂.mpr ⟨countIn A w,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hw.1.le,hw.2.le⟩,rfl⟩
    have : (countIn A w:ℝ) ≤ ⌈x+h⌉₊ := hw.2.le.trans (Nat.le_ceil _)
    have : countIn A w ≤ ⌈x+h⌉₊ := by exact_mod_cast this
    unfold N; omega
  calc _ ≤ P.real (⋃ k ∈ S, {w | countIn A w = k}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ S, P.real {w | countIn A w = k} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ S, p := Finset.sum_le_sum fun k _ => hp k
    _ = S.card*p := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_nat_between N x h hh) hp0

theorem interval_lower {P : Measure Batch} [IsProbabilityMeasure P] {A : Set ℝ} (hA : MeasurableSet A)
    {p x h : ℝ} (hx : 0 ≤ x) (hh : 2 ≤ h) (hp0 : 0 ≤ p)
    (hp : ∀ k : ℕ, x < (k:ℝ) → (k:ℝ) < x+h → p ≤ P.real {w | countIn A w = k}) :
    h/2*p ≤ P.real {w | x < (countIn A w:ℝ) ∧ (countIn A w:ℝ) < x+h} := by
  let m := ⌈h-1⌉₊
  let S := (Finset.range m).image fun j => ⌊x⌋₊+1+j
  have hS {k} (hk : k ∈ S) : x < (k:ℝ) ∧ (k:ℝ) < x+h := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have h1 := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
    have h2 := Nat.lt_floor_add_one x
    have h3 := Nat.floor_le hx
    push_cast
    constructor
    · have : (0:ℝ) ≤ j := by positivity
      linarith
    · linarith
  have hcard : h/2 ≤ (S.card:ℝ) := by
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),Finset.card_range]
    have := Nat.le_ceil (h-1)
    linarith
  calc h/2*p ≤ S.card*p := mul_le_mul_of_nonneg_right hcard hp0
    _ = ∑ _ ∈ S, p := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, P.real {w | countIn A w = k} := Finset.sum_le_sum fun k hk => hp k (hS hk).1 (hS hk).2
    _ = P.real (⋃ k ∈ S, {w | countIn A w = k}) := by
      rw [measureReal_biUnion_finset]
      · intro i _ j _ hij
        exact disjoint_left.mpr fun w hw hw' => hij (hw.symm.trans hw')
      · exact fun k _ => measurable_countIn hA (measurableSet_singleton k)
    _ ≤ _ := by
      refine measureReal_mono (iUnion₂_subset fun k hk w hw => ?_) (measure_ne_top _ _)
      change _ < _ ∧ _ < _
      rw [show countIn A w = k from hw]
      exact hS hk

/-- Second moments, in the form of a square that majorizes the indicator. -/
theorem none_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    (I : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ I, MeasurableSet (A i)) (t : ℝ) :
    P.real {w | ∀ i ∈ I, w ∉ A i} ≤
      1 - 2*t*∑ i ∈ I, P.real (A i) + t^2*∑ i ∈ I, ∑ j ∈ I, P.real (A i ∩ A j) := by
  let f (i : ι) : Ω → ℝ := (A i).indicator 1
  let N : Set Ω := {w | ∀ i ∈ I, w ∉ A i}
  have hN : MeasurableSet N := by
    have e : N = ⋂ i ∈ I, (A i)ᶜ := by ext w; simp [N]
    rw [e]
    exact Finset.measurableSet_biInter I fun i hi => (hA i hi).compl
  have hi1 (i) (hi : i ∈ I) : Integrable (f i) P := (integrable_const (1:ℝ)).indicator (hA i hi)
  have hi2 (i) (hi : i ∈ I) (j) (hj : j ∈ I) : Integrable (fun w => f i w*f j w) P := by
    have e : (fun w => f i w*f j w) = (A i ∩ A j).indicator 1 := by
      ext w; simp only [f,← inter_indicator_mul]; simp [indicator]
    rw [e]; exact (integrable_const (1:ℝ)).indicator ((hA i hi).inter (hA j hj))
  have hv1 (i) (hi : i ∈ I) : ∫ w, f i w ∂P = P.real (A i) := integral_indicator_one (hA i hi)
  have hv2 (i) (hi : i ∈ I) (j) (hj : j ∈ I) : ∫ w, f i w*f j w ∂P = P.real (A i ∩ A j) := by
    have e : (fun w => f i w*f j w) = (A i ∩ A j).indicator 1 := by
      ext w; simp only [f,← inter_indicator_mul]; simp [indicator]
    rw [e]; exact integral_indicator_one ((hA i hi).inter (hA j hj))
  have hI1 : Integrable (fun w => 2*t*∑ i ∈ I, f i w) P := (integrable_finsetSum _ hi1).const_mul _
  have hI2 : Integrable (fun w => t^2*∑ i ∈ I, ∑ j ∈ I, f i w*f j w) P :=
    (integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hi2 i hi j hj).const_mul _
  have hle : ∫ w, N.indicator 1 w ∂P ≤
      ∫ w, (1 - 2*t*∑ i ∈ I, f i w + t^2*∑ i ∈ I, ∑ j ∈ I, f i w*f j w) ∂P := by
    refine integral_mono ((integrable_const (1:ℝ)).indicator hN) (((integrable_const _).sub hI1).add hI2) fun w => ?_
    have e : ∑ i ∈ I, ∑ j ∈ I, f i w*f j w = (∑ i ∈ I, f i w)^2 := by rw [sq,Finset.sum_mul_sum]
    simp only
    rw [e]
    by_cases hw : w ∈ N
    · have h0 : ∑ i ∈ I, f i w = 0 := Finset.sum_eq_zero fun i hi => indicator_of_notMem (hw i hi) _
      rw [h0,indicator_of_mem hw]; simp
    · rw [indicator_of_notMem hw]
      nlinarith [sq_nonneg (1-t*∑ i ∈ I, f i w)]
  rw [integral_indicator_one hN] at hle
  refine hle.trans (le_of_eq ?_)
  have e1 : ∫ w, (1 - 2*t*∑ i ∈ I, f i w + t^2*∑ i ∈ I, ∑ j ∈ I, f i w*f j w) ∂P =
      (∫ w, (1 - 2*t*∑ i ∈ I, f i w) ∂P) + ∫ w, t^2*∑ i ∈ I, ∑ j ∈ I, f i w*f j w ∂P :=
    integral_add ((integrable_const _).sub hI1) hI2
  rw [e1,integral_sub (integrable_const _) hI1,integral_const_mul,integral_const_mul,
    integral_finsetSum _ hi1,integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hi2 i hi j hj]
  rw [Finset.sum_congr rfl hv1,Finset.sum_congr rfl fun i hi =>
    (integral_finsetSum _ fun j hj => hi2 i hi j hj).trans (Finset.sum_congr rfl fun j hj => hv2 i hi j hj)]
  simp

end OracleCount
