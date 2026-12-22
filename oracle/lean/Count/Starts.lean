module

public import Count.FixedSample
public import Count.Knots

/-! Encode each occupied bin by its first observation in probability time.
The left knot can coincide with the observation. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

def before (w : Batch) (x : ℝ) : ℝ := ∑ i, if w.2 i < x then (1:ℝ) else 0

structure Starts (w : Batch) (v : ℝ → ℝ) (s : Finset ℝ) (l : ℝ → ℝ) : Prop where
  range : ∀ t ∈ s, t ∈ Ioc (0:ℝ) 1
  sample : ∀ t ∈ s, ∃ i, w.2 i = t
  left : ∀ t ∈ s, l t ≤ t
  order : ∀ t ∈ s, ∀ y ∈ s, t < y → t < l y
  gap : ∀ t ∈ s, ∀ i, w.2 i < t → w.2 i < l t
  knot : ∀ t ∈ s, √(w.1:ℝ) * v (l t) = before w (l t) - (w.1:ℝ) * l t

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {T : ℝ}

private theorem leading_index {e : ℝ × ℝ} (he : 0 < sampleMass X e.1 e.2) :
    ∃ i, X i ∈ Ico e.1 e.2 ∧ ∀ j, X j < X i → X j < e.1 := by
  rw [sampleMass_card] at he
  let S := Finset.univ.filter fun i => X i ∈ Ico e.1 e.2
  have hp : S.Nonempty := by
    by_contra hn
    have : S.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hn]; rfl
    change 0 < (S.card : ℝ) / n at he
    simp [this] at he
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S X hp
  have h := (Finset.mem_filter.mp hi).2
  refine ⟨i,h,fun j hj => lt_of_not_ge fun hj' => hj.not_ge (hmin j ?_)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj',hj.trans h.2⟩

private theorem sqrt_factor (hT : 0 < T) (hn : (n:ℝ) = T^3) :
    √(n:ℝ) = T * √T := by
  rw [hn, show T^3 = T^2*T by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]

theorem PartitionOn.starts (h : PartitionOn allowed B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) :
    ∃ (v : ℝ → ℝ) (s : Finset ℝ) (l : ℝ → ℝ),
      HasEnergyOn v 0 1 (2*n*totalLoss X B) ∧ s.card = occupied X B ∧
        Starts (sampleTimes n X) v s l := by
  have hn0 : 0 < (n:ℝ) := hn.symm ▸ (by positivity : 0 < T^3)
  let v := fun t => (fitCurve X B T (T*t)) / √T
  have hv : HasEnergyOn v 0 1 (2*n*totalLoss X B) := by
    have hu := h.fitCurve_energy X hT hn
    have hu' : HasEnergyOn (fitCurve X B T) 0 (0+T) (2*n*totalLoss X B) := by simpa
    simpa [v] using hu'.rescale hT 0
  have hx (i) : X i ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (hX i)
  let A := B.filter fun e => 0 < sampleMass X e.1 e.2
  have hf (e : ↥A) := leading_index (X := X) (e := e.val) (Finset.mem_filter.mp e.2).2
  choose z hz hmin using hf
  let f := fun e : ↥A => cdf (X (z e))
  let L := fun e : ↥A => cdf e.val.1
  have hB (e : ↥A) := (Finset.mem_filter.mp e.2).1
  have hL (e : ↥A) : e.val.1 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := h.proper _ (hB e)
    exact ⟨h₁,h₂.le.trans h₃⟩
  have hfi : Function.Injective f := by
    intro e d hed
    by_contra hne
    have he := strictMonoOn_cdf.injOn (hx (z e)) (hx (z d)) hed
    exact Set.disjoint_left.mp (h.disjoint (hB e) (hB d) (fun eq => hne (Subtype.ext eq)))
      (hz e) (he.symm ▸ hz d)
  let s := Finset.univ.image f
  let l := fun t => if ht : t ∈ s then L (Classical.choose (Finset.mem_image.mp ht)) else 0
  have hl (e : ↥A) : l (f e) = L e := by
    have he : f e ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [l,dite_eq_left he]
    exact congrArg L (hfi (Classical.choose_spec (Finset.mem_image.mp he)).2)
  refine ⟨v,s,l,hv,?_,?_⟩
  · unfold s
    rw [Finset.card_image_of_injective _ hfi, Finset.card_univ,
      Fintype.card_coe]
    rfl
  have lift {p : ℝ → Prop} (hp : ∀ e, p (f e)) : ∀ t ∈ s, p t := by
    intro t ht
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht
    exact hp e
  constructor
  · apply lift
    intro e
    have h0 := strictMonoOn_cdf (left_mem_Icc.mpr zero_le_one) (hx (z e)) (hX _).1
    have h1 := strictMonoOn_cdf (hx (z e)) (right_mem_Icc.mpr zero_le_one) (hX _).2
    exact ⟨by simpa [cdf,f] using h0,by simpa [cdf,f] using h1.le⟩
  · exact lift (fun e => ⟨z e,rfl⟩)
  · apply lift
    intro e
    rw [hl]
    exact strictMonoOn_cdf.monotoneOn (hL e) (hx _) (hz e).1
  · apply lift
    intro e
    apply lift
    intro d hed
    rw [hl]
    rcases h.sep _ (hB e) _ (hB d) with he|he|he
    · exact (hed.ne (congrArg f (Subtype.ext he))).elim
    · exact strictMonoOn_cdf (hx _) (hL d) ((hz e).2.trans_le he)
    · exact (hed.not_ge (strictMonoOn_cdf.monotoneOn (hx _) (hx _)
        ((hz d).2.le.trans (he.trans (hz e).1)))).elim
  · apply lift
    intro e i hi
    rw [hl]
    have hi' := (strictMonoOn_cdf.lt_iff_lt (hx i) (hx (z e))).mp hi
    exact strictMonoOn_cdf (hx i) (hL e) (hmin e i hi')
  · apply lift
    intro e
    rw [hl]
    change √(n:ℝ) * (fitCurve X B T (T*cdf e.val.1) / √T) =
      (∑ i, if cdf (X i) < cdf e.val.1 then (1:ℝ) else 0) - (n:ℝ)*cdf e.val.1
    rw [fitCurve_eq X B hT (hL e), h.integral_eq_fittedCDF (fun i => (hx i).1) (hB e)
      ⟨le_rfl,(h.proper _ (hB e)).2.1.le⟩, fittedCDF, sub_self, zero_mul, add_zero, leftCDF,
      sqrt_factor hT hn]
    simp_rw [fun i => strictMonoOn_cdf.lt_iff_lt (hx i) (hL e)]
    field_simp
    rw [hn]

end OracleCount
