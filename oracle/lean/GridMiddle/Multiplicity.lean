module

public import Count.GridCounts
public import Count.CrossSlots

/-! A fixed number of robust crossings per occupied bin suffices on
the entire quadratic scale. Separate interior crossings by a profitable
split and pack the remaining ones by their distance from an endpoint. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {l r u v β κ A : ℝ}

private theorem pair_bound (fit : GridMinimizer X G B) (he : (l,r) ∈ B)
    (hn : 0 < n) (hg : 0 < G) (hk : 0 < κ) (ha : 0 < A)
    (size : 2*κ ≤ A^2/72) (small : 4*(κ/n^2) ≤ β/n) (mesh : 3/(G:ℝ) ≤ κ/n^2)
    (loss : (n:ℝ)*sampleLoss X l r ≤ 3/4)
    (hu : l ≤ u) (hv : v ≤ r) (huv : u < v)
    (cu : RobustCrossing X l r (β/n) u) (cv : RobustCrossing X l r (β/n) v) :
    β/n/3 ≤ v-u ∧ (u-l < A/(6*n) ∨ r-v < A/(6*n)) := by
  obtain ⟨hl,hlr,hr⟩ := fit.valid.proper _ he
  have hH := sampleHeight_le hn hlr hr loss
  let z := fun t => fittedCDF X l r t - leftCDF X t
  have hf (s t : ℝ) (hst : s ≤ t) :
      fittedCDF X l r t - fittedCDF X l r s ≤ 3 * (t - s) := by
    unfold fittedCDF
    linarith [mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hst)]
  have start (t : ℝ) (ht : u < t) : z t ≤ -(β / n) + 3 * (t - u) := by
    unfold z
    linarith [hf _ _ ht.le, rightCDF_le_leftCDF X ht, cu.2]
  have rise (s t : ℝ) (hst : s ≤ t) : z t - z s ≤ 3 * (t - s) := by
    unfold z
    linarith [hf _ _ hst, leftCDF_mono X hst]
  obtain ⟨x,hx,hux,hxv,a,b,hz,hz'⟩ :=
    exists_grid_crossing hg (hl.trans hu) huv (hv.trans hr) mesh small start cv.1 rise
  refine ⟨by linarith only [a,b],?_⟩
  by_contra! h
  have hsplit := fit.gridSplitBound (fun _ => id) he x hx (hu.trans_lt hux) (hxv.trans_le hv)
  rw [sampleGain_eq X (hu.trans_lt hux) (hxv.trans_le hv)] at hsplit
  rw [← mul_div_assoc] at hz'
  exact (by positivity : 0 < A*κ/(6*n^3)).not_ge
    ((gain_robust (by positivity) ha hk size (show A/(6*n) ≤ x-l by linarith [h.1])
      (show A/(6*n) ≤ r-x by linarith [h.2]) hz hz').trans hsplit)

open CrossSlots

/-- The loss cutoff gives height at most three. The crossing margin
β controls the packing, while the independent A controls split gain. -/
theorem crossings_per_bin (fit : GridMinimizer X G B)
    (hn : 0 < n) (hg : 0 < G) (hb : 0 < β) (hk : 0 < κ) (ha : 0 < A)
    (size : 2*κ ≤ A^2/72) (small : 4*(κ/n^2) ≤ β/n) (mesh : 3/(G:ℝ) ≤ κ/n^2)
    (S : Finset ℝ) (hs : ∀ t ∈ S, ∃ e ∈ B, t ∈ Icc e.1 e.2 ∧
      RobustCrossing X e.1 e.2 (β / n) t ∧ (n : ℝ) * sampleLoss X e.1 e.2 ≤ 3 / 4) :
    S.card ≤ occupied X B * (2*⌈A/(2*β)⌉₊+1) := by
  choose! f hf using hs
  let a := A/(6*n)
  let b := β/n/3
  have hb' : 0 < b := by unfold b; positivity
  have eq : A/(2*β) = a/b := by unfold a b; field_simp; ring
  rw [eq,occupied,← Finset.card_range (2*⌈a/b⌉₊+1),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => (f t,slot (f t).1 (f t).2 a b t))
  · intro t ht
    obtain ⟨he,hm,hc,_⟩ := hf t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨he,hc.occupied_bin
      (by positivity) (fit.valid.proper _ he).2.1 hm.1⟩,Finset.mem_range.mpr (slot_lt hb' hm)⟩
  · have ne (s t) (hs : s ∈ S) (ht : t ∈ S) (hlt : s < t) (hst : f s = f t) :
        slot (f s).1 (f s).2 a b s ≠ slot (f t).1 (f t).2 a b t := by
      obtain ⟨he,hm,hc,hl⟩ := hf s hs
      have h := hf t ht
      rw [← hst] at h ⊢
      obtain ⟨h1,h2⟩ := pair_bound fit he hn hg hk ha size small mesh hl hm.1 h.2.1.2 hlt hc h.2.2.1
      exact slot_ne hb' hm.1 h.2.1.2 h1 h2
    intro s hs t ht he
    obtain ⟨e,h⟩ := Prod.mk.inj he
    exact le_antisymm (le_of_not_gt (fun h' => ne t s ht hs h' e.symm h.symm))
      (le_of_not_gt (fun h' => ne s t hs ht h' e h))

end OracleCount.GridMiddle
