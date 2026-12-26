module
public import Penalised.FastShapeReplace
public import Penalised.FastScanPower
import Mathlib.Tactic

/-! Merging adjacent bins of a one-unit near maximiser. The affine terms
cancel over the entire run. The one-unit tolerance is paid only once. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeMerge
open Real ScanPower ShapeReplace

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {w α z v a b c d e L : ℝ}

/-- Residual cost after removing the common affine and price terms. -/
def cost (α z v : ℝ) (X : Fin n → ℝ) (l r : ℝ) :=
  actual α z v X l r - affine α z v X l r + z

theorem anchor_zero (hv : 0 < v) (hab : a < b) (h : sampleHeight X a b = v) (α z : ℝ) :
    cost α z v X a b = 0 := by
  have he : sampleMass X a b = (b-a)*v := by
    rw [← h,sampleHeight,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  have hp := rpow_pos_of_pos hv α
  rw [cost,actual,affine,tangent,h,he,sub_self]
  field_simp
  ring

private theorem single (α z v : ℝ) (X : Fin n → ℝ) (l r : ℝ) :
    criterion α z X {(l,r)} / v^α = actual α z v X l r := by
  rw [← sum_actual,Finset.sum_singleton]

private def Run (w α z v : ℝ) (X : Fin n → ℝ) (D : Bins) (a b t : ℝ) :=
  ∃ A ⊆ D, Piece a b A ∧ w ≤ b-a ∧ criterion α z X A / v^α - affine α z v X a b = t

private theorem start (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w)
    (ha : (a,b) ∈ D) (v : ℝ) :
    Run w α z v X D a b (cost α z v X a b - z) := by
  have h := hfit.valid.2 _ ha
  exact ⟨_,Finset.singleton_subset_iff.mpr ha,(Feasible.singleton hw h).1,h,
    by rw [single,cost,add_sub_cancel_right]⟩

private theorem Run.append {t u : ℝ} (h : Run w α z v X D a b t)
    (g : Run w α z v X D b c u) (hw : 0 < w) : Run w α z v X D a c (t+u) := by
  obtain ⟨A,hA,hp,hab,rfl⟩ := h
  obtain ⟨B,hB,hq,hbc,rfl⟩ := g
  have ha := (sub_pos.mp (hw.trans_le hab)).le
  have hb := (sub_pos.mp (hw.trans_le hbc)).le
  refine ⟨A ∪ B,Finset.union_subset hA hB,hp.append hq ha hb,by linarith,?_⟩
  rw [criterion_append hp hq,← affine_split α z v X ha hb,add_div]
  ring

private theorem Run.merge {t : ℝ} (h : Run w α z v X D a b t)
    (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v) :
    cost α z v X a b - z ≤ t + 1/v^α := by
  obtain ⟨A,hA,hp,hab,rfl⟩ := h
  have he := div_le_div_of_nonneg_right (one_unit hfit hA hp (Feasible.singleton hw hab))
    (rpow_pos_of_pos hv α).le
  rw [single,add_div] at he
  unfold cost
  linarith only [he]

theorem merge_two (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) :
    cost α z v X a c + z ≤ cost α z v X a b + cost α z v X b c + 1/v^α := by
  have h := (start hfit hw ha v).append (start hfit hw hb v) hw
  linarith only [h.merge hfit hw hv]

theorem merge_three (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hc : (c,d) ∈ D) :
    cost α z v X a d + 2*z ≤
      cost α z v X a b + cost α z v X b c + cost α z v X c d + 1/v^α := by
  have h := (start hfit hw ha v).append (start hfit hw hb v) hw
  linarith only [(h.append (start hfit hw hc v) hw).merge hfit hw hv]

theorem merge_four (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hc : (c,d) ∈ D) (hd : (d,e) ∈ D) :
    cost α z v X a e + 3*z ≤ cost α z v X a b + cost α z v X b c +
      cost α z v X c d + cost α z v X d e + 1/v^α := by
  have h := (start hfit hw ha v).append (start hfit hw hb v) hw
  have h' := h.append (start hfit hw hc v) hw
  linarith only [(h'.append (start hfit hw hd v) hw).merge hfit hw hv]


/-- Two sharp pair caps exclude a run of four small bins. -/
theorem no4 (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hc : (c,d) ∈ D) (hd : (d,e) ∈ D)
    (hL : 100 ≤ L) (hz : 98/100*L ≤ z) (ht : 1/v^α ≤ L/100)
    (hmerged : -1 ≤ cost α z v X a e)
    (h12 : cost α z v X a b + cost α z v X b c ≤ 121/100*L)
    (h34 : cost α z v X c d + cost α z v X d e ≤ 121/100*L) : False := by
  linarith only [merge_four hfit hw hv ha hb hc hd,hL,hz,ht,hmerged,h12,h34]

/-- A zero-cost left anchor absorbs three small bins at once. -/
theorem anchor_three (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hc : (c,d) ∈ D) (hd : (d,e) ∈ D)
    (hL : 100 ≤ L) (hz : 98/100*L ≤ z) (ht : 1/v^α ≤ L/100)
    (hmerged : -1 ≤ cost α z v X a e) (hanchor : cost α z v X a b = 0)
    (h23 : cost α z v X b c + cost α z v X c d ≤ 121/100*L)
    (h4 : cost α z v X d e ≤ 111/100*L) : False := by
  linarith only [merge_four hfit hw hv ha hb hc hd,hL,hz,ht,hmerged,hanchor,h23,h4]

theorem anchor_two (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hc : (c,d) ∈ D)
    (hL : 100 ≤ L) (hz : 98/100*L ≤ z) (ht : 1/v^α ≤ L/100)
    (hmerged : -1 ≤ cost α z v X a d) (hanchor : cost α z v X a b = 0)
    (h23 : cost α z v X b c + cost α z v X c d ≤ 121/100*L) : False := by
  linarith only [merge_three hfit hw hv ha hb hc,hL,hz,ht,hmerged,hanchor,h23]

/-- An isolated surviving bin must recover the saved price, up to the
merged-bin lower bound and the original one-unit optimisation tolerance. -/
theorem anchor_one (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hmerged : -1 ≤ cost α z v X a c)
    (hanchor : cost α z v X a b = 0) :
    z - 1 - 1/v^α ≤ cost α z v X b c := by
  linarith only [merge_two hfit hw hv ha hb,hmerged,hanchor]

/-- The same tests with the usable anchor on the right. -/
theorem anchor_three_right (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hc : (c,d) ∈ D) (hd : (d,e) ∈ D)
    (hL : 100 ≤ L) (hz : 98/100*L ≤ z) (ht : 1/v^α ≤ L/100)
    (hmerged : -1 ≤ cost α z v X a e) (hanchor : cost α z v X d e = 0)
    (h23 : cost α z v X b c + cost α z v X c d ≤ 121/100*L)
    (h1 : cost α z v X a b ≤ 111/100*L) : False := by
  linarith only [merge_four hfit hw hv ha hb hc hd,hL,hz,ht,hmerged,hanchor,h23,h1]

theorem anchor_two_right (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hc : (c,d) ∈ D)
    (hL : 100 ≤ L) (hz : 98/100*L ≤ z) (ht : 1/v^α ≤ L/100)
    (hmerged : -1 ≤ cost α z v X a d) (hanchor : cost α z v X c d = 0)
    (h12 : cost α z v X a b + cost α z v X b c ≤ 121/100*L) : False := by
  linarith only [merge_three hfit hw hv ha hb hc,hL,hz,ht,hmerged,hanchor,h12]

theorem anchor_one_right (hfit : NearMax w 1 (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (ha : (a,b) ∈ D) (hb : (b,c) ∈ D) (hmerged : -1 ≤ cost α z v X a c)
    (hanchor : cost α z v X b c = 0) :
    z - 1 - 1/v^α ≤ cost α z v X a b := by
  linarith only [merge_two hfit hw hv ha hb,hmerged,hanchor]

end OracleCount.Penalised.Extreme.Fast.ShapeMerge
