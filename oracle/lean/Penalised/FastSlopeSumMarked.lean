module
public import Penalised.FastSlopeSumMany
public import Penalised.FastShapeTile
public import Penalised.FastShapeSplit
import Mathlib.Tactic

/-! Price of splitting any bin, for the observed criterion and any bounded additive perturbation. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMarked
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}

def marked (α p : ℝ) (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) (e : ℝ × ℝ) :=
  criterion α p Y {e} + H e

def unitCost (α U : ℝ) := 2*(2*U)^α+1

structure Good (f g : ℝ → ℝ) (Y : Fin n → ℝ) (α p w h L l U M K : ℝ) : Prop where
  model : MarkedCell.Model f g l U M
  ready : ShapeResidual.Ready n w K α l M h L
  power : 0 ≤ α
  price : p ∈ Icc 0 (2*L)
  width : 0 < w
  narrow : 6*w ≤ h
  height : ShapeHeight.Heights f Y w l U K

theorem Good.range (R : Good f g Y α p w h L l U M K)
    (ha : 0 ≤ a) (hb : b ≤ 1) (he : w ≤ b-a) :
    sampleHeight Y a b ∈ Icc (l/2) (2*U) := (R.height a b ha hb he).2.2

theorem Good.lower (R : Good f g Y α p w h L l U M K) (hH : ∀ e, |H e| ≤ L)
    (ha : 0 ≤ a) (hb : b ≤ 1) (he : w ≤ b-a) (hx : x ∈ Icc (l/2) (2*U)) :
    ShapeSplit.tangent α x Y a b - unitCost α U*L ≤ marked α p Y H (a,b) := by
  have hl := half_pos R.model.pos
  have ht := sub_pos.mp (R.width.trans_le he)
  have hu := R.model.pos.trans_le R.model.ordered
  have hh := single_lower R.power R.price.1 hl ht hx (R.range ha hb he)
  have hc := curvature_pos α hl (hx.1.trans hx.2)
  have hd : 0 ≤ (n:ℝ)*ShapeSplit.curvature α (l/2) (2*U) *
      ((b-a)*(sampleHeight Y a b-x)^2) := by have := sub_pos.mpr ht; positivity
  unfold unitCost marked
  linarith only [hh,hd,(abs_le.mp (hH (a,b))).1,
    mul_le_mul_of_nonneg_right R.price.2 (by positivity : 0 ≤ (2*U)^α)]

theorem Good.split (R : Good f g Y α p w h L l U M K) (hH : ∀ e, |H e| ≤ L) :
    Splits w ((2*unitCost α U+1)*L) (marked α p Y H) := by
  intro a z b ha hb hl hr
  have hw := R.width
  have h₁ := (sub_pos.mp (hw.trans_le hl)).le
  have h₂ := (sub_pos.mp (hw.trans_le hr)).le
  have hx := R.range ha hb (by linarith)
  have ht := tangent_split α (sampleHeight Y a b) Y h₁ h₂
  have h := single_upper R.price.1 (show a < b by linarith) α Y
  have h₃ := R.lower hH ha (h₂.trans hb) hl hx
  have h₄ := R.lower hH (ha.trans h₁) hb hr hx
  unfold marked at *
  linarith only [ht,h,h₃,h₄,(abs_le.mp (hH (a,b))).2]


def cost (α l U M : ℝ) := U^α*(8+22*drift l M)+6+2*unitCost α U
def multiplier (α U : ℝ) := U^α*(6/5)

theorem Good.local_cost (R : Good f g Y α p w h L l U M K) (hH : ∀ e, |H e| ≤ L) :
    LocalCost w (cost α l U M*L) (marked α p Y H)
      (fun e => multiplier α U*ShapePacking.square (densLaw f) Y e) := by
  intro C a b x hC ha hb ht ka kb h₁ h₂
  have hw := R.width
  have hL := R.ready.level
  have hpos := R.model.pos
  have hU := hpos.trans_le R.model.ordered
  have hlt : a < b := by linarith
  have hp := inside hC ha hb ka kb
  let I := insideBins C a b
  have hcard : (I.card:ℝ) ≤ 6 := by
    have h := Finset.sum_le_sum hp.2
    rw [Finset.sum_const,nsmul_eq_mul,ShapePatch.sum_length hp.1 hlt] at h
    exact le_of_mul_le_mul_right (h.trans ht) hw
  have hspan := ht.trans R.narrow
  have hreg (z) (hz : z ∈ Icc a b) (t) (ht : t ∈ Icc a b) : |f z-f t| ≤ M*h :=
    (R.model.lip _ (Icc_subset_Icc ha hb hz) _ (Icc_subset_Icc ha hb ht)).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr (by
        constructor <;> linarith [hz.1,hz.2,ht.1,ht.2])) R.model.nn)
  let v := avg f a b
  have h₃ := R.model.slopes a b ha hlt.le hb
  have hv : l ≤ v := (le_div_iff₀ (sub_pos.mpr hlt)).mpr h₃.1
  have hv' : v ≤ U := (div_le_iff₀ (sub_pos.mpr hlt)).mpr h₃.2
  have hv₀ : v ∈ Icc (l/2) (2*U) := ⟨by linarith,by linarith⟩
  have hc := ShapeTile.sum R.ready R.model.dens R.model.slopes R.height R.power hpos hw
    R.price hC (Finset.filter_subset _ _) hp.1 le_rfl hlt le_rfl hv₀.1 hreg
  let Z := ∑ e ∈ I, ShapePacking.square (densLaw f) Y e
  have hz : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD := drift_nonneg hpos M
  have hq : 22*drift l M*n*h^2*(b-a) ≤ 22*drift l M*L := by
    rw [← R.ready.cube]
    exact (mul_le_mul_of_nonneg_left hspan (by positivity :
      0 ≤ 22*drift l M*n*h^2)).trans_eq (by ring)
  have hprice := mul_le_mul R.price.2 (mass_bounds Y a b).2 (mass_bounds Y a b).1
    (by linarith : 0 ≤ 2*L)
  have hcrit : criterion α p Y I / v^α ≤ ShapeSplit.tangent α v Y a b / v^α +
      (6/5*Z+(8+22*drift l M)*L) := by
    rw [ShapePatch.criterion_eq hp.1 hlt,ScanPower.affine]
    change ShapeSplit.tangent α v Y a b / v^α + _ + _ - _ ≤ _
    unfold Z ShapePacking.square I
    unfold I at hcard
    linarith! only [hc,hq,hprice,hcard,hL,
      mul_nonneg (Nat.cast_nonneg (insideBins C a b).card) R.price.1]
  have hmain : criterion α p Y I ≤ ShapeSplit.tangent α v Y a b +
      U^α*(6/5*Z+(8+22*drift l M)*L) := by
    have hm := mul_le_mul_of_nonneg_left hcrit (rpow_pos_of_pos (hpos.trans_le hv) α).le
    rw [mul_div_cancel₀ _ (rpow_pos_of_pos (hpos.trans_le hv) α).ne',mul_add,
      mul_div_cancel₀ _ (rpow_pos_of_pos (hpos.trans_le hv) α).ne'] at hm
    have : 0 < L := by linarith
    exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (hpos.trans_le hv).le hv' R.power) (by positivity)))
  have hj : (∑ e ∈ I, H e) ≤ 6*L := by
    refine (Finset.sum_le_sum fun e (_ : e ∈ I) => (abs_le.mp (hH e)).2).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul];gcongr
  have hlow := add_le_add (R.lower hH ha (by linarith) h₁ hv₀)
    (R.lower hH (by linarith) hb h₂ hv₀)
  rw [sub_add_sub_comm,tangent_split α v Y (by linarith) (by linarith)] at hlow
  simp only [marked,Finset.sum_add_distrib,← criterion_sum,← Finset.mul_sum,cost,multiplier]
  unfold marked at hlow
  unfold Z I at *
  linarith only [hmain,hj,hlow]

end OracleCount.Penalised.Extreme.Fast.SlopeSumMarked
