module
public import Penalised.FastScanMidpoint
public import Penalised.FastScanObserved
import Mathlib.Tactic

/-! Feed the empirical imbalance bound directly to the proxy variation
estimate. The midpoint need not belong to the cell or the scanning tile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeProxy
open Real Set ScanProxyLimit ScanTest ScanObserved ScanCellScale
open OracleCount.Penalised.Local

variable {A B L r a hi H u w D : ℝ}

theorem compared {T o m s C : ℝ} {W : ScanExtend.Segment T} {v : Time T}
    (hL : 1 ≤ L) (hr : 0 < r) (hA : r ≤ o-A) (hB : r ≤ B-(o+T))
    (h₁ : 0 ≤ a) (h₂ : a ≤ hi) (hH : 0 ≤ H)
    (hu : |u| ≤ H * √(log L)) (hw : |w| ≤ H * √(log L))
    (he : ∀ z, |ScanTest.noise W o m s z| ≤ H * √(log L))
    (hmid : |2*(o+v.val)-A-B| ≤ C * quarter L)
    (hT : T ≤ duration L) (hspan : B-A ≤ C) (hh : 4*H ≤ C)
    (hs : |s| ≤ C/2 * √(log L)) (hm : ∀ z, |W z - W v| ≤ C/2 * √(duration L * log L)) :
    Compared (anchored W o m s D A B a L u w) W L (a*(B-A)) (bound L hi C r) v := by
  have hc : 0 ≤ C := by linarith
  have ht := v.property.1.trans v.property.2
  have hd := ht.trans hT
  have hl := log_nonneg hL
  have hp := zero_lt_one.trans_le hL
  have hq : 0 ≤ quarter L := by unfold quarter; positivity
  refine ScanTest.anchored_compared hr hA hB (H := 2*(H * √(log L))) ?_ ?_ hmid hm ?_
  · intro z
    exact (abs_sub ..).trans ((add_le_add (he z) hu).trans_eq (two_mul _).symm)
  · intro z
    exact (abs_sub ..).trans ((add_le_add hw (he z)).trans_eq (two_mul _).symm)
  refine ScanMidpoint.budget_le hL hr ht hT (by linarith) hspan h₁ h₂
    (by positivity) ?_ (mul_nonneg hc hq) le_rfl
    (hs.trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))) (by positivity) ?_
  · linarith only [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (log L))]
  have hsmall : duration L ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hu' : T ≤ √(duration L) := hT.trans ((le_sqrt hd hd).mpr
    (by simpa only [pow_one] using pow_le_pow_of_le_one hd hsmall (by decide : 1 ≤ 2)))
  rw [sqrt_mul hd]
  linarith only [mul_le_mul hs hu' ht (show 0 ≤ C/2 * √(log L) by positivity)]

theorem observed_table {n : ℕ} {X : Fin n → ℝ} {T o s C α z f σ y h : ℝ} {W : Path}
    {t : Time T}
    (hL : 1 ≤ L) (hr : 0 < r) (hA : r ≤ o-A) (hB : r ≤ B-(o+T))
    (ha : 0 ≤ a) (ha' : a ≤ hi) (hH : 0 ≤ H)
    (hu : |deviation (ScanPower.observed X f σ y h) a L A| ≤ H * √(log L))
    (hw : |deviation (ScanPower.observed X f σ y h) a L B| ≤ H * √(log L))
    (he : ∀ j, |ScanTest.noise (ScanOutside.core o T W) o (W o) s j| ≤ H * √(log L))
    (hmid : |2*(o+t.val)-A-B| ≤ C * quarter L)
    (hT : T ≤ duration L) (hspan : B-A ≤ C) (hh : 4*H ≤ C)
    (hs : |s| ≤ C/2 * √(log L))
    (hm : ∀ j, |ScanOutside.core o T W j - ScanOutside.core o T W t| ≤ C/2 * √(duration L * log L))
    (offset : ℝ) :
    Compared (table X W T α z f σ y h A B o a s L offset).proxy
      (ScanOutside.core o T W) L (a*(B-A)) (bound L hi C r) t := by
  rw [proxy_eq X W T α z f σ y h A B o a s L offset (by linarith) (by linarith)]
  exact compared hL hr hA hB ha ha' hH hu hw he hmid hT hspan hh hs hm

end OracleCount.Penalised.Extreme.Fast.ShapeProxy
