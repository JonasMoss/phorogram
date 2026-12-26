module
public import Penalised.FastScanProxyLimit
public import Penalised.FastScanTest
import Mathlib.Tactic

/-! Midpoint comparison at the selected anchors. The midpoint may lie
outside the tile. Its noise is a separate scalar, so the comparison also
applies with an exterior empirical count in that position. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMidpoint
open Real Set ScanProxy ScanProxyLimit

variable {A B t g u w e f r H D L a lo hi J : ℝ}

private theorem noise_le (hr : 0 < r) (ha : r ≤ t-A) (hb : r ≤ B-t)
    (hu : |u| ≤ H) (hw : |w| ≤ H) (he : |e| ≤ H) :
    ScanProxy.noise A B u w t e ≤ 8*H^2/r := by
  have aux {x y v : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ H) (hv : r ≤ v) :
      (x-y)^2/v ≤ (2*H)^2/r := by
    have h : |x-y| ≤ 2*H := (abs_sub ..).trans ((add_le_add hx hy).trans_eq (two_mul _).symm)
    rw [← sq_abs (x-y)]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) h 2) hr hv
  exact (add_le_add (aux he hu ha) (aux hw he hb)).trans_eq (by ring)

private theorem linear_le (ht : t ∈ Ioo A B) (hu : |u| ≤ H) (hw : |w| ≤ H)
    (he : |e| ≤ H) (hf : |f| ≤ H) (g : ℝ) :
    |g*(((A+B)/2-t)*(w-u)-(B-A)*(f-e))| ≤ 4*|g| *(B-A)*H := by
  have hspan := sub_pos.mpr (ht.1.trans ht.2)
  have hdist : |(A+B)/2-t| ≤ B-A := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have h₁ := (abs_sub w u).trans (add_le_add hw hu)
  have h₂ := (abs_sub f e).trans (add_le_add hf he)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (abs_nonneg g)).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hspan]
  have h := add_le_add (mul_le_mul hdist h₁ (abs_nonneg _) hspan.le)
    (mul_le_mul_of_nonneg_left h₂ hspan.le)
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg g)).trans_eq (by ring)

/-- The curvature cost at the midpoint has an exact factor 1/16. Only
the selected noise square needs an upper bound, since the midpoint
noise square is nonnegative. -/
theorem loss_bound (hr : 0 < r) (ha : r ≤ t-A) (hb : r ≤ B-t)
    (hu : |u| ≤ H) (hw : |w| ≤ H) (he : |e| ≤ H) (hf : |f| ≤ H)
    (h : score A B g u w ((A+B)/2) f ≤ score A B g u w t e + D) :
    g^2/16 * (B-A) * (2*t-A-B)^2 ≤ D + 4*|g| *(B-A)*H + 8*H^2/r := by
  have ht : t ∈ Ioo A B := ⟨sub_pos.mp (hr.trans_le ha), sub_pos.mp (hr.trans_le hb)⟩
  have hv : (A+B)/2 ∈ Ioo A B := by constructor <;> linarith [ht.1,ht.2]
  have hnoise : 0 ≤ noise A B u w ((A+B)/2) f := by
    have h₁ := sub_pos.mpr hv.1
    have h₂ := sub_pos.mpr hv.2
    unfold noise
    positivity
  have hi := variation ht hv g u w e f
  linarith only [h,hi,hnoise,noise_le hr ha hb hu hw he,
    (abs_le.mp (linear_le ht hu hw he hf g)).1]

/-- Uniform imbalance constant. No upper bound on the anchor span is
needed since it appears in both the curvature and the linear term. -/
def K (lo hi r H J : ℝ) := √(16*((J + 8*H^2/r)/r + 4*hi*H)/lo^2)

theorem quarter_sq (hL : 1 ≤ L) : (quarter L)^2 * L = √L * √(log L) := by
  have hp := zero_lt_one.trans_le hL
  have hl := log_nonneg hL
  rw [quarter,← rpow_mul_natCast (by positivity),show (1:ℝ)/4 * ↑(2:ℕ) = 1/2 by norm_num,
    ← sqrt_eq_rpow,sqrt_div hl]
  have he := sq_sqrt hp.le
  have hs := sqrt_pos.mpr hp
  field_simp
  rw [he]


theorem imbalance (hL : 1 ≤ L) (hr : 0 < r) (ha : r ≤ t-A) (hb : r ≤ B-t)
    (hlo : 0 < lo) (h₁ : lo ≤ a) (h₂ : a ≤ hi) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hu : |u| ≤ H * √(log L)) (hw : |w| ≤ H * √(log L))
    (he : |e| ≤ H * √(log L)) (hf : |f| ≤ H * √(log L))
    (h : score A B (a*√L) u w ((A+B)/2) f ≤ score A B (a*√L) u w t e + J * log L) :
    |2*t-A-B| ≤ K lo hi r H J * quarter L := by
  have hp := zero_lt_one.trans_le hL
  have hl := log_nonneg hL
  have hpos := hlo.trans_le h₁
  have hhi := hpos.trans_le h₂
  have hspan : r ≤ B-A := by linarith
  have hspan' := hr.trans_le hspan
  have hs : log L ≤ √L * √(log L) :=
    (show log L = √(log L) * √(log L) by rw [← sq,sq_sqrt hl]).trans_le
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (log_le_self hp.le)) (sqrt_nonneg _))
  have hcost := loss_bound hr ha hb hu hw he hf h
  rw [mul_pow,sq_sqrt hp.le,abs_of_pos (by positivity : 0 < a * √L),
    mul_pow,sq_sqrt hl] at hcost
  have hconst :
      (J + 8*H^2/r) * log L ≤ (J + 8*H^2/r)/r * (B-A) * (√L * √(log L)) := by
    have hq : 0 ≤ J + 8*H^2/r := by positivity
    refine mul_le_mul ?_ hs hl (by positivity)
    exact (div_mul_cancel₀ _ hr.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hspan (div_nonneg hq hr.le))
  have hlin : 4*a*H*(B-A) * (√L * √(log L)) ≤
      4*hi*H*(B-A) * (√L * √(log L)) := by gcongr
  have hsmall : lo^2*L/16*(B-A)*(2*t-A-B)^2 ≤ a^2*L/16*(B-A)*(2*t-A-B)^2 := by
    gcongr
  have hq : 0 ≤ quarter L := by unfold quarter; positivity
  unfold K
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hq)
  rw [sq_abs, mul_pow,sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < lo^2*L/16 * (B-A) by positivity)
  rw [show lo^2*L/16*(B-A)*(16*((J+8*H^2/r)/r+4*hi*H)/lo^2 * quarter L^2) =
    ((J+8*H^2/r)/r+4*hi*H)*(B-A)*(quarter L^2*L) by field_simp,quarter_sq hL]
  exact hsmall.trans (hcost.trans ((le_of_eq (by ring)).trans
    ((add_le_add hconst hlin).trans_eq (by ring))))


open ScanTest ScanCellScale

/-- Uniform comparison budget. The right hand side tends to zero by
`ScanProxyLimit.bound_limit` whenever the constants are fixed. -/
theorem budget_le {T s M C R : ℝ} (hL : 1 ≤ L) (hr : 0 < r)
    (hT : 0 ≤ T) (hT' : T ≤ duration L) (hspan : 0 ≤ B-A) (hB : B-A ≤ C)
    (ha : 0 ≤ a) (ha' : a ≤ hi) (hH : 0 ≤ H) (hH' : 2*H ≤ C * √(log L))
    (hR : 0 ≤ R) (hR' : R ≤ C * quarter L)
    (hs : |s| ≤ C * √(log L)) (hM : 0 ≤ M)
    (hm : M + |s| * T ≤ C * √(duration L * log L)) :
    budget T L r A B a s H R M ≤ bound L hi C r := by
  have hc := hspan.trans hB
  have hh := ha.trans ha'
  have hq : 0 ≤ quarter L := by unfold quarter; have := log_nonneg hL; positivity
  have hd := hT.trans hT'
  have h₀ : H ≤ C * √(log L) := by linarith
  unfold budget bound
  rw [abs_of_nonneg hh,abs_of_nonneg (mul_nonneg ha (sqrt_nonneg L)),add_comm R T]
  refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
  · gcongr
  · gcongr
  · exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num))
      hm (by positivity) (by positivity)) hr.le
  · gcongr

/-- Comparison with a midpoint of arbitrary location yields the
selected-anchor estimate on the entire cell, for any exterior offset D. -/
theorem anchored_compared {T o m s M ε : ℝ} {W : ScanExtend.Segment T} {v : Time T}
    (hL : 1 ≤ L) (hr : 0 < r) (hA : r ≤ o-A) (hB : r ≤ B-(o+T))
    (hlo : 0 < lo) (h₁ : lo ≤ a) (h₂ : a ≤ hi) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hu : |u| ≤ H * √(log L)) (hw : |w| ≤ H * √(log L))
    (he : ∀ z, |ScanTest.noise W o m s z| ≤ H * √(log L)) (hf : |f| ≤ H * √(log L))
    (h : D + score A B (a*√L) u w ((A+B)/2) f ≤
      anchored W o m s D A B a L u w v + J * log L)
    (hm : ∀ z, |W z - W v| ≤ M)
    (hc : budget T L r A B a s (2*(H * √(log L))) (K lo hi r H J * quarter L) M ≤ ε) :
    Compared (anchored W o m s D A B a L u w) W L (a*(B-A)) ε v := by
  have hmid := imbalance (A := A) (B := B) (t := o+v.val) hL hr (by linarith [v.property.1])
    (by linarith [v.property.2]) hlo h₁ h₂ hH hJ hu hw (he v) hf (by
      unfold anchored at h
      linarith only [h])
  refine ScanTest.anchored_compared hr hA hB ?_ ?_ hmid hm hc
  · intro z
    exact (abs_sub ..).trans ((add_le_add (he z) hu).trans_eq (two_mul _).symm)
  · intro z
    exact (abs_sub ..).trans ((add_le_add hw (he z)).trans_eq (two_mul _).symm)

/-- One common constant C controlling the span, heights, slope, oscillation
and imbalance gives a vanishing error uniform over admissible cells. -/
theorem uniform_compared {T o m s C : ℝ} {W : ScanExtend.Segment T} {v : Time T}
    (hL : 1 ≤ L) (hr : 0 < r) (hA : r ≤ o-A) (hB : r ≤ B-(o+T))
    (hlo : 0 < lo) (h₁ : lo ≤ a) (h₂ : a ≤ hi) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hu : |u| ≤ H * √(log L)) (hw : |w| ≤ H * √(log L))
    (he : ∀ z, |ScanTest.noise W o m s z| ≤ H * √(log L)) (hf : |f| ≤ H * √(log L))
    (h : D + score A B (a*√L) u w ((A+B)/2) f ≤
      anchored W o m s D A B a L u w v + J * log L)
    (hT : T ≤ duration L) (hspan : B-A ≤ C) (hk : K lo hi r H J ≤ C) (hh : 4*H ≤ C)
    (hs : |s| ≤ C/2 * √(log L)) (hm : ∀ z, |W z - W v| ≤ C/2 * √(duration L * log L)) :
    Compared (anchored W o m s D A B a L u w) W L (a*(B-A)) (bound L hi C r) v := by
  have hc : 0 ≤ C := by linarith
  have ht := v.property.1.trans v.property.2
  have hd := ht.trans hT
  have hl := log_nonneg hL
  have hp := zero_lt_one.trans_le hL
  have hq : 0 ≤ quarter L := by unfold quarter; positivity
  refine anchored_compared hL hr hA hB hlo h₁ h₂ hH hJ hu hw he hf h hm ?_
  refine budget_le hL hr ht hT (by linarith) hspan (hlo.le.trans h₁) h₂
    (by positivity) ?_ (mul_nonneg (sqrt_nonneg _) hq) (mul_le_mul_of_nonneg_right hk hq)
    (hs.trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))) (by positivity) ?_
  · linarith only [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (log L))]
  have hsmall : duration L ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hu' : T ≤ √(duration L) := hT.trans ((le_sqrt hd hd).mpr
    (by simpa only [pow_one] using pow_le_pow_of_le_one hd hsmall (by decide : 1 ≤ 2)))
  rw [sqrt_mul hd]
  linarith only [mul_le_mul hs hu' ht (show 0 ≤ C/2 * √(log L) by positivity)]

end OracleCount.Penalised.Extreme.Fast.ScanMidpoint
