module
public import GridCounts.ConeFit
public import GridCounts.ConeSplit

/-!
# A knot in each buffer

In oracle/notes/ratio-one-general.md, §3, Lemma 1, a putative bin
crossing a whole buffer can be split at a nearby grid site. The gain
in approximation error dominates the chord residual and the price,
even when one endpoint of the bin is far outside the buffer.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {W q : ℝ → ℝ} {price a b r : ℝ}

/-- For a nearly affine target, its average differs little from the
average of the reference line drawn through either endpoint. -/
private theorem mean_error (hq : Continuous q) {s : ℝ}
    (hs : ∀ a b : ℝ, |q b - q a - s*(b-a)| ≤ |b-a|/10^13)
    (hab : a < b) (hr : r ∈ Icc a b) :
    |(∫ x in a..b, q x)/(b-a) - q r - s*((a+b)/2-r)| ≤ (b-a)/10 := by
  have hl := sub_pos.mpr hab
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := (b-a)/10) (f := fun x => q x - q r - s*(x-r)) (by
      intro x hx
      rw [uIoc_of_le hab.le] at hx
      rw [Real.norm_eq_abs]
      have hx' : |x-r| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1, hr.2],
        by linarith [hx.2, hr.1]⟩
      linarith [hs r x])
  have h1 : Continuous (fun x => q x - q r) := hq.sub continuous_const
  have h2 : Continuous (fun x : ℝ => s*(x-r)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hq.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul, Real.norm_eq_abs, abs_of_pos hl] at h
  rw [← mul_le_mul_iff_left₀ hl, ← abs_of_pos hl, ← abs_mul, abs_of_pos hl]
  convert h using 2
  field_simp
  ring

theorem NearLine.contrast (hq : NearLine q) (ha : a < r) (hb : r < b) :
    2/5 * ((r-a)+(b-r)) ≤ |(∫ x in a..r, q x)/(r-a) - (∫ x in r..b, q x)/(b-r)| := by
  obtain ⟨s,hs,h⟩ := hq.slope
  obtain ⟨l₁,l₂⟩ := abs_le.mp (mean_error hq.cont h ha ⟨ha.le, le_rfl⟩)
  obtain ⟨r₁,r₂⟩ := abs_le.mp (mean_error hq.cont h hb ⟨le_rfl, hb.le⟩)
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with rfl|rfl
  · refine le_trans ?_ (neg_le_abs _)
    linarith
  · refine le_trans ?_ (le_abs_self _)
    linarith

private theorem guard_absorb {l : ℝ} (hl : 100 ≤ l) :
    64 + 2*l + l^2/1000 ≤ l^2/3 := by nlinarith [sq_nonneg (l-100)]

private theorem chord {l m U V : ℝ} (hl : 100 ≤ l) (hm : 100 ≤ m)
    (hu : |U| ≤ l^2/3) (hv : |V| ≤ m^2/3) :
    |U - l/(l+m)*(U+V)| ≤ l*m/3 := by
  have hl' : 0 < l := by linarith
  have hm' : 0 < m := by linarith
  rw [show U - l/(l+m)*(U+V) = (m*U - l*V)/(l+m) by field_simp; ring,
    abs_div, abs_of_pos (add_pos hl' hm'), div_le_iff₀ (add_pos hl' hm')]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hm', abs_of_pos hl']
  exact (add_le_add (mul_le_mul_of_nonneg_left hu hm'.le)
    (mul_le_mul_of_nonneg_left hv hl'.le)).trans_eq (by ring)

private theorem fee_cell (hq : Continuous q) (hab : a < b) (W : ℝ → ℝ) (price : ℝ) :
    fee W q price a b =
      cell (b-a) (∫ x in a..b, q x) (∫ x in a..b, q x ^ 2) (W b - W a) price := by
  have hs := edge_cell (Y := W) (D := fun _ => 0)
    (q := fun x => q (a+x)) (hq.comp (continuous_const.add continuous_id)) hab.ne' price
  rw [edge, abs_of_pos (sub_pos.mpr hab), sub_zero, sub_zero,
    intervalIntegral.integral_comp_add_left q a,
    intervalIntegral.integral_comp_add_left (fun x => q x ^ 2) a,
    add_zero, add_sub_cancel] at hs
  exact hs

/-- If both endpoints are far from a guarded site, the split strictly
improves the original objective. This works for negative prices as well. -/
theorem Guards.improve (hg : Guards S W) (hq : NearLine q) (hp : price ≤ 1/16)
    (hr : r ∈ S) (hr' : |r+128| ≤ 1 ∨ |r-129| ≤ 1) (ha : a ∈ S) (hb : b ∈ S)
    (hl : 100 ≤ r-a) (hm : 100 ≤ b-r) :
    fee W q price a r + fee W q price r b < fee W q price a b := by
  have har : a < r := by linarith
  have hrb : r < b := by linarith
  have hu := hg r hr hr' a ha
  have hv := hg r hr hr' b hb
  rw [abs_sub_comm, abs_sub_comm a r, abs_of_pos (sub_pos.mpr har),
    show (a-r)^2 = (r-a)^2 by ring] at hu
  rw [abs_of_pos (sub_pos.mpr hrb)] at hv
  have hu' := chord hl hm (hu.trans (guard_absorb hl)) (hv.trans (guard_absorb hm))
  have hq2 : Continuous (fun x => q x ^ 2) := hq.cont.pow 2
  rw [fee_cell hq.cont har, fee_cell hq.cont hrb, fee_cell hq.cont (har.trans hrb)]
  rw [show b-a = r-a + (b-r) by ring,
    show W b - W a = W r - W a + (W b - W r) by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hq.cont.intervalIntegrable a r)
      (hq.cont.intervalIntegrable r b),
    ← intervalIntegral.integral_add_adjacent_intervals (hq2.intervalIntegrable a r)
      (hq2.intervalIntegrable r b)]
  exact buffer_split (by linarith) (by linarith) (hq.contrast har hrb) hu' hp

variable {x : ℕ → ℝ} {n : ℕ}

/-- An optimal path comes within 100 of each guarded site it crosses. -/
private theorem nearby (h : BestPath S (fee W q price) x n) (hq : NearLine q)
    (hp : price ≤ 1/16) (hg : Guards S W)
    (hr : r ∈ S) (hr' : |r+128| ≤ 1 ∨ |r-129| ≤ 1)
    (hl : x 0 < r) (hm : r ≤ x n) :
    ∃ k ≤ n, |x k - r| < 100 := by
  obtain ⟨j,_,hj,hj₁,hj₂⟩ := first_change (P := fun k => r ≤ x k)
    (Nat.zero_le n) (not_le.mpr hl) hm
  by_cases hu : r - x j < 100
  · exact ⟨j,hj.le, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  by_cases hv : x (j+1) - r < 100
  · exact ⟨j+1,hj, abs_lt.mpr ⟨by linarith, hv⟩⟩
  have hsplit := hg.improve hq hp hr hr' (h.mem j hj.le) (h.mem (j+1) hj)
    (le_of_not_gt hu) (le_of_not_gt hv)
  have hbest := h.two (Nat.lt_succ_self j) hj hr (by linarith) (by linarith)
  rw [pathCost_single] at hbest
  exact (not_lt_of_ge hbest hsplit).elim

/-- A grid crossing both buffers need only have a site near each midpoint
for this step. The same density assumption supplies the comparator path. -/
theorem BestPath.buffer_knots (h : BestPath S (fee W q price) x n) (hq : NearLine q)
    (hp : price ≤ 1/16) (hg : Guards S W)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S, |r-z| ≤ 1/10^11)
    (hl : x 0 ≤ -256) (hr : 257 ≤ x n) :
    ∃ i j, i < j ∧ j ≤ n ∧ x i ∈ Icc (-256) 0 ∧ x j ∈ Icc 1 257 := by
  obtain ⟨r,rS,rn⟩ := hd (-128) (.inl ⟨by norm_num, by norm_num⟩)
  obtain ⟨s,sS,sn⟩ := hd 129 (.inr ⟨by norm_num, by norm_num⟩)
  rw [sub_neg_eq_add] at rn
  have rb := abs_le.mp rn
  have sb := abs_le.mp sn
  obtain ⟨i,hi,hi'⟩ := nearby h hq hp hg rS (.inl (by linarith)) (by linarith) (by linarith)
  obtain ⟨j,hj,hj'⟩ := nearby h hq hp hg sS (.inr (by linarith)) (by linarith) (by linarith)
  have ib := abs_lt.mp hi'
  have jb := abs_lt.mp hj'
  refine ⟨i,j,?_,hj,⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  by_contra! hji
  rcases hji.eq_or_lt with rfl|hji
  · linarith
  · linarith [h.mono hji hi]

end OracleCount.GridCone
