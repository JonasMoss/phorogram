module
public import HistogramAIC.LikelihoodPile
import Mathlib.Tactic

/-! Centred log likelihood on a bin.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n : ℕ} {X : Sample n} {l r t D : ℝ}

theorem log_quad {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : u+v ≤ 4) :
    u*(log v-log u) ≤ v-u-(u-v)^2/8 := by
  let z := √(v/u)
  have h : 0 < v/u := div_pos hv hu
  have he : u*z^2 = v := by unfold z; rw [sq_sqrt h.le,mul_div_cancel₀ _ hu.ne']
  have ht := log_le_sub_one_of_pos (sqrt_pos.mpr h)
  rw [log_sqrt h.le,log_div hv.ne' hu.ne'] at ht
  have hs : u*(z+1)^2 ≤ 8 := by nlinarith [mul_nonneg hu.le (sq_nonneg (z-1))]
  have hh : (u-v)^2 ≤ 8*(u*(z-1)^2) := by
    calc
      _ = u*(z+1)^2*(u*(z-1)^2) := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (mul_nonneg hu.le (sq_nonneg _))
  change (log v-log u)/2 ≤ z-1 at ht
  nlinarith [mul_le_mul_of_nonneg_left ht hu.le]

def trend (l : ℝ) (t : ℝ) := OracleCount.cdf t - OracleCount.cdf l
def invD (t : ℝ) := 1/density t

theorem inv_cont (hl : 0 ≤ l) : ContinuousOn invD (Icc l r) := by
  unfold invD
  exact continuousOn_const.div (by unfold density; fun_prop)
    (fun x hx => by unfold density; linarith [hx.1])

theorem log_deriv (ht : 0 ≤ t) : HasDerivAt (fun x => log (density x)) (invD t) t := by
  exact ((hasDerivAt_id' t).const_add (1/2:ℝ)).log (by dsimp; linarith)

theorem log_int (hl : 0 ≤ l) (h : l ≤ r) :
    ∫ t in Ioc l r, invD t = log (density r) - log (density l) := by
  rw [← intervalIntegral.integral_of_le h]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => log (density x))
  · rw [uIcc_of_le h]
    exact fun x hx => log_deriv (hl.trans hx.1)
  exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h]; exact inv_cont hl)

theorem avg_bias (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) :
    trend l r * (log (density ((l+r)/2))-log (density r)) +
      (∫ t in Ioc l r, trend l t * invD t) ≤ -(r-l)^3/96 := by
  let g := density ((l+r)/2)
  have hg : 0 < g := by unfold g density; linarith
  have hd : Continuous density := by unfold density; fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=trend l) (v:=fun x => log (density x)-log g) (u':=density) (v':=invD)
    (a:=l) (b:=r) (fun x _ => (hasDerivAt_cdf x).sub_const _)
    (fun x hx => (log_deriv (hl.trans (by rw [uIcc_of_le h] at hx; exact hx.1))).sub_const _)
    (hd.intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h]; exact inv_cont hl))
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    show trend l l = 0 by simp [trend],zero_mul] at he
  have hi : IntegrableOn (fun x => density x*(log (density x)-log g)) (Ioc l r) volume :=
    (hd.continuousOn.mul ((hd.continuousOn.log (fun x (hx : x ∈ Icc l r) =>
      by unfold density; linarith [hx.1])).sub continuousOn_const)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  let f := fun x => density x - g + (density x-g)^2/8
  have hf : Continuous f := by unfold f; fun_prop
  have hb := setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hi measurableSet_Ioc (fun x hx => by
      have ht := log_quad (u:=density x) (v:=g) (by unfold density; linarith [hx.1]) hg
        (by unfold g density; linarith [hx.2])
      unfold f
      linarith)
  have hz : ∫ x in Ioc l r, f x = (r-l)^3/96 := by
    rw [← intervalIntegral.integral_of_le h]
    let F := fun x => (density x-g)^2/2 + (density x-g)^3/24
    have hd' (x : ℝ) : HasDerivAt F (f x) x := by
      have hy := ((hasDerivAt_id' x).const_add (1/2:ℝ)).sub_const g
      convert ((hy.pow 2).div_const 2).add ((hy.pow 3).div_const 24) using 1
      · rfl
      unfold f density
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x)
      (hf.intervalIntegrable _ _)]
    unfold F g density
    ring
  rw [hz] at hb
  change trend l r * (log g-log (density r)) + _ ≤ _
  linarith

def opened (X : Sample n) (l t : ℝ) :=
  ∑ i, if X i ∈ Ioo l t then (1:ℝ) else 0

theorem empirical (hl : 0 ≤ l) (h : l ≤ r)
    (bound : ∀ t ∈ Ioc l r, opened X l t ≤ n*trend l t + D) :
    (∑ i, if X i ∈ Ioc l r then log (density r)-log (density (X i)) else 0) ≤
      n*(∫ t in Ioc l r, trend l t * invD t) + D*(log (density r)-log (density l)) := by
  let f := fun (i : Fin n) => if X i ∈ Ioc l r then (Ioi (X i)).indicator invD else 0
  have hi : IntegrableOn invD (Ioc l r) volume :=
    (inv_cont hl).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf (i) : IntegrableOn (f i) (Ioc l r) volume := by
    unfold f
    split
    · exact hi.indicator measurableSet_Ioi
    exact integrable_zero _ _ _
  have he (i) : ∫ t in Ioc l r, f i t =
      if X i ∈ Ioc l r then log (density r)-log (density (X i)) else 0 := by
    unfold f
    split
    · rename_i hx
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_comm,Ioc_inter_Ioi,max_eq_right hx.1.le,log_int (hl.trans hx.1.le) hx.2]
    simp
  have ht : IntegrableOn (fun t => trend l t * invD t) (Ioc l r) volume :=
    ((show Continuous (trend l) by unfold trend; fun_prop).continuousOn.mul
      (inv_cont hl)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb := setIntegral_mono_on
    (integrable_finsetSum _ (fun i _ => hf i)) ((ht.const_mul (n:ℝ)).add (hi.const_mul D))
    measurableSet_Ioc (fun t hx => by
      have eq : (∑ i, f i t) = opened X l t * invD t := by
        rw [opened,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        unfold f
        simp only [ite_apply,Set.indicator,mem_Ioc,mem_Ioo,mem_Ioi,Pi.zero_apply]
        have := hx.2
        split_ifs <;> first | ring1 | grind
      rw [eq]
      have hp : 0 ≤ invD t := by unfold invD density; exact div_nonneg zero_le_one (by linarith [hx.1])
      change _ ≤ (n:ℝ)*(trend l t * invD t) + D*invD t
      linarith [mul_le_mul_of_nonneg_right (bound t hx) hp])
  simp only [Pi.add_apply] at hb
  rw [integral_finsetSum _ (fun i _ => hf i),
    integral_add (ht.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    log_int hl h] at hb
  simpa only [he] using hb

theorem residual_upper (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) (hd : 0 ≤ D)
    (bound : ∀ t ∈ Ioc l r, |opened X l t - n*trend l t| ≤ D) :
    gain X l r - excess X l r ≤ 4*D*(r-l) - n*(r-l)^3/96 := by
  have h := e.lt.le
  have he := empirical hl h (X:=X) (D:=D) fun t ht => by linarith [(abs_le.mp (bound t ht)).2]
  have hc : opened X l r ≤ (binCount X l r:ℝ) := by
    unfold opened binCount
    push_cast
    apply Finset.sum_le_sum
    intro i _
    simp only [mem_Ioo,mem_Ioc]
    split_ifs <;> first | norm_num1; done | grind
  let g := density ((l+r)/2)
  have hp : 0 < density l := by unfold density; linarith
  have hm : density l ≤ g := by unfold g density; linarith
  have hn : g ≤ density r := by unfold g density; linarith
  have hm' := log_le_log hp hm
  have hn' := log_le_log (hp.trans_le hm) hn
  have hlr : log (density r)-log (density l) ≤ 2*(r-l) := by
    rw [← log_div (hp.trans_le (hm.trans hn)).ne' hp.ne']
    apply le_trans (log_le_sub_one_of_pos (div_pos (hp.trans_le (hm.trans hn)) hp))
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    unfold density
    nlinarith
  have hf : (∑ i, if X i ∈ Ioc l r then log g-log (density (X i)) else 0) =
      (binCount X l r:ℝ)*(log g-log (density r)) +
      ∑ i, if X i ∈ Ioc l r then log (density r)-log (density (X i)) else 0 := by
    unfold binCount
    push_cast
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring
  have hb : (n:ℝ)*trend l r-D ≤ binCount X l r := by
    linarith [(abs_le.mp (bound r ⟨e.lt,le_rfl⟩)).1]
  have ha := avg_bias hl h hr
  change trend l r * (log g-log (density r)) + _ ≤ _ at ha
  rw [residual_eq e hl hr,hf]
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hn'),
    mul_le_mul_of_nonneg_left hlr hd,mul_le_mul_of_nonneg_left hm' hd]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
