module
public import HistogramAIC.LikelihoodBudget
import Mathlib.Tactic

/-! Two-sided one-bin bounds for the price comparison.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n : ℕ} {X : Sample n} {l r D : ℝ}

/-- Integrate the lower count bound over prefixes. An observation at the right
endpoint contributes zero to this sum. -/
theorem distances (h : l ≤ r)
    (bound : ∀ t ∈ Ioc l r, n*trend l t - D ≤ opened X l t) :
    n*density l*(r-l)^2/2 - D*(r-l) ≤
      ∑ i, if X i ∈ Ioc l r then r-X i else 0 := by
  let f := fun i : Fin n => if X i ∈ Ioc l r then (Ioi (X i)).indicator (fun _ => (1:ℝ)) else 0
  have hf (i) : IntegrableOn (f i) (Ioc l r) volume := by
    unfold f
    split
    · exact (integrable_const _).indicator measurableSet_Ioi
    exact integrable_zero _ _ _
  have he (i) : ∫ t in Ioc l r, f i t = if X i ∈ Ioc l r then r-X i else 0 := by
    unfold f
    split
    · rename_i hx
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_comm,Ioc_inter_Ioi,max_eq_right hx.1.le,← intervalIntegral.integral_of_le hx.2,
        intervalIntegral.integral_const]
      simp
    simp
  let g := fun t : ℝ => n*density l*(t-l) - D
  have hg : Continuous g := by unfold g; fun_prop
  have hb := setIntegral_mono_on (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (integrable_finsetSum _ (fun i _ => hf i)) measurableSet_Ioc (fun t hx => by
      have eq : (∑ i, f i t) = opened X l t := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold f
        simp only [ite_apply,Set.indicator,mem_Ioc,mem_Ioo,mem_Ioi,Pi.zero_apply]
        have := hx.2
        split_ifs <;> grind
      rw [eq]
      apply le_trans _ (bound t hx)
      have ht : density l*(t-l) ≤ trend l t := by
        unfold trend cdf density
        nlinarith [sq_nonneg (t-l)]
      unfold g
      linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)])
  let G := fun t : ℝ => n*density l*(t-l)^2/2 - D*(t-l)
  have hd (t : ℝ) : HasDerivAt G (g t) t := by
    have ht := (hasDerivAt_id' t).sub_const l
    convert (((ht.pow 2).const_mul (n*density l)).div_const 2).sub (ht.const_mul D) using 1
    unfold g
    ring
  rw [integral_finsetSum _ (fun i _ => hf i),← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hg.intervalIntegrable _ _)] at hb
  simpa [G,he] using hb

theorem residual_lower (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) (hd : 0 ≤ D)
    (hc : (binCount X l r:ℝ) ≤ n*trend l r + D)
    (bound : ∀ t ∈ Ioc l r, n*trend l t - D ≤ opened X l t) :
    -(n:ℝ)*(r-l)^3/2 - 3*D*(r-l) ≤ gain X l r - excess X l r := by
  let g := density ((l+r)/2)
  have hw := sub_nonneg.mpr e.lt.le
  have hg : 1/2 ≤ g := by unfold g density; linarith
  have hp : 0 < g := by linarith
  have hs : (∑ i, if X i ∈ Ioc l r then r-X i else 0) -
      (binCount X l r:ℝ)*((r-l)/2) ≤ g*(gain X l r - excess X l r) := by
    rw [residual_eq e hl hr]
    unfold binCount
    push_cast
    rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hx
      have hi : 0 < density (X i) := by unfold density; linarith [hx.1]
      have ha := log_le_sub_one_of_pos (div_pos hi hp)
      rw [log_div hi.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at ha
      change _ ≤ g*(log g-log (density (X i)))
      have eq : g-density (X i) = r-X i-(r-l)/2 := by unfold g density; ring
      linarith
    simp
  have he : trend l r = density l*(r-l)+(r-l)^2/2 := by unfold trend cdf density; ring
  rw [he] at hc
  have ha := mul_le_mul_of_nonneg_right hc (show 0 ≤ (r-l)/2 by positivity)
  have hb := distances e.lt.le bound
  apply le_of_mul_le_mul_left _ hp
  have hn : 0 ≤ (n:ℝ)*(r-l)^3/2 + 3*D*(r-l) := by positivity
  linarith [mul_le_mul_of_nonneg_right hg hn]

/-- The square-root bound uses the count cap, without a separate upper
bound on the expected count. -/
theorem dev_error {k y J K : ℝ} (hk : 0 ≤ k) (hy : 0 < y) (hc : k ≤ K)
    (hj : 0 ≤ J) (hd : dev k y ≤ J) : |k-y| ≤ 2*√J*√K + J := by
  have hK := hk.trans hc
  have he : (√k-√y)^2 ≤ J := by
    rcases hk.eq_or_lt with h|h
    · subst k
      simpa [dev,sq_sqrt hy.le] using hd
    have ha := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hy) (sqrt_pos.mpr h))
    rw [log_div (sqrt_pos.mpr hy).ne' (sqrt_pos.mpr h).ne',log_sqrt hy.le,log_sqrt hk] at ha
    have hb := mul_le_mul_of_nonneg_right ha hk
    have eq : √y/√k*k = √y*√k := by
      conv_lhs => rhs; rw [← sq_sqrt hk]
      field_simp
    rw [sub_mul,sub_mul,eq] at hb
    rw [dev,log_div h.ne' hy.ne'] at hd
    nlinarith [sq_sqrt hk,sq_sqrt hy.le]
  have hs : |√k-√y| ≤ √J := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt he
  have ht := mul_le_mul hs (sqrt_le_sqrt hc) (sqrt_nonneg k) (sqrt_nonneg J)
  rw [← abs_of_nonneg (sqrt_nonneg k),← abs_mul,abs_of_nonneg (sqrt_nonneg k)] at ht
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  apply abs_le.mpr
  constructor <;> nlinarith [sq_sqrt hk,sq_sqrt hy.le,sq_nonneg (√k-√y)]

variable {K : ℕ} {J : ℝ}

/-- Include empty intervals, for which the deviance is just their expected count. -/
def Scan (X : Sample n) (K : ℕ) (J : ℝ) : Prop :=
  ∀ {u v}, 0 ≤ u → v ≤ 1 → 1/(n:ℝ) ≤ v-u → cap X K u v → excess X u v ≤ J

def err (K : ℕ) (J : ℝ) := 2*√J*√(K:ℝ)+J+2

private theorem opened_gap (reg : Regular X) {t : ℝ} (ht : l < t) :
    opened X l t ≤ (binCount X l t:ℝ) ∧ (binCount X l t:ℝ) ≤ opened X l t + 1 := by
  have eq : (binCount X l t:ℝ) = opened X l t + ∑ i, if X i = t then (1:ℝ) else 0 := by
    unfold binCount opened
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mem_Ioc,mem_Ioo]
    split_ifs <;> grind
  rw [eq]
  by_cases h : ∃ i, X i = t
  · obtain ⟨i,rfl⟩ := h
    simp [reg.inj.eq_iff]
  push Not at h
  simp [h]

theorem Scan.prefix (s : Scan X K J) (reg : Regular X) (hj : 0 ≤ J)
    (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) (c : cap X K l r) :
    ∀ t ∈ Ioc l r, |opened X l t - n*trend l t| ≤ err K J := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have base {u : ℝ} (hu : u ≤ r) (hw : 1/(n:ℝ) ≤ u-l) :
      |(binCount X l u:ℝ) - n*trend l u| ≤ 2*√J*√(K:ℝ)+J := by
    have h : l < u := by linarith [show 0 < 1/(n:ℝ) by positivity]
    have cu : cap X K l u := by
      unfold cap at *
      rw [count_add X h.le hu] at c
      omega
    have hm : 0 < mass n l u := by
      apply mul_pos hn
      exact sub_pos.mpr (strictMonoOn_cdf ⟨hl,h.le.trans (hu.trans hr)⟩ ⟨hl.trans h.le,hu.trans hr⟩ h)
    exact dev_error (Nat.cast_nonneg _) hm (by exact_mod_cast (show binCount X l u ≤ K from cu))
      hj (s hl (hu.trans hr) hw cu)
  intro t ht
  obtain ⟨lo,hi⟩ := opened_gap reg ht.1
  unfold err
  by_cases h : 1/(n:ℝ) ≤ t-l
  · obtain ⟨h1,h2⟩ := abs_le.mp (base ht.2 h)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let u := l+1/(n:ℝ)
  have hu : u ≤ r := by unfold u; linarith [e.width]
  have ht' : t ≤ u := by unfold u; linarith
  have hc : binCount X l t ≤ binCount X l u := by rw [count_add X ht.1.le ht']; omega
  have hv : (n:ℝ)*trend l u ≤ 2 := by
    have he : trend l u ≤ 2*(u-l) := by
      unfold trend cdf
      nlinarith [ht.1,hu.trans hr]
    have ha := mul_le_mul_of_nonneg_left he hn.le
    have hb : (n:ℝ)*(u-l) = 1 := by unfold u; rw [add_sub_cancel_left,mul_one_div_cancel hn.ne']
    linarith
  have h1 := strictMonoOn_cdf.monotoneOn (show l ∈ Icc (0:ℝ) 1 from ⟨hl,e.lt.le.trans hr⟩)
    ⟨hl.trans ht.1.le,ht.2.trans hr⟩ ht.1.le
  have h2 := strictMonoOn_cdf.monotoneOn (show t ∈ Icc (0:ℝ) 1 from ⟨hl.trans ht.1.le,ht.2.trans hr⟩)
    ⟨hl.trans (ht.1.le.trans ht'),hu.trans hr⟩ ht'
  have h3 : 0 ≤ (n:ℝ)*trend l t := mul_nonneg hn.le (sub_nonneg.mpr h1)
  have h4 : (n:ℝ)*trend l t ≤ n*trend l u := mul_le_mul_of_nonneg_left (sub_le_sub h2 le_rfl) hn.le
  have h5 : 0 ≤ opened X l t := by unfold opened; positivity
  have h6 := (abs_le.mp (base hu (by unfold u; linarith))).2
  have h7 : 0 ≤ 2*√J*√(K:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_le (α:=ℝ) |>.mpr hc]⟩

def spanBound (n K : ℕ) (J : ℝ) := 2*((K:ℝ)+err K J)/n

def rewardBound (n K : ℕ) (J : ℝ) :=
  J + 4*err K J*spanBound n K J + n*(spanBound n K J)^3/2

theorem Scan.reward (s : Scan X K J) (reg : Regular X) (hj : 0 ≤ J)
    (e : Bin X l r) (c : cap X K l r) :
    |gain X l r| ≤ rewardBound n K J := by
  have hd : 0 ≤ err K J := by unfold err; positivity
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  by_cases h : 0 ≤ l ∧ r ≤ 1
  case neg =>
    rw [gain,ite_eq_right h,abs_zero]
    unfold rewardBound spanBound
    positivity
  obtain ⟨hl,hr⟩ := h
  have hx := s hl hr e.width c
  have hw := sub_pos.mpr e.lt
  have hy : 0 < mass n l r := mul_pos hn (sub_pos.mpr
    (strictMonoOn_cdf ⟨hl,e.lt.le.trans hr⟩ ⟨hl.trans e.lt.le,hr⟩ e.lt))
  have hc : (binCount X l r:ℝ) ≤ K := by exact_mod_cast (show binCount X l r ≤ K from c)
  have hdev : 0 ≤ excess X l r := dev_nonneg
    (by exact_mod_cast (show 0 < binCount X l r from e.count)) hy
  have ha : |(binCount X l r:ℝ) - n*trend l r| ≤ err K J :=
    (dev_error (Nat.cast_nonneg _) hy hc hj hx).trans (by unfold err; linarith)
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  have hb : r-l ≤ spanBound n K J := by
    unfold spanBound
    rw [le_div_iff₀ hn]
    have ht : (r-l)/2 ≤ trend l r := by unfold trend cdf; nlinarith
    linarith [mul_le_mul_of_nonneg_left ht hn.le]
  have hp := s.prefix reg hj hl hr e c
  have hu := residual_upper hl hr e hd hp
  have hv := residual_lower hl hr e hd (by linarith)
    (fun t ht => by linarith [(abs_le.mp (hp t ht)).1])
  have hm := mul_le_mul_of_nonneg_left hb hd
  have h3 : (n:ℝ)*(r-l)^3 ≤ n*(spanBound n K J)^3 := by gcongr
  have h4 : 0 ≤ (n:ℝ)*(r-l)^3 := by positivity
  unfold rewardBound
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg hd hw.le]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
