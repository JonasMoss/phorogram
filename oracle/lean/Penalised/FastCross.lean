module
public import Penalised.FastScore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! Integration by parts for the centred term, with an arbitrary absolutely continuous
test function. Adapted from the least squares identity in FrequencyRule.Score. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open MeasureTheory Real Set Bias
open scoped Classical
variable {f g F : ℝ → ℝ} {n : ℕ} {l u y : ℝ} {X : Fin n → ℝ} {D : Bins}

private theorem jump (h : AbsolutelyContinuousOnInterval F l u) (hl : l < u) (y : ℝ) :
    IntervalIntegrable (fun t => (if l ≤ y ∧ y < t then (1:ℝ) else 0) * deriv F t) volume l u ∧
    (∫ t in l..u, (if l ≤ y ∧ y < t then (1:ℝ) else 0) * deriv F t) =
      if l ≤ y ∧ y < u then F u - F y else 0 := by
  have hi := h.intervalIntegrable_deriv
  by_cases hy : l ≤ y
  swap
  · simp [hy]
  have e1 : (fun t => (if l ≤ y ∧ y < t then (1:ℝ) else 0) * deriv F t) =
      (Ioi y).indicator (deriv F) := by
    funext t; by_cases ht : y < t <;> simp [indicator,ht,hy]
  rw [e1]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le] at hi ⊢
    exact hi.indicator measurableSet_Ioi
  rw [intervalIntegral.integral_of_le hl.le,setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi,sup_eq_right.mpr hy]
  by_cases hu : y < u
  · rw [ite_eq_left ⟨hy,hu⟩,← intervalIntegral.integral_of_le hu.le]
    refine (h.mono ?_).integral_deriv_eq_sub
    rw [uIcc_of_le hu.le,uIcc_of_le hl.le]
    exact Icc_subset_Icc_left hy
  rw [ite_eq_right fun h' => hu h'.2,Ioc_eq_empty (fun h' => hu h'),setIntegral_empty]

def localTerm (F f : ℝ → ℝ) (X : Fin n → ℝ) (l u c : ℝ) :=
  (∑ i, if l ≤ X i ∧ X i < u then F (X i) else 0) -
    (n:ℝ)*(∫ t in l..u, f t * F t) - (n:ℝ)*c*massErr f X l u

theorem local_parts (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ)
    (h : AbsolutelyContinuousOnInterval F l u) (hl : l < u) (c : ℝ) :
    IntervalIntegrable (fun t => massErr f X l t * deriv F t) volume l u ∧
    localTerm F f X l u c = n*((F u-c)*massErr f X l u -
      ∫ t in l..u, massErr f X l t * deriv F t) := by
  have hj (i : Fin n) := jump h hl (X i)
  have e1 (t : ℝ) : sampleMass X l t * deriv F t =
      (∑ i, (if l ≤ X i ∧ X i < t then (1:ℝ) else 0) * deriv F t) / n := by
    rw [sampleMass,div_mul_eq_mul_div,Finset.sum_mul]
  have i1 : IntervalIntegrable (fun t => sampleMass X l t * deriv F t) volume l u := by
    simp_rw [e1]
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ fun i _ => (hj i).1).div_const (n:ℝ)
  let p := fun t => prim f t - prim f l
  have i2 : IntervalIntegrable (fun t => p t * deriv F t) volume l u :=
    h.intervalIntegrable_deriv.continuousOn_mul ((prim_cont hf).sub continuous_const).continuousOn
  have s1 : (∫ t in l..u, sampleMass X l t * deriv F t) =
      F u*sampleMass X l u - (∑ i, if l ≤ X i ∧ X i < u then F (X i) else 0)/n := by
    simp_rw [e1]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum fun i _ => (hj i).1]
    simp_rw [fun i => (hj i).2]
    rw [sampleMass,mul_div_assoc',← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have dp (x : ℝ) : HasDerivAt p (f x) x := (prim_deriv hf x).sub_const _
  have ep : deriv p = f := funext fun x => (dp x).deriv
  have cp : ContDiff ℝ 1 p := contDiff_one_iff_deriv.mpr
    ⟨fun x => (dp x).differentiableAt, by rwa [ep]⟩
  obtain ⟨K,hK⟩ := cp.contDiffOn.exists_lipschitzOnWith (n := 1) (by norm_num)
    (convex_uIcc l u) isCompact_uIcc
  have s2 := hK.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul h
  rw [ep,show p l = 0 by simp [p]] at s2
  have e2 (t : ℝ) : massErr f X l t * deriv F t =
      sampleMass X l t * deriv F t - p t * deriv F t := by unfold massErr p; ring
  simp_rw [e2]
  refine ⟨i1.sub i2,?_⟩
  rw [intervalIntegral.integral_sub i1 i2,s1,s2]
  unfold localTerm massErr p
  field_simp
  ring

def variationCost (F : ℝ → ℝ) (e : ℝ × ℝ) := ∫ t in e.1..e.2, |deriv F t|

theorem local_bound (hf : Dens f g) (hn : 0 < n) {e : ℝ × ℝ} (he : Inside e)
    (h : AbsolutelyContinuousOnInterval F e.1 e.2) {z : ℝ} (hz : z ∈ Icc e.1 e.2)
    {R : ℝ} (hr : ∀ t ∈ Icc e.1 e.2, |centered (densLaw f) X e.1 t| ≤ R) :
    |localTerm F f X e.1 e.2 (F z)| ≤ 2*R*variationCost F e := by
  have hl := he.2.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ (t) (ht : t ∈ Icc e.1 e.2) : |massErr f X e.1 t| ≤ R/n := by
    have h' := hr t ht
    rw [centered_eq hf hn X he.1 ht.1 (ht.2.trans he.2.2),abs_mul,abs_of_pos hn',mul_comm] at h'
    exact (le_div_iff₀ hn').mpr h'
  have h₂ := h₁ e.2 (right_mem_Icc.mpr hl.le)
  have h₃ : |F e.2-F z| ≤ variationCost F e := by
    have hs : uIcc z e.2 ⊆ uIcc e.1 e.2 := by
      rw [uIcc_of_le hz.2,uIcc_of_le hl.le]
      exact Icc_subset_Icc_left hz.1
    rw [← (h.mono hs).integral_deriv_eq_sub]
    exact (intervalIntegral.abs_integral_le_integral_abs hz.2).trans
      (intervalIntegral.integral_mono_interval hz.1 hz.2 le_rfl
        (ae_of_all _ fun _ => abs_nonneg _) h.intervalIntegrable_deriv.abs)
  obtain ⟨hi,hp⟩ := local_parts hf.cont hn X h hl (F z)
  have h₄ : |∫ t in e.1..e.2, massErr f X e.1 t * deriv F t| ≤ R/n * variationCost F e := by
    unfold variationCost
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans
      (intervalIntegral.integral_mono_on hl.le hi.abs (h.intervalIntegrable_deriv.abs.const_mul _) ?_)
    intro t ht
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h₁ t ht) (abs_nonneg _)
  rw [hp,abs_mul,abs_of_pos hn']
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (show _ ≤ variationCost F e*(R/n) from ?_) h₄)) hn'.le).trans_eq ?_
  · rw [abs_mul]
    exact mul_le_mul h₃ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₃)
  field_simp
  ring

theorem cross_bound (hf : Dens f g) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hD : FreePartition D) (γ : ℝ) (hac : AbsolutelyContinuousOnInterval (psi γ ∘ f) 0 1)
    {R : ℝ × ℝ → ℝ} (hr : ∀ e ∈ D, ∀ t ∈ Icc e.1 e.2,
      |centered (densLaw f) X e.1 t| ≤ R e) {d L : ℝ} (hd : 0 < d) (hl : 0 < L) :
    |cross γ f X d L D| ≤ (∑ e ∈ D, 2*R e * variationCost (psi γ ∘ f) e)/(d*L) := by
  let T := psi γ ∘ f
  have hi : IntervalIntegrable (fun x => f x*T x) volume 0 1 :=
    hac.continuousOn.intervalIntegrable.continuousOn_mul hf.cont.continuousOn
  have hobs : (∑ e ∈ D, ∑ i, if e.1 ≤ X i ∧ X i < e.2 then T (X i) else 0) =
      ∑ i, psi γ (f (X i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e,he,hie⟩ := hD.covers _ (hX i)
    rw [Finset.sum_eq_single e,ite_eq_left ⟨hie.1,hie.2⟩]
    · rfl
    · exact fun b hb hne => ite_eq_right fun h =>
        disjoint_left.mp (hD.disjoint hb he hne) ⟨h.1,h.2⟩ hie
    exact fun h => (h he).elim
  have eq : tangentSum γ f X - linearTerm γ f X D =
      ∑ e ∈ D, localTerm T f X e.1 e.2 (psi γ (avg f e)) := by
    unfold localTerm
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hobs,← Finset.mul_sum,sum_integral_eq hD hi]
    unfold tangentSum linearTerm
    rw [Finset.mul_sum]
    simp only [massErr,mul_assoc,T,Function.comp_apply]
  unfold cross
  rw [eq,abs_div,abs_of_pos (mul_pos hd hl)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) (mul_pos hd hl).le
  intro e he
  have he' : Inside e := hD.proper e he
  have hs : uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le he'.2.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc he'.1 he'.2.2
  obtain ⟨z,hz,hz'⟩ := avg_attained hf.cont he'
  rw [← hz']
  exact local_bound hf hn he' (hac.mono hs) (Ioo_subset_Icc_self hz) (hr _ he)

open scoped NNReal

/-- Each cell can use its own Lipschitz bound, including zero on flat cells. -/
theorem lip_cross (hf : Dens f g) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hD : FreePartition D) (γ : ℝ) {K : ℝ≥0}
    (hK : LipschitzOnWith K (psi γ ∘ f) (Icc (0:ℝ) 1))
    {J : ℝ × ℝ → ℝ≥0} (hj : ∀ e ∈ D, LipschitzOnWith (J e) (psi γ ∘ f) (Icc e.1 e.2))
    {R : ℝ × ℝ → ℝ} (hr : ∀ e ∈ D, ∀ t ∈ Icc e.1 e.2,
      |centered (densLaw f) X e.1 t| ≤ R e) {d L : ℝ} (hd : 0 < d) (hl : 0 < L) :
    |cross γ f X d L D| ≤ (∑ e ∈ D, 2*R e * ((e.2-e.1)*(J e:ℝ)))/(d*L) := by
  have hac : AbsolutelyContinuousOnInterval (psi γ ∘ f) 0 1 :=
    (show LipschitzOnWith K (psi γ ∘ f) (uIcc (0:ℝ) 1) by
      rwa [uIcc_of_le zero_le_one]).absolutelyContinuousOnInterval
  refine (cross_bound hf hn hX hD γ hac hr hd hl).trans
    (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (mul_pos hd hl).le)
  intro e he
  obtain ⟨h1,h2,h3⟩ := hD.proper e he
  have hr' := (abs_nonneg _).trans (hr e he _ (left_mem_Icc.mpr h2.le))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := hac.intervalIntegrable_deriv.abs.mono_set
    (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
      rw [uIcc_of_le h2.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc h1 h3)
  have hp (x) (hx : x ∈ Ioo e.1 e.2) : |deriv (psi γ ∘ f) x| ≤ (J e:ℝ) := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) (hj e he)
  simpa only [variationCost,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on_of_le_Ioo h2.le hi intervalIntegrable_const hp

end OracleCount.Penalised.Extreme.Fast
