module

public import HaarRisk.Adaptive

/-! # A rigorous bound on the adaptive angular integral

The expression inside the absolute value in the angular representation is monotone.
Bound its square by the larger endpoint square, use monotonicity of the radial integral,
then enclose the exponential by 32 products. All finite integer checks are kernel proofs.
The Gaussian change of coordinates leading to this representation is separate. -/

open MeasureTheory
noncomputable section
namespace OracleCount.HaarRisk.Adaptive

set_option maxHeartbeats 2500000

private def w (i : ℕ) : ℕ :=
  let j := i+1
  let a := 4096+i*i
  let b := 4096+j*j
  max (((223607*(4096-i*i)-128*i*100000)+a-1)/a)
      (((128*j*100000-223606*(4096-j*j))+b-1)/b)

private def x (i : ℕ) : ℕ := min 100000 ((446631*60000000000*100000+400000*2*(w i)^2*32-1)/(400000*2*(w i)^2*32))
private def lo (i : ℕ) : ℕ := (100000-x i)^32/100000^31

private theorem facts : ∀ i : Fin 64, let j := i.val + 1
    0 < w i ∧ 223607*4096 ≤ 128*i.val*100000+w i*(4096+i.val^2)+223607*i.val^2 ∧
    128*j*100000+223606*j^2 ≤ 223606*4096+w i*(4096+j^2) ∧
    x i ≤ 100000 ∧ (lo i = 0 ∨ 446631*60000000000*100000 ≤ x i*400000*2*(w i)^2*32) ∧
    lo i ≤ 100000 ∧ lo i*100000^31 ≤ (100000-x i)^32 ∧
    2*(w i)^2*(100000-lo i)*4096 ≤ rect i*60000000000*(4096+i.val^2) := by
  decide +kernel

@[expose] public def z (r : ℝ) := (√5*(1-r^2)-2*r)/(1+r^2)

private theorem z_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    z b ≤ z a := by
  have h : 0 ≤ 1-a*b := by nlinarith
  unfold z
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ b^2-a^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) h, mul_nonneg (Real.sqrt_nonneg 5) hp]

private theorem radial_mono {u v t : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) :
    u*(1-Real.exp (-(t/u))) ≤ v*(1-Real.exp (-(t/v))) := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [zero_mul]
    exact mul_nonneg hv.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp [ht,hv.le,div_nonneg])))
  have hm : Real.exp (-(t/v))*(t/v+1) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact Real.add_one_le_exp _
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/v-t/u)) (Real.exp_pos (-(t/v))).le
  rw [← Real.exp_add, show -(t/v)+(t/v-t/u) = -(t/u) by ring] at h
  have he : u*(t/u) = v*(t/v) := by field_simp
  linarith only [mul_le_mul_of_nonneg_left h hu.le,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr huv),congrArg (Real.exp (-(t/v)) * ·) he]

@[expose] public def angular (r : ℝ) :=
  let v := z r ^ 2 / 3
  v*(1-Real.exp (-((446631/400000)/v)))/(1+r^2)

private theorem rect_bound (i : ℕ) (hi : i < 64) (r : ℝ)
    (hr : r ∈ Set.Icc ((i:ℝ)/64) (((i:ℝ)+1)/64)) :
    angular r ≤ (rect i : ℝ)/100000 := by
  obtain ⟨hw,ha,hb,hx,he,hl,hk,hc⟩ := facts ⟨i,hi⟩
  change x i ≤ 100000 at hx
  change lo i ≤ 100000 at hl
  have hw' : (0:ℝ) < w i := by exact_mod_cast hw
  have ha' : (223607:ℝ)*4096 ≤ 128*i*100000+w i*(4096+(i:ℝ)^2)+223607*(i:ℝ)^2 := by
    exact_mod_cast ha
  have hb' : (128:ℝ)*(i+1)*100000+223606*((i:ℝ)+1)^2 ≤
      223606*4096+w i*(4096+((i:ℝ)+1)^2) := by exact_mod_cast hb
  have hx' : (x i:ℝ) ≤ 100000 := by exact_mod_cast hx
  have hl' : (lo i:ℝ) ≤ 100000 := by exact_mod_cast hl
  have hk' : (lo i:ℝ)*100000^31 ≤ (100000-(x i:ℝ))^32 := by
    change lo i*100000^31 ≤ (100000-x i)^32 at hk
    exact_mod_cast hk
  have hc' : 2*(w i:ℝ)^2*(100000-lo i)*4096 ≤ (rect i:ℝ)*60000000000*(4096+(i:ℝ)^2) := by
    change 2*(w i)^2*(100000-lo i)*4096 ≤ rect i*60000000000*(4096+i^2) at hc
    exact_mod_cast hc
  have hi' : (i:ℝ)+1 ≤ 64 := by exact_mod_cast hi
  have hr0 : 0 ≤ (i:ℝ)/64 := by positivity
  have hr1 : ((i:ℝ)+1)/64 ≤ 1 := by linarith
  have hzl : z r ≤ w i/100000 := by
    refine (z_anti hr0 hr.1 (hr.2.trans hr1)).trans ?_
    unfold z
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hs : √5 ≤ 223607/100000 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    have hs' : 0 ≤ 1 - ((i:ℝ)/64)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hs hs',ha']
  have hzr : -(w i:ℝ)/100000 ≤ z r := by
    refine le_trans ?_ (z_anti (hr0.trans hr.1) hr.2 hr1)
    unfold z
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hs : 223606/100000 ≤ √5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
    have hs' : 0 ≤ 1 - (((i:ℝ)+1)/64)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hs hs',hb']
  let V := 2*(w i:ℝ)^2/60000000000
  have hv : 0 < V := by unfold V; positivity
  have hv' : z r ^ 2 / 3 ≤ V := by
    unfold V
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzl) (sub_nonneg.mpr hzr)]
  have hex : (lo i:ℝ)/100000 ≤ Real.exp (-((446631/400000)/V)) := by
    rcases he with he|he
    · change lo i = 0 at he
      rw [he,Nat.cast_zero,zero_div]
      positivity
    have he' : (446631:ℝ)*60000000000*100000 ≤ (x i:ℝ)*400000*2*(w i:ℝ)^2*32 := by exact_mod_cast he
    have hxv : (446631/400000)/V/32 ≤ x i / (100000:ℝ) := by
      unfold V
      field_simp
      linarith only [he']
    calc
      _ ≤ (1-(x i:ℝ)/100000)^32 := by
        rw [show (1:ℝ)-(x i:ℝ)/100000 = (100000-x i)/100000 by ring,div_pow]
        field_simp
        linarith only [hk']
      _ ≤ Real.exp (-((446631/400000)/V/32))^32 := by
        refine pow_le_pow_left₀ (by linarith only [hx']) ?_ _
        linarith only [hxv,Real.add_one_le_exp (-((446631/400000)/V/32))]
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  unfold angular
  dsimp only
  rw [div_le_iff₀ (by positivity)]
  refine (radial_mono (by norm_num) (by positivity) hv' hv).trans ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hex 1) hv.le).trans ?_
  have hrr := pow_le_pow_left₀ hr0 hr.1 2
  unfold V
  linarith only [hc',mul_le_mul_of_nonneg_left hrr (Nat.cast_nonneg (α:=ℝ) (rect i))]

public theorem angular_integrable : IntervalIntegrable angular volume 0 1 := by
  have hc : Continuous (fun r : ℝ => z r ^ 2 / 3 / (1+r^2)) := by
    unfold z
    fun_prop (disch := intros; positivity)
  have hm : Measurable angular := by
    unfold angular z
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine (hc.integrableOn_Icc).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro r
  have hp : 0 ≤ 1 - Real.exp (-((446631/400000)/(z r^2/3))) := by
    rw [sub_nonneg,Real.exp_le_one_iff,neg_nonpos]
    positivity
  unfold angular
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)) (by positivity)

public theorem angular_bound :
    (∫ r in (0:ℝ)..1, angular r) ≤ (total 64:ℝ)/(100000*64) := by
  have hi := angular_integrable
  have h : ∀ n : ℕ, n ≤ 64 →
      (∫ r in (0:ℝ)..(n:ℝ)/64, angular r) ≤ (total n:ℝ)/(100000*64) := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      intro hn
      have hl : (n:ℝ)/64 ≤ ((n:ℝ)+1)/64 := by linarith
      have ha : (n:ℝ)/64 ∈ Set.uIcc (0:ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨by positivity,by have : (n:ℝ)+1 ≤ 64 := by exact_mod_cast hn
                                linarith⟩
      have hb : ((n:ℝ)+1)/64 ∈ Set.uIcc (0:ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨by positivity,by have : (n:ℝ)+1 ≤ 64 := by exact_mod_cast hn
                                linarith⟩
      have hi₁ := hi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ha)
      have hi₂ := hi.mono_set (Set.uIcc_subset_uIcc ha hb)
      have hstep := intervalIntegral.integral_mono_on hl hi₂ intervalIntegrable_const
        (rect_bound n hn)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hstep
      rw [Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
        total,Nat.cast_add]
      linarith only [ih (by omega),hstep]
  simpa using h 64 le_rfl

/-- The strict comparison for the angular representation of the adaptive coefficient. -/
public theorem angular_separation :
    risk (4/Real.pi * ∫ r in (0:ℝ)..1, angular r) < 0.681 ∧
    risk (4/Real.pi * ∫ r in (0:ℝ)..1, angular r) < haarK :=
  separation (mul_le_mul_of_nonneg_left angular_bound (by positivity))

end OracleCount.HaarRisk.Adaptive
