module
public import RegularSecond.AIC.LogChi

/-! # Simultaneous linear, cell and entropy bounds through n^4
See oracle/notes/regular-ranking.md sections 13.1 and 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c F θ : ℝ}

theorem avg_bounds (hf : UnitH1 f f')
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hB : ∀ y, f y ≤ F) (hm : 0 < m)
    {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    c ≤ avg f (1/m) 0 x ∧ avg f (1/m) 0 x ≤ F ∧
      ∃ j ∈ range m, x ∈ ucell m j ∧ avg f (1/m) 0 x = m * pr f m j := by
  have H : 0 < (1:ℝ)/m := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have hxc : x ∈ cell (1 / (m:ℝ)) 0 (bin (1 / m) 0 x) := (bin_eq_iff H).mp rfl
  obtain ⟨j,hj,e⟩ : ∃ j ∈ Finset.range m, (j:ℤ) = bin (1 / m) 0 x := by
    by_contra z; push Not at z; exact cell_outside hm z hxc hx
  have hu : x ∈ ucell m j := by rw [ucell,e]; exact hxc
  have eq : avg f (1/m) 0 x = m * pr f m j := avg_ucell hm hu
  refine ⟨?_,?_,j,hj,hu,eq⟩
  · rw [eq,mul_comm]
    exact (div_le_iff₀ hm').mp (pr_lower hf hb hm hj)
  · rw [eq]
    have := (le_div_iff₀ hm').mp (hf.pr_le hm hB j)
    linarith

theorem residual_zero (hf : UnitH1 f f') (hm : 0 < m) {x : ℝ}
    (hx : x ∉ Set.Ioc (0:ℝ) 1) : logResidual f m x = 0 := by
  unfold logResidual
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · have x0 : x = 0 := by
      by_contra ne
      exact hx ⟨lt_of_le_of_ne h.1 (Ne.symm ne),h.2⟩
    have H : 0 < (1:ℝ)/m := by positivity
    have e : avg f (1/m) 0 x = 0 := by
      have hz : bin (1/(m:ℝ)) 0 x = -1 := by rw [x0]; simp [bin]
      unfold avg mass
      rw [hz,setIntegral_congr_ae (g := fun _ => (0:ℝ)) (measurableSet_cell _ _ _)]
      · simp
      · have : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
        filter_upwards [this] with y h0 hy
        apply hf.outside
        intro hi
        have := hy.2
        norm_num at this
        exact h0 (le_antisymm this hi.1)
    rw [e,div_zero,log_zero]
  · rw [hf.outside x h,zero_div,log_zero]

theorem residual_le (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hB : ∀ y, f y ≤ F) (hm : 0 < m) (x : ℝ) :
    |logResidual f m x| ≤ F/c ∧
      f x * logResidual f m x ^ 2 ≤ F/c^2 * (f x - avg f (1/m) 0 x)^2 := by
  have F0 : 0 ≤ F := (hf.nonneg 0).trans (hB 0)
  by_cases hx : x ∈ Set.Ioc (0:ℝ) 1
  · obtain ⟨a,b,_⟩ := avg_bounds hf hb hB hm hx
    have hfx := hb x hx
    have fp := hc.trans_le hfx
    have ap := hc.trans_le a
    have l : |logResidual f m x| ≤ |f x - avg f (1/m) 0 x|/c := by
      unfold logResidual
      have u := log_le_sub_one_of_pos (div_pos fp ap)
      have v := log_le_sub_one_of_pos (div_pos ap fp)
      rw [← inv_div (f x),log_inv] at v
      rw [div_sub_one ap.ne'] at u
      rw [inv_div,div_sub_one fp.ne'] at v
      have u' : (f x - avg f (1/m) 0 x)/avg f (1/m) 0 x ≤ |f x - avg f (1/m) 0 x|/c :=
        (div_le_div_of_nonneg_right (le_abs_self _) ap.le).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) hc a)
      have v' : (avg f (1/m) 0 x - f x)/f x ≤ |f x - avg f (1/m) 0 x|/c := by
        rw [abs_sub_comm]
        exact (div_le_div_of_nonneg_right (le_abs_self _) fp.le).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) hc hfx)
      rw [abs_le]
      constructor <;> linarith
    constructor
    · refine l.trans (div_le_div_of_nonneg_right ?_ hc.le)
      rw [abs_le]
      constructor <;> linarith [hB x]
    · have q := pow_le_pow_left₀ (abs_nonneg _) l 2
      rw [sq_abs,div_pow,sq_abs] at q
      calc
        _ ≤ F * ((f x - avg f (1/m) 0 x)^2/c^2) := by gcongr; exact hB x
        _ = _ := by ring
  · rw [residual_zero hf hm hx]
    constructor
    · rw [abs_zero]; positivity
    · rw [zero_pow two_ne_zero,mul_zero]; positivity

/-- Average log density on the sample. -/
def entropic (f : ℝ → ℝ) (X : Fin n → ℝ) := (∑ i, log (f (X i)))/n

/-- Centered empirical average of the log ratio between f and its histogram projection. -/
def slant (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  entropic f X + linear f m X - bias f m

theorem sum_cells (hm : 0 < m) {X : Fin n → ℝ} (hx : Inside X) (g : ℕ → ℝ)
    (u : ℝ → ℝ) (hu : ∀ j ∈ range m, ∀ x ∈ ucell m j, u x = g j) :
    ∑ i, u (X i) = ∑ j ∈ range m, cells m X j * g j := by
  have H : 0 < (1:ℝ)/m := by positivity
  simp only [cells,count_eq_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hxc : X i ∈ cell (1 / (m:ℝ)) 0 (bin (1 / m) 0 (X i)) := (bin_eq_iff H).mp rfl
  obtain ⟨j,hj,e⟩ : ∃ j ∈ Finset.range m, (j:ℤ) = bin (1 / m) 0 (X i) := by
    by_contra z; push Not at z; exact cell_outside hm z hxc (hx i)
  rw [hu j hj (X i) (by rw [ucell,e]; exact hxc),sum_eq_single_of_mem j hj]
  · rw [ite_eq_left e.symm,one_mul]
  · intro k _ ne
    have : ¬ bin (1/(m:ℝ)) 0 (X i) = (k:ℤ) := by rw [← e]; exact_mod_cast ne.symm
    rw [ite_eq_right this,zero_mul]

theorem slant_eq (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hB : ∀ y, f y ≤ F)
    (hm : 0 < m) {X : Fin n → ℝ} (hx : Inside X) :
    slant f m X = (∑ i, logResidual f m (X i))/n - bias f m := by
  have a := sum_cells hm hx (fun j => log (m*pr f m j)) (fun x => log (avg f (1/m) 0 x))
    (fun j _ x hx => by rw [avg_ucell hm hx]; rfl)
  have b : ∑ i, logResidual f m (X i) = ∑ i, log (f (X i)) -
      ∑ i, log (avg f (1/m) 0 (X i)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    exact log_div (hc.trans_le (hb _ (hx i))).ne'
      (hc.trans_le (avg_bounds hf hb hB hm (hx i)).1).ne'
  have d : linear f m X = -(∑ j ∈ range m, cells m X j * log (m*pr f m j))/n := by
    rw [linear,empirical,neg_div,sum_div]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp only [masses,data,cells,dite_eq_left (mem_range.mp hj)]
    ring
  rw [slant,entropic,b,a,d]
  ring

theorem slant_tail (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hB : ∀ y, f y ≤ F)
    (ht : 0 < θ) (ht' : 2*θ*(F/c) ≤ 1) (hn : 0 < n) (hm : 0 < m) (x : ℝ) :
    (sampleLaw f n).real {X | Inside X ∧
      θ*(F/c^2)*OracleCount.RegularSecond.bias f (1/m) 0 + x/θ/n ≤ |slant f m X|} ≤ 2*exp (-x) := by
  have H : 0 < (1:ℝ)/m := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have F0 : 0 ≤ F := (hf.nonneg 0).trans (hB 0)
  have t := hf.sum_tail (measurable_residual hf m)
    (fun y => (residual_le hf hc hb hB hm y).1) ht.le ht'
    n (n*θ*(F/c^2)*OracleCount.RegularSecond.bias f (1/m) 0 + x/θ)
  have i := (hf.memLp.sub (memLp_avg (a := 0) H hf.memLp)).integrable_sq
  have v : (∫ y, f y * logResidual f m y ^ 2) ≤
      F/c^2*OracleCount.RegularSecond.bias f (1/m) 0 := by
    unfold OracleCount.RegularSecond.bias
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun y =>
      mul_nonneg (hf.nonneg y) (sq_nonneg _)) (i.const_mul _)
      (.of_forall fun y => (residual_le hf hc hb hB hm y).2)
  have e : (∫ y, f y * logResidual f m y) = bias f m := by
    rw [hf.integral_eq (g := fun y => f y * logResidual f m y) (by intro y hy; simp [hy])]
    exact (mean_bias hf hc hb hm).1
  have := hf.isProbability_sample n
  refine (measureReal_mono ?_).trans (t.trans ?_)
  · rintro X ⟨hx,hX⟩
    change _ ≤ |(∑ i, logResidual f m (X i)) - n * ∫ y, f y * logResidual f m y|
    rw [slant_eq hf hc hb hB hm hx] at hX
    rw [e,show (∑ i, logResidual f m (X i)) - n * bias f m =
      n*((∑ i, logResidual f m (X i))/n - bias f m) by field_simp,abs_mul,Nat.abs_cast]
    have a := mul_le_mul_of_nonneg_left hX hn'.le
    rw [mul_add,mul_div_cancel₀ _ hn'.ne'] at a
    linarith
  · gcongr
    rw [mul_add θ,mul_div_cancel₀ _ ht.ne']
    linarith [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (n:ℝ)*θ^2)]

theorem union_twenty (hf : UnitH1 f f') (hn : 2 ≤ n)
    {A : ℕ → Set (Fin n → ℝ)} (h : ∀ m, 0 < m → m ≤ n^4 →
      (sampleLaw f n).real (A m) ≤ 2*m*exp (-(20*log n))) :
    (sampleLaw f n).real {X | ∃ m : ℕ, 0 < m ∧ m ≤ n^4 ∧ X ∈ A m} ≤ 2/(n:ℝ)^12 := by
  have := hf.isProbability_sample n
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  refine (measureReal_mono (s₂ := ⋃ m ∈ Icc 1 (n^4), A m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (g := fun _ => 2/(n:ℝ)^16)
      fun m hm => ?_).trans_eq ?_))
  · rintro X ⟨m,a,b,c⟩
    exact Set.mem_iUnion₂.mpr ⟨m,mem_Icc.mpr ⟨a,b⟩,c⟩
  · refine (h m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2).trans ?_
    rw [exp_neg,show 20*log n = log ((n:ℝ)^20) by rw [log_pow]; norm_num,
      exp_log (by positivity)]
    have b : (m:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast (mem_Icc.mp hm).2
    calc _ ≤ 2*(n:ℝ)^4*((n:ℝ)^20)⁻¹ := by gcongr
      _ = _ := by field_simp
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow]
    field_simp

/-- The linear term, on the scale of hindsight plus a vanishing share of the bias. -/
theorem slant_control (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ Strong f fun n X => ∀ m : ℕ, 0 < m → m ≤ n^4 →
      |slant f m X| ≤ C*(unitScale f f' n +
        tiltRate f f' n*OracleCount.RegularSecond.bias f (1/m) 0) := by
  obtain ⟨F,hF,hB⟩ := hf.bounded
  obtain ⟨H,hH,r⟩ := prices hf
  refine ⟨F/c^2+H,by positivity,?_⟩
  suffices h : Strong f fun n X => Inside X → ∀ m : ℕ, 0 < m → m ≤ n^4 →
      |slant f m X| ≤ (F/c^2+H)*(unitScale f f' n +
        tiltRate f f' n*OracleCount.RegularSecond.bias f (1/m) 0) by
    exact h.mono hf (.of_forall fun n => (hf.ae_mem n).mono fun X hx k => k hx)
  refine ⟨2,two_pos,?_⟩
  filter_upwards [r,rate_small hf (show 0 < c/(2*F) by positivity),unitScale_pos hf,
    eventually_ge_atTop 2] with n hr ha hg hn
  have := hf.isProbability_sample n
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  obtain ⟨hx,h1,h2,h3,h4⟩ := hr
  set a := tiltRate f f' n
  set g := unitScale f f' n
  have hs : 2*a*(F/c) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*F)).mp ha.2
    rw [← mul_div_assoc,div_le_one hc]; linarith
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (union_twenty hf hn
    (A := fun m => {X | Inside X ∧ a*(F/c^2)*OracleCount.RegularSecond.bias f (1/m) 0 +
      20*log n/a/n ≤ |slant f m X|}) fun m hm _ => (slant_tail hf hc hb hB ha.1 hs hn0 hm _).trans ?_)
  · intro X fail
    by_contra bad
    apply fail
    intro hin m hm hm'
    have v : |slant f m X| ≤ a*(F/c^2)*OracleCount.RegularSecond.bias f (1/m) 0 + 20*log n/a/n :=
      le_of_not_ge fun h => bad ⟨m,hm,hm',hin,h⟩
    have z : 20*log n/a/n ≤ H*g := by
      rw [div_le_iff₀ hn',div_le_iff₀ ha.1]
      linarith
    have p := bias_nonneg f (1/m) 0
    have q : 0 ≤ F/c^2*g := by positivity
    have q' : 0 ≤ H*(a*OracleCount.RegularSecond.bias f (1/m) 0) :=
      mul_nonneg (by linarith) (mul_nonneg ha.1.le p)
    refine v.trans ?_
    linarith
  · have : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [exp_pos (-(20*log (n:ℝ)))]

theorem cell_control (hf : UnitH1 f f') :
    Strong f fun n X => ∀ m : ℕ, 0 < m → m ≤ n^4 → ∀ j ∈ range m,
      xi f m X j ^ 2 ≤ 4*(n*pr f m j + 4*(20*log n))*(20*log n) := by
  refine ⟨2,two_pos,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have := hf.isProbability_sample n
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < 20*log n := mul_pos (by norm_num) (log_pos h1)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (union_twenty hf hn
    (A := fun m => ⋃ j ∈ range m, {X | 4*(n*pr f m j + 4*(20*log n))*(20*log n) ≤
      xi f m X j ^ 2}) fun m hm _ => (measureReal_biUnion_finset_le _ _).trans
        ((sum_le_sum fun j _ => single_cell hf hm hx (le_add_of_nonneg_left
          (mul_nonneg (Nat.cast_nonneg n) (hf.pr_nonneg _ _))) j
          (le_add_of_nonneg_right (by positivity))).trans_eq ?_))
  · intro X fail
    by_contra bad
    apply fail
    intro m hm hm' j hj
    by_contra h
    exact bad ⟨m,hm,hm',Set.mem_iUnion₂.mpr ⟨j,hj,(not_le.mp h).le⟩⟩
  · rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem entropy_control (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ Strong f fun n X =>
      |entropic f X - ∫ x in (0:ℝ)..1, f x * log (f x)| ≤ C*√(log n/n) := by
  obtain ⟨F,hF,hB⟩ := hf.bounded
  let L := |log c| + F
  have hL : 0 < L := by unfold L; positivity
  let g := fun x => if x ∈ Set.Ioc (0:ℝ) 1 then log (f x) else 0
  have hg : Measurable g := Measurable.ite measurableSet_Ioc hf.measurable.log measurable_const
  have gb (x) : |g x| ≤ L := by
    unfold g
    split
    · next h =>
      have a := log_le_log hc (hb x h)
      have b := log_le_sub_one_of_pos (hc.trans_le (hb x h))
      unfold L
      rw [abs_le]
      constructor <;> linarith [neg_le_abs (log c),abs_nonneg (log c),hB x,neg_abs_le (log c)]
    · rw [abs_zero]; exact hL.le
  have e : (∫ y, f y * g y) = ∫ x in (0:ℝ)..1, f x * log (f x) := by
    rw [hf.integral_eq (g := fun y => f y * g y) (by intro y hy; simp [hy])]
    refine intervalIntegral.integral_congr_ae (.of_forall fun x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    simp only [g,ite_eq_left hx]
  have v : (∫ y, f y * g y ^ 2) ≤ L^2 := by
    calc
      _ ≤ ∫ y, f y * L^2 := by
        refine integral_mono_of_nonneg (.of_forall fun y =>
          mul_nonneg (hf.nonneg y) (sq_nonneg _)) (hf.integrable.mul_const _)
          (.of_forall fun y => mul_le_mul_of_nonneg_left ?_ (hf.nonneg y))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (gb y) 2
      _ = _ := by rw [integral_mul_const,hf.mass_one,one_mul]
  refine ⟨L^2+20,by positivity,?_⟩
  suffices h : Strong f fun n X => Inside X →
      |entropic f X - ∫ x in (0:ℝ)..1, f x * log (f x)| ≤ (L^2+20)*√(log n/n) by
    exact h.mono hf (.of_forall fun n => (hf.ae_mem n).mono fun X hx k => k hx)
  refine ⟨2,two_pos,?_⟩
  filter_upwards [eventually_log_le 1 one_pos (show 0 < (1/(2*L))^2 by positivity),
    eventually_ge_atTop 2] with n hs hn
  have := hf.isProbability_sample n
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have lp : 0 < log (n:ℝ) := log_pos h1
  set θ := √(log n/n)
  have tp : 0 < θ := by unfold θ; positivity
  have ts : θ^2 = log n/n := sq_sqrt (by positivity)
  rw [rpow_one,rpow_one] at hs
  have t1 : 2*θ*L ≤ 1 := by
    have : θ ≤ 1/(2*L) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [ts]; exact (div_le_iff₀ hn').mpr hs
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have t := hf.sum_tail hg gb tp.le t1 n (n*((L^2+20)*θ))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (le_trans (b := 2*exp (-(20*log n))) (t.trans ?_) ?_)
  · intro X bad
    simp only [Set.mem_ofPred_eq,Classical.not_imp,not_le] at bad ⊢
    obtain ⟨hin,bad⟩ := bad
    rw [e,show (∑ i, g (X i)) = n*entropic f X by
      unfold entropic
      rw [mul_div_cancel₀ _ hn'.ne']
      exact sum_congr rfl fun i _ => by simp only [g,ite_eq_left (hin i)],← mul_sub,
      abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left bad.le hn'.le
  · gcongr
    have : (n:ℝ)*θ^2 = log n := by rw [ts]; field_simp
    have w := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (n:ℝ)*θ^2)
    rw [show θ*(n*((L^2+20)*θ)) = (n*θ^2)*(L^2+20) by ring]
    rw [this] at w ⊢
    linarith
  · rw [exp_neg,show 20*log n = log ((n:ℝ)^20) by rw [log_pow]; norm_num,
      exp_log (by positivity),← div_eq_mul_inv]
    have : (1:ℝ) ≤ n := h1.le
    gcongr
    norm_num

end OracleCount.RegularSecond.AIC.LogScore
