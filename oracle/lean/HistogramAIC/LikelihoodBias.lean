module
public import HistogramAIC.LikelihoodGrid
import Mathlib.Tactic

/-! Population bias and the training benchmark for the exact grid.
See oracle/notes/likelihood-count.md, "A lower bound on perfect optimism". -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Grid

variable {n j : ℕ} {L R : Fin (j+1) → ℝ} {l r : ℝ}

def entropy (x : ℝ) := density x * Real.log (density x) - density x
def bias (L R : Fin (j+1) → ℝ) := (∫ x in Ioc (0:ℝ) 1, entropy x) - score L R

theorem split_integral (h : Ok L R) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 1) volume) :
    ∑ i, (∫ x in Ioc (L i) (R i), f x) = ∫ x in Ioc (0:ℝ) 1, f x := by
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf.mono_set (Ioc_subset_Ioc ha hb))
  let F := fun t => ∫ x in (0:ℝ)..t, f x
  have he (i) : (∫ x in Ioc (L i) (R i), f x) = F (R i)-F (L i) := by
    rw [← intervalIntegral.integral_of_le (h.ord i),eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hi _ _ le_rfl (h.lo i) ((h.ord i).trans (h.hi i)))
      (hi _ _ (h.lo i) (h.ord i) (h.hi i))
  simp_rw [he]
  rw [h.tel]
  simp [F,intervalIntegral.integral_of_le zero_le_one]

theorem entropy_int : IntegrableOn entropy (Ioc 0 1) volume := by
  have hc : Continuous density := by unfold density; fun_prop
  have h : ContinuousOn entropy (Icc 0 1) :=
    (hc.continuousOn.mul (hc.continuousOn.log (fun x hx => by
      unfold density; linarith [hx.1]))).sub hc.continuousOn
  exact (h.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem integral_trial (h : l ≤ r) (g : ℝ) :
    (∫ x in Ioc l r, density x * Real.log g - g) = trial l r g := by
  have hi : IntegrableOn density (Ioc l r) volume :=
    (Continuous.integrableOn_Icc (by unfold density; fun_prop)).mono_set Ioc_subset_Icc_self
  rw [integral_sub (hi.mul_const _) (integrableOn_const (C:=g)),integral_mul_const,
    setIntegral_const,Real.volume_real_Ioc_of_le h,smul_eq_mul,
    ← intervalIntegral.integral_of_le h]
  unfold density trial avg
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

theorem integral_diff (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) (g : ℝ) :
    (∫ x in Ioc l r, entropy x - (density x * Real.log g - g)) =
      (∫ x in Ioc l r, entropy x) - trial l r g := by
  have hi : IntegrableOn (fun x => density x * Real.log g - g) (Ioc l r) volume :=
    (Continuous.integrableOn_Icc (by unfold density; fun_prop)).mono_set Ioc_subset_Icc_self
  rw [integral_sub (entropy_int.mono_set (Ioc_subset_Ioc hl hr)) hi,integral_trial h]

theorem cell_upper (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) :
    (∫ x in Ioc l r, entropy x) - best l r ≤ 2*(r-l)^3 := by
  let g := avg l r
  have hg : 1/2 ≤ g := by unfold g avg; linarith
  have hp : 0 < g := by linarith
  have hi : IntegrableOn (fun x => density x * Real.log g - g) (Ioc l r) volume :=
    (Continuous.integrableOn_Icc (by unfold density; fun_prop)).mono_set Ioc_subset_Icc_self
  have hf : IntegrableOn (fun x => entropy x - (density x * Real.log g - g)) (Ioc l r) volume :=
    (entropy_int.mono_set (Ioc_subset_Ioc hl hr)).sub hi
  have hb := setIntegral_mono_on hf (integrableOn_const (C:=2*(r-l)^2)) measurableSet_Ioc
    (fun x hx => by
      have hx' : 0 < density x := by unfold density; linarith [hx.1]
      have hh := pooling_cost hx' hg
      rw [Real.log_div hx'.ne' hp.ne'] at hh
      have hs : (density x-g)^2 ≤ (r-l)^2 := by
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
        unfold g avg density
        constructor <;> linarith [hx.1,hx.2]
      unfold entropy
      linarith)
  rw [integral_diff hl h hr,setIntegral_const,Real.volume_real_Ioc_of_le h,smul_eq_mul] at hb
  change _ - trial l r g ≤ _
  linarith

theorem Optimal.bias_upper (h : Optimal L R) : bias L R ≤ 2/((j+1:ℕ):ℝ)^2 := by
  let U := fun i : Fin (j+1) => (i.val:ℝ)/(j+1)
  let V := fun i : Fin (j+1) => (i.val+1:ℝ)/(j+1)
  have hu : Ok U V := uniform j
  have hw (i) : V i-U i = 1/((j+1:ℕ):ℝ) := by unfold V U; push_cast; ring
  unfold bias
  refine (sub_le_sub_left (h.max hu) _).trans ?_
  rw [← split_integral hu entropy_int,score,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (2*(1/((j+1:ℕ):ℝ))^3) (fun i _ => ?_)).trans ?_
  · rw [← hw i]
    exact cell_upper (hu.lo i) (hu.ord i) (hu.hi i)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem Ok.minus_one (h : Ok L R) : -1 ≤ score L R := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => improves (h.lo i) (h.ord i) zero_lt_one)
  simp only [trial,Real.log_one,mul_zero,zero_sub,mul_neg,mul_one,
    Finset.sum_neg_distrib,h.widths] at hh
  exact hh

theorem occupied_bound {a : Occupied n (j+1)} (h : Ok a.left a.right) (s : ℝ) :
    bias a.left a.right ≤ (a.fit s).kl := by
  have he (i) : (∫ x in Ioc (a.left i) (a.right i), entropy x) -
      best (a.left i) (a.right i) ≤ ∫ x in Ioc (a.left i) (a.right i), a.dev x := by
    have hg : 0 < a.height i := by
      have hn := a.pos
      have hc := a.nonempty i
      have hw := sub_pos.mpr (a.wide i)
      unfold Occupied.height
      positivity
    refine (sub_le_sub_left (improves (h.lo i) (h.ord i) hg) _).trans ?_
    rw [← integral_diff (h.lo i) (h.ord i) (h.hi i)]
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hx' : x ∈ Ioc (0:ℝ) 1 := Ioc_subset_Ioc (h.lo i) (h.hi i) hx
    have hp : 0 < density x := by unfold density; linarith [hx'.1]
    unfold entropy Occupied.dev Occupied.ratio
    rw [a.hist_eq hx' hx,Real.log_div hg.ne' hp.ne']
    field_simp
    ring
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  rw [Finset.sum_sub_distrib,split_integral h entropy_int,
    split_integral h a.dev_int] at hh
  rw [← a.dev_eq s]
  exact hh


open GeneralPilot

theorem Optimal.risk_lower (h : Optimal L R) (n : ℕ) [NeZero n] :
    n*bias L R ≤ riskAt n j := by
  have hh (X : Sample n) : bias L R ≤ loss (fitAt n j) X := by
    unfold loss fitAt entry
    by_cases hv : Valid (mle n j X) X
    · rw [dite_eq_left hv]
      let a := bins hv
      have ha : Ok a.left a.right := by
        refine ⟨rfl,?_,?_,a.lo,fun i => (a.wide i).le,a.hi⟩
        · change right (mle n j X) X (Fin.last j) = _
          simp [right]
        intro i
        change left (mle n j X) X i.succ = right (mle n j X) X i.castSucc
        simp [left,right]
      exact (sub_le_sub_left (h.max ha) _).trans (occupied_bound ha _)
    rw [dite_eq_right hv]
    have ha : Ok (j:=0) (oneBin n).left (oneBin n).right :=
      ⟨rfl,rfl,fun i => i.elim0,fun _ => le_rfl,fun _ => zero_le_one,fun _ => le_rfl⟩
    have he : score (j:=0) (oneBin n).left (oneBin n).right = -1 := by
      norm_num [score,oneBin,best,trial,avg]
    exact (sub_le_sub_left (he.le.trans h.minus_one) _).trans (occupied_bound ha _)
  have hi := (loss_int (fitAt n j) (meas_log _ _)).const_mul (n:ℝ)
  have hb := integral_mono (integrable_const ((n:ℝ)*bias L R)) hi
    (fun X => mul_le_mul_of_nonneg_left (hh X) (Nat.cast_nonneg _))
  unfold riskAt
  simpa only [integral_const,probReal_univ,one_smul] using hb

def base (L R : Fin (j+1) → ℝ) (X : Sample n) :=
  (∑ i, Trade.trial X (L i) (R i) (height L R i)) -
    ∑ i, (Real.log (density (X i))-1)

theorem trial_mean (n : ℕ) (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) (g : ℝ) :
    Integrable (fun X => Trade.trial X l r g) (iid n) ∧
    (∫ X, Trade.trial X l r g ∂iid n) = n*trial l r g := by
  obtain ⟨hm,he,_⟩ := count_moments (l:=l) (r:=r) n
  have hi := hm.integrable (by norm_num)
  have hu := hi.add (integrable_const ((n:ℝ)*linearLaw.real (Ioc l r)))
  have hh := integral_add hi (integrable_const ((n:ℝ)*linearLaw.real (Ioc l r)))
  rw [he,integral_const,probReal_univ,one_smul,zero_add,affine_mass hl h hr] at hh
  simp only [Pi.add_def,sub_add_cancel] at hu hh
  unfold Trade.trial
  refine ⟨(hu.mul_const _).sub (integrable_const _),?_⟩
  rw [integral_sub (hu.mul_const _) (integrable_const _),integral_mul_const,
    integral_const,probReal_univ,one_smul,hh]
  unfold trial avg density
  ring

theorem truth_mean (n : ℕ) :
    Integrable (fun X : Sample n => ∑ i, (Real.log (density (X i))-1)) (iid n) ∧
    (∫ X, ∑ i, (Real.log (density (X i))-1) ∂iid n) =
      n*(∫ x in Ioc (0:ℝ) 1, entropy x) := by
  let f := fun x => Real.log (density x)-1
  have hi : Integrable f linearLaw := by
    refine (integrable_const (3:ℝ)).mono'
      (by apply Measurable.aestronglyMeasurable; unfold f density; fun_prop) ?_
    filter_upwards [support] with x hx
    have hp : 0 < density x := by unfold density; linarith [hx.1]
    have ha := Real.log_le_sub_one_of_pos hp
    have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    have hc : (density x)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      unfold density; linarith [hx.1]
    rw [Real.log_inv] at hb
    rw [Real.norm_eq_abs,abs_le]
    unfold f density at *
    constructor <;> linarith [hx.2]
  have hp (i : Fin n) := measurePreserving_eval (fun _ : Fin n => linearLaw) i
  have hpi (i : Fin n) : Integrable (fun X : Sample n => f (X i)) (iid n) :=
    (hp i).integrable_comp_of_integrable hi
  have he (i : Fin n) : (∫ X, f (X i) ∂iid n) = ∫ x, f x ∂linearLaw := by
    conv_rhs => rw [← (hp i).map_eq]
    rw [integral_map (hp i).measurable.aemeasurable
      (by rw [(hp i).map_eq]; exact hi.aestronglyMeasurable)]
  refine ⟨integrable_finsetSum _ (fun i _ => hpi i),?_⟩
  change (∫ X, ∑ i, f (X i) ∂iid n) = _
  rw [integral_finsetSum _ fun i _ => hpi i]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,integrate_linear]
  simp [f,entropy,mul_sub]

theorem Ok.base_mean (h : Ok L R) (n : ℕ) :
    Integrable (base L R) (iid n) ∧
    (∫ X, base L R X ∂iid n) = -(n*bias L R) := by
  have hi (i) := trial_mean n (h.lo i) (h.ord i) (h.hi i) (height L R i)
  have hs := integrable_finsetSum Finset.univ (fun i _ => (hi i).1)
  unfold base
  refine ⟨hs.sub (truth_mean n).1,?_⟩
  rw [integral_sub hs (truth_mean n).1,(truth_mean n).2,integral_finsetSum _ (fun i _ => (hi i).1)]
  have he (i) : (∫ X, Trade.trial X (L i) (R i) (height L R i) ∂iid n) =
      n*best (L i) (R i) := (hi i).2
  simp_rw [he]
  rw [← Finset.mul_sum]
  unfold bias score
  ring


theorem root_cube (n : ℕ) : root n ^ 3 = n := by
  unfold root
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  norm_num

theorem factor_cube (n : ℕ) : factor n ^ 3 = 2/3*Real.log n := by
  unfold factor
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  norm_num

theorem Optimal.scaled_bias (h : Optimal L R) {c : ℝ} (hc : 0 < c)
    (hl : c*scale n ≤ ((j+1:ℕ):ℝ)) (hf : 1 ≤ factor n) :
    n*bias L R ≤ (2/c^3)*H n*(j+1:ℕ) := by
  let k := ((j+1:ℕ):ℝ)
  have hk : 0 < k := by unfold k; positivity
  unfold scale at hl
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < factor n)] at hl
  have hh := pow_le_pow_left₀ (show 0 ≤ c*root n by unfold root; positivity) hl 3
  rw [mul_pow,root_cube,mul_pow,factor_cube] at hh
  have hu : c^3*n ≤ k^3*H n := by
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold H; linarith [Real.log_natCast_nonneg n]
  refine (mul_le_mul_of_nonneg_left h.bias_upper (Nat.cast_nonneg n)).trans ?_
  change (n:ℝ)*(2/k^2) ≤ 2/c^3*H n*k
  field_simp
  linarith

def step (n : ℕ) := 1/(128*root n)

theorem step_size {n : ℕ} (hn : 16 ≤ root n) :
    0 < step n ∧ step n ≤ 1/4 ∧ 2 ≤ n*step n ∧ n*step n^3 ≤ 1/2097152 ∧
    1/16*root n ≤ Real.sqrt (n*step n/2) := by
  have hp : 0 < root n := by linarith
  unfold step
  rw [← root_cube n]
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]; linarith
  · field_simp; nlinarith
  · exact le_of_eq (by field_simp; ring)
  · apply Real.le_sqrt_of_sq_le
    exact le_of_eq (by field_simp; ring)

theorem window {c M : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 16 ≤ root n ∧ 1 ≤ factor n ∧
      ∀ j : ℕ, c*scale n ≤ ((j+1:ℕ):ℝ) → ((j+1:ℕ):ℝ) ≤ M*scale n →
        6 ≤ j+1 ∧ 6*step n ≤ 1/(3*((j+1:ℕ):ℝ)) := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 16, scales.2.1.eventually_ge_atTop 1,
    scales.2.1.eventually_ge_atTop M, small_logs.eventually
      (gt_mem_nhds (show 0 < c/6 by positivity))] with n hn hf hM hs
  refine ⟨hn,hf,?_⟩
  intro j hl hu
  have hp : 0 < root n := by linarith
  have hq : 0 < factor n := by linarith
  have hh : 1 ≤ H n := by unfold H; linarith [Real.log_natCast_nonneg n]
  have h1 : factor n ≤ H n^2 := by
    have h2 : factor n ≤ factor n^3 := by
      simpa using pow_le_pow_right₀ hf (by decide : 1 ≤ 3)
    rw [factor_cube] at h2
    have h3 : H n ≤ H n^2 := by nlinarith
    apply le_trans _ h3
    unfold H; linarith [Real.log_natCast_nonneg n]
  unfold scale at hu hl
  rw [← mul_div_assoc,div_le_iff₀ hq] at hl
  rw [div_lt_div_iff₀ hp (by norm_num)] at hs
  have h4 : ((j+1:ℕ):ℝ) ≤ root n := by
    rw [← mul_div_assoc] at hu
    exact hu.trans ((div_le_iff₀ hq).mpr (by nlinarith))
  constructor
  · suffices (6:ℝ) ≤ (j+1:ℕ) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hq
    linarith
  unfold step
  field_simp
  linarith

def moves (L R : Fin (j+1) → ℝ) (X : Sample n) :=
  ∑ i : Fin j, benefit (R i.castSucc) (step n) (gamma L R i) (jump L R i) X

/-- The only remaining comparison concerns realising the moved trial
with observed cuts, in expectation and at the same count. -/
def Snap : Prop :=
  ∀ᶠ m : ℕ in atTop, let n := m+1
  ∀ (j : ℕ) (L R : Fin (j+1) → ℝ), Ok L R → (∀ i, 6*step n ≤ R i-L i) →
    (∫ X, base L R X + moves L R X ∂iid n) - (1/3)*(1/16)*root n/2048 ≤
      ∫ X, train j X ∂iid n

theorem comparison {c M : ℝ} (hc : 0 < c) (hs : Snap) : GridComparison c M := by
  refine ⟨1/3,1/16,2/c^3,by norm_num,by norm_num,by positivity,?_⟩
  filter_upwards [hs,(tendsto_add_atTop_nat 1).eventually (window (M:=M) hc)] with m h hw
  intro n j hl hu
  obtain ⟨hn,hf,hw⟩ := hw
  obtain ⟨hj,hd⟩ := hw j hl hu
  obtain ⟨L,R,ho⟩ := exists_optimal j
  have gap (i) : 6*step n ≤ R i-L i := hd.trans (ho.bounds i).1
  obtain ⟨hp,hq,ht,hy,hz⟩ := step_size hn
  refine ⟨n*bias L R,step n,(fun i => R i.castSucc),gamma L R,jump L R,
    ho.scaled_bias hc hl hf,ho.risk_lower n,hp,hq,ht,hy,hz,ho.total_gamma hj,?_,?_⟩
  · intro i
    exact ⟨by linarith [gap i.castSucc,ho.lo i.castSucc],
      by linarith [gap i.succ,ho.adj i,ho.hi i.succ],ho.increasing i⟩
  have he := h j L R ho.toOk gap
  have hi : Integrable (moves L R) (iid n) := integrable_finsetSum _ fun i _ =>
    benefit_int _ _ _ _ _
  rw [integral_add (ho.base_mean n).1 hi,(ho.base_mean n).2] at he
  unfold moves at he
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Grid
