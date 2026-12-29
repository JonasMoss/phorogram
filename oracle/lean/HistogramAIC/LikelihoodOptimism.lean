module
public import HistogramAIC.LikelihoodExchange
import Mathlib.Tactic

/-! Pilot reference and mean correction error.
See oracle/notes/likelihood-count.md, "Pilot error and selection". -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
open GeneralPilot

variable {n : ℕ}

def tangent (x : ℝ) := (x-1/2)/density x

theorem tangent_bound {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : |tangent x| ≤ 1 := by
  unfold tangent density
  rw [abs_div,abs_of_pos (by linarith [hx.1] : 0 < 1/2+x),
    div_le_iff₀ (by linarith [hx.1]),abs_le]
  constructor <;> linarith [hx.1]

theorem tangent_mean : (∫ x, tangent x ∂linearLaw) = 0 := by
  rw [integrate_linear]
  have h : (∫ x in Ioc (0:ℝ) 1, density x * tangent x) =
      ∫ x in Ioc (0:ℝ) 1, x-1/2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    unfold tangent
    exact mul_div_cancel₀ _ (show density x ≠ 0 by unfold density; linarith [hx.1])
  rw [h,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

def S (X : Sample n) := ∑ i, tangent (X i)

theorem S_second (n : ℕ) :
    Integrable (fun X => S X ^ 2) (iid n) ∧ (∫ X, S X ^ 2 ∂iid n) ≤ n := by
  have hY : MemLp tangent 2 linearLaw := by
    refine MemLp.of_bound (by apply Measurable.aestronglyMeasurable; unfold tangent density; fun_prop) 1 ?_
    filter_upwards [support] with x hx
    exact (Real.norm_eq_abs _).trans_le (tangent_bound hx)
  have hp (i : Fin n) : MemLp (fun X : Sample n => tangent (X i)) 2 (iid n) :=
    hY.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => linearLaw) i)
  have hs : MemLp S 2 (iid n) := memLp_finsetSum _ fun i _ => hp i
  have hm : (∫ X, S X ∂iid n) = 0 := by
    unfold S
    rw [integral_finsetSum _ fun i _ => (hp i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := measurePreserving_eval (fun _ : Fin n => linearLaw) i
    rw [← tangent_mean]
    conv_rhs => rw [← hi.map_eq]
    rw [integral_map hi.measurable.aemeasurable (by rw [hi.map_eq]; exact hY.aestronglyMeasurable)]
  have hv := variance_sum_pi (μ := fun _ : Fin n => linearLaw)
    (X := fun _ => tangent) fun _ => hY
  rw [show (∑ i, fun ω : Sample n => tangent (ω i)) = S by ext; simp [S]] at hv
  change variance S (iid n) = ∑ _i : Fin n, variance tangent linearLaw at hv
  rw [variance_of_integral_eq_zero hs.aemeasurable hm,
    variance_of_integral_eq_zero hY.aemeasurable tangent_mean, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  refine ⟨hs.integrable_sq, hv.le.trans (mul_le_of_le_one_right (by positivity) ?_)⟩
  have h := integral_mono_ae hY.integrable_sq (integrable_const (1:ℝ))
    (support.mono fun x hx => by simpa using sq_le_sq.mpr ((tangent_bound hx).trans (le_abs_self 1)))
  simpa using h

def err (X : Sample n) := slope (sampleMean X) - 1
def q (X : Sample n) := pilotRatio (slope (sampleMean X))

theorem ratio {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (X : Sample n) :
    q X x = 1 + err X * tangent x ∧ 1/6 ≤ q X x ∧ |q X x-1| ≤ |err X| := by
  have hd : 0 < density x := by unfold density; linarith [hx.1]
  have h1 : -3/2 ≤ slope (sampleMean X) := le_max_left _ _
  have h2 : slope (sampleMean X) ≤ 3/2 := max_le (by norm_num) (min_le_left _ _)
  refine ⟨?_,?_,?_⟩
  · unfold q pilotRatio err tangent
    field_simp
    unfold density
    ring
  · unfold q pilotRatio
    rw [le_div_iff₀ hd]
    unfold density
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hx.1.le,
      mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hx.2),hx.2]
  rw [abs_sub_comm]
  exact linear_pilot ⟨hx.1.le,hx.2⟩ _

theorem log_lin {v e : ℝ} (h : 1/6 ≤ v) (he : |v-1| ≤ |e|) :
    |Real.log v - (v-1)| ≤ 6*e^2 ∧ |v*Real.log v - (v-1)| ≤ e^2 := by
  have hp : 0 < v := by linarith
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at h3
  have h4 := sq_le_sq.mpr he
  constructor
  · rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hp
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg e)]
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]

def ref (X : Sample n) :=
  (∑ i, Real.log (q X (X i))) - n * (∫ x, q X x * Real.log (q X x) ∂linearLaw)

theorem ref_bound [NeZero n] {X : Sample n} (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1) :
    |ref X| ≤ 8*n*err X^2 + S X^2/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h (x) (hx : x ∈ Ioc (0:ℝ) 1) :
      |Real.log (q X x) - err X*tangent x| ≤ 6*err X^2 ∧
      |q X x * Real.log (q X x) - err X*tangent x| ≤ err X^2 := by
    obtain ⟨he,hp,hu⟩ := ratio hx X
    simpa only [show q X x - 1 = err X*tangent x by linarith] using log_lin hp hu
  have hs := Finset.abs_sum_le_sum_abs (fun i => Real.log (q X (X i))-err X*tangent (X i))
    Finset.univ
  have ht := hs.trans (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (h _ (hx i)).1))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hi : Integrable tangent linearLaw := by
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold tangent density; fun_prop)
    filter_upwards [support] with x hx
    exact (Real.norm_eq_abs _).trans_le (tangent_bound hx)
  let f := fun x => q X x * Real.log (q X x) - err X*tangent x
  have hf : Integrable f linearLaw := by
    refine (integrable_const (err X^2)).mono' (by unfold f q pilotRatio tangent density; fun_prop) ?_
    filter_upwards [support] with x hx
    exact (Real.norm_eq_abs _).trans_le (h x hx).2
  have hb : |∫ x, f x ∂linearLaw| ≤ err X^2 := by
    apply abs_integral_le_integral_abs.trans
    simpa using integral_mono_ae hf.abs (integrable_const (err X^2))
      (support.mono fun x hx => (h x hx).2)
  have he : (∫ x, q X x * Real.log (q X x) ∂linearLaw) = ∫ x, f x ∂linearLaw := by
    have H := integral_add hf (hi.const_mul (err X))
    simp only [f,sub_add_cancel,integral_const_mul,tangent_mean,mul_zero,add_zero] at H
    exact H
  have hu : |err X*S X| ≤ n*err X^2 + S X^2/n := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ hn <;>
      simp only [mul_neg,mul_add,mul_div_cancel₀ _ hn.ne'] <;>
      nlinarith [sq_nonneg ((n:ℝ)*err X + S X),sq_nonneg ((n:ℝ)*err X - S X)]
  unfold ref
  rw [he,abs_le]
  rw [abs_le] at ht hb hu
  unfold S at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hn.le,mul_le_mul_of_nonneg_left hb.2 hn.le]


variable [NeZero n]

/-- j indexes k = j+1 bins, as in the exact search. -/
abbrev fitAt (n : ℕ) [NeZero n] (j : ℕ) : Rule n := entry (reduced n) j
def train (j : ℕ) (X : Sample n) := ∑ i, logRatio (fitAt n j) (X,X i)
def gap (j : ℕ) (X : Sample n) := train j X + n*loss (fitAt n j) X
def missing (n : ℕ) [NeZero n] (j : ℕ) := {X : Sample n | Valid (mle n j X) X}ᶜ
def estimate (j : ℕ) (X : Sample n) :=
  (missing n j)ᶜ.indicator (fun Y => train j Y + n*score (fitAt n j) Y - ref Y) X
def perfect (n : ℕ) [NeZero n] (j : ℕ) := ∫ X, gap j X ∂iid n
def meanEstimate (n : ℕ) [NeZero n] (j : ℕ) := ∫ X, estimate j X ∂iid n
def riskAt (n : ℕ) [NeZero n] (j : ℕ) := ∫ X, (n:ℝ)*loss (fitAt n j) X ∂iid n
def H (n : ℕ) := 2 + Real.log n

omit [NeZero n] in
theorem meas_ref : Measurable (ref (n:=n)) := by
  have hm : Measurable fun z : Sample n × ℝ => q z.1 z.2 := by
    unfold q pilotRatio slope sampleMean density; fun_prop
  have h := (hm.mul hm.log).stronglyMeasurable.integral_prod_right' (ν:=linearLaw)
  exact (Finset.measurable_fun_sum _ (fun i _ =>
    hm.log.comp (measurable_id.prodMk (measurable_pi_apply i)))).sub
      (measurable_const.mul h.measurable)

theorem meas_train (j : ℕ) : Measurable (train (n:=n) j) :=
  Finset.measurable_fun_sum _ fun i _ => (meas_log (reduced n) j).comp
    (measurable_id.prodMk (measurable_pi_apply i))

theorem meas_estimate (j : ℕ) : Measurable (estimate (n:=n) j) :=
  (((meas_train j).add (measurable_const.mul (meas_score (reduced n) j))).sub
    meas_ref).indicator (meas_available n j).compl.compl

theorem train_bound (j : ℕ) {X : Sample n} (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1) :
    |train j X| ≤ n*H n := by
  unfold train
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => |logRatio (fitAt n j) (X,X i)|)
      (H n) (fun i _ => ((fitAt n j X).bins.log_bounds (hx i)).2)

theorem train_int (j : ℕ) : Integrable (train j) (iid n) := by
  refine (integrable_const ((n:ℝ)*H n)).mono' (meas_train j).aestronglyMeasurable ?_
  filter_upwards [linearLaw_pi_interior n] with X hx
  rw [Real.norm_eq_abs]
  exact train_bound j (fun i => Ioo_subset_Ioc_self (hx i))

theorem gap_int (j : ℕ) : Integrable (gap j) (iid n) :=
  (train_int j).add ((loss_int (fitAt n j) (meas_log _ _)).const_mul _)

theorem perfect_eq (j : ℕ) :
    perfect n j = (∫ X, train j X ∂iid n) + riskAt n j :=
  integral_add (train_int j) ((loss_int (fitAt n j) (meas_log _ _)).const_mul _)

def envelope (j : ℕ) (ε : ℝ) (X : Sample n) :=
  29*((j+1:ℕ):ℝ) + ε*(n*loss (fitAt n j) X) +
    ((2*H n/ε+8)*n)*err X^2 + S X^2/n + (2*n*H n)*(missing n j).indicator 1 X

theorem dominates {j : ℕ} (hj : j+1 ≤ n) (hl : 1 ≤ Real.log n) {ε : ℝ} (he : 0 < ε)
    {X : Sample n} (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1) :
    |estimate j X - gap j X| ≤ envelope j ε X := by
  let a := fitAt n j X
  let g := a.bins.fit (slope (sampleMean X))
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh : 2 ≤ H n := by unfold H; linarith
  have h0 : 0 ≤ loss (fitAt n j) X := a.bins.kl_pos _
  have hu : 0 ≤ H n := by linarith
  have hp : 0 ≤ ((2*H n/ε+8)*n)*err X^2 := by positivity
  have hs : 0 ≤ S X^2/n := by positivity
  unfold estimate gap envelope
  by_cases h : X ∈ missing n j
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),indicator_of_mem h,Pi.one_apply]
    have hb : loss (fitAt n j) X ≤ H n := by
      change -(∫ x, Real.log (g.v x) ∂linearLaw) ≤ H n
      apply (neg_le_abs _).trans
      apply abs_integral_le_integral_abs.trans
      simpa using integral_mono_ae g.logInt.abs (integrable_const (H n))
        (support.mono fun x hx => (a.bins.log_bounds hx).2)
    rw [abs_le]
    obtain ⟨h1,h2⟩ := abs_le.mp (train_bound j hx)
    constructor <;> linarith [mul_le_mul_of_nonneg_left hb hn.le,mul_nonneg hn.le h0,
      mul_nonneg he.le (mul_nonneg hn.le h0),Nat.cast_nonneg (α:=ℝ) (j+1)]
  rw [indicator_of_mem (mem_compl h),indicator_of_notMem h,mul_zero,add_zero]
  have hv : Valid (mle n j X) X := not_not.mp h
  have ha : a.price = reduced n (j+1) := (entry_exact _ hv).2.1
  have hm := pilot_error hh he g.lower (pilot_bound (slope (sampleMean X)))
    g.integrable g.normalized g.logInt g.pilotInt
  rw [sq_abs] at hm
  have hm : |-g.kl - g.pilotLog| ≤ ε*g.kl + 2*H n*err X^2/ε := by
    simpa only [Fit.kl,Fit.pilotLog,err,neg_neg] using hm
  have hpr := (reduced_bounds hl (Nat.succ_pos j) hj).1
  have hnn := mul_nonneg hn.le (reduced_nonneg n (j+1))
  have hr := ref_bound hx
  rw [abs_le] at hm hr
  change |train j X + n*(-g.pilotLog+a.price) - ref X - (train j X + n*g.kl)| ≤
    29*((j+1:ℕ):ℝ) + ε*(n*g.kl) + ((2*H n/ε+8)*n)*err X^2 + S X^2/n
  rw [ha,abs_le]
  change (n:ℝ)*reduced n (j+1) ≤ 29*((j+1:ℕ):ℝ) at hpr
  simp only [div_eq_mul_inv] at hm hr ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hm.1 hn.le,
    mul_le_mul_of_nonneg_left hm.2 hn.le]


theorem mean_error {j : ℕ} (hj : j+1 ≤ n) (hl : 1 ≤ Real.log n) {ε : ℝ} (he : 0 < ε) :
    |meanEstimate n j - perfect n j| ≤ 29*((j+1:ℕ):ℝ) + ε*riskAt n j +
      (2*H n/ε+8)*11 + 1 + (2*n*H n)*(iid n).real (missing n j) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hi : Integrable (fun X => err X ^ 2) (iid n) := by
    apply ((mean_square (NeZero.pos n)).1.const_mul 144).mono'
      (by unfold err slope sampleMean; fun_prop)
    filter_upwards with X
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact slope_sq _
  have hp := (loss_int (fitAt n j) (meas_log _ _)).const_mul (n:ℝ)
  have ha := (integrable_const (29*((j+1:ℕ):ℝ))).add (hp.const_mul ε)
  have hb := hi.const_mul ((2*H n/ε+8)*n)
  have hc := (S_second n).1.div_const (n:ℝ)
  have hd := ((integrable_const (μ:=iid n) (1:ℝ)).indicator
    (meas_available n j).compl).const_mul (2*n*H n)
  have hh : ∀ᵐ X ∂iid n, |estimate j X - gap j X| ≤ envelope j ε X := by
    filter_upwards [linearLaw_pi_interior n] with X hx
    exact dominates hj hl he (fun i => Ioo_subset_Ioc_self (hx i))
  have henv : Integrable (envelope j ε) (iid n) := ((ha.add hb).add hc).add hd
  have hi' : Integrable (fun X => estimate j X - gap j X) (iid n) := by
    refine henv.mono' ((meas_estimate j).aestronglyMeasurable.sub
      (gap_int j).aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs] using hh
  have hg : Integrable (estimate j) (iid n) := by
    simpa only [Pi.add_def,sub_add_cancel] using hi'.add (gap_int j)
  unfold meanEstimate perfect
  rw [← integral_sub hg (gap_int j)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi'.abs henv hh).trans ?_)
  have hu0 := integral_add' ((ha.add hb).add hc) hd
  refine le_trans hu0.le ?_
  rw [integral_add' (ha.add hb) hc,integral_add' ha hb,
    integral_add' (integrable_const _) (hp.const_mul ε)]
  rw [integral_const,probReal_univ,one_smul,
    integral_const_mul ε,integral_const_mul ((2*H n/ε+8)*n),integral_div,integral_const_mul (2*n*H n),
    ← Pi.one_def,integral_indicator_one (meas_available n j).compl]
  have h1 : (∫ X, err X^2 ∂iid n) ≤ 11/(n:ℝ) := iid_slope_mse (NeZero.pos n)
  have h2 := (div_le_iff₀ hn).mpr (show (∫ X, S X^2 ∂iid n) ≤ 1*n by
    simpa using (S_second n).2)
  have hu : 0 ≤ 2*H n/ε+8 := by unfold H; positivity
  unfold riskAt missing
  rw [le_div_iff₀ hn] at h1
  linarith [mul_le_mul_of_nonneg_left h1 hu]


open Trade

theorem cut_path {m : ℕ} {X : Sample n} (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1)
    {s : Finset (Fin m)} {L R : Fin m → ℝ}
    (h : ∀ i ∈ s, Blocks.Isolated X 1 (L i) (R i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Ioc (L i) (R i)) (Ioc (L j) (R j)))
    {x : ℝ} (hx0 : 0 ≤ x) (hs : x = 0 ∨ ∃ i, X i = x)
    (hw : 1/(n:ℝ) ≤ 1-x) (ho : ∃ i, x < X i)
    (hl : ∀ i ∈ s, x+1/n ≤ L i)
    {j : ℕ} (hj : j ≤ s.card) :
    ∃ t d, Path X (fun _ _ => 0) x 1 (j+1) t d := by
  induction j generalizing x s with
  | zero =>
    obtain ⟨i,hi⟩ := ho
    exact ⟨_,_,single _ ⟨hx0,le_rfl,hs,Or.inl rfl,hw,i,hi,(hx i).2⟩⟩
  | succ j ih =>
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s L (Finset.card_pos.mp (by omega))
    obtain ⟨hab,hw',⟨p,hp⟩,⟨q,hq⟩,_⟩ := h i hi
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    have hp' : L i ≤ 1 := hp ▸ (hx p).2
    have hq' : R i ≤ 1 := hq ▸ (hx q).2
    have hh : 0 < 1/(n:ℝ) := by positivity
    have he : Edge X x (L i) := ⟨hx0,hp',hs,Or.inr ⟨p,hp⟩,by linarith [hl i hi],
      p,by rw [hp]; linarith [hl i hi],hp.le⟩
    have hlo (u) (hu : u ∈ s.erase i) : L i + 1/n ≤ L u := by
      obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
      have hm := hmin u hu
      have hb : R i ≤ L u := by
        by_contra! hbad
        have ht := (h u hu).1
        exact Set.disjoint_left.mp (hd i hi u hu hne.symm)
          (show min (R i) (R u) ∈ Ioc (L i) (R i) from
            ⟨lt_min hab (hm.trans_lt ht),min_le_left _ _⟩)
          ⟨lt_min hbad ht,min_le_right _ _⟩
      linarith
    have sub := Finset.erase_subset i s
    obtain ⟨_,_,z⟩ := ih (s:=s.erase i) (fun u hu => h u (sub hu))
      (fun u hu v hv => hd u (sub hu) v (sub hv)) (hx0.trans he.lt.le)
      (Or.inr ⟨p,hp⟩) (by linarith) ⟨q,by linarith⟩ hlo
      (by rw [Finset.card_erase_of_mem hi]; omega)
    exact ⟨_,_,.cons he z⟩

theorem available {X : Sample n} (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1)
    {ρ : ℝ} (hm : Blocks.Many X 1 ρ) {j : ℕ} (hj : (j:ℝ) ≤ ρ*n) :
    Valid (mle n j X) X := by
  classical
  obtain ⟨m,s,I,hs,hd,hi⟩ := hm
  choose! L R he hsub using hi
  have dis (i) (h : i ∈ s) (u) (g : u ∈ s) (hne : i ≠ u) :=
    (hd hne).mono (hsub i h) (hsub u g)
  have hl (i) (h : i ∈ s) : 0+1/(n:ℝ) ≤ L i := by
    obtain ⟨hab,_,_,_,⟨p,hp⟩,_,hu⟩ := he i h
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    rcases hu p with h|h|h|h <;> linarith [(hx p).1,(show 0 < 1/(n:ℝ) by positivity)]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨_,_,p⟩ := cut_path hx he dis le_rfl (Or.inl rfl)
    (by simpa using div_le_one_of_le₀ hn (by positivity)) ⟨0,(hx 0).1⟩ hl
    (j:=j) (by exact_mod_cast hj.trans hs)
  obtain ⟨_,hc,_⟩ := realise hx p
  exact (exact_mle hc).1

theorem missing_rate :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ j : ℕ, (j:ℝ) ≤ ρ*n → (iid n).real (missing n j) ≤ C/n := by
  obtain ⟨ρ,C,hr,hC,h⟩ := Blocks.block_count (by norm_num : (0:ℝ)<1)
  refine ⟨ρ,C,hr,hC,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with m hm
  obtain ⟨B,_,hb,hx⟩ := hm
  intro n j hj
  refine le_trans (b:=(iid n).real B) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hb
  filter_upwards [linearLaw_pi_interior n] with X hi
  intro hX
  by_contra h'
  exact hX (available (fun i => Ioo_subset_Ioc_self (hi i)) (hx X h') hj)


/-- The true-density centring in gap has exactly zero expectation,
including the samples on which entry falls back to one bin. -/
theorem perfect_raw (j : ℕ) :
    perfect n j = ∫ X, ((∑ i, Real.log ((fitAt n j X).bins.hist (X i))) -
      n * ∫ x, Real.log ((fitAt n j X).bins.hist x) ∂linearLaw) ∂iid n := by
  let f := fun x => Real.log (density x)
  have hi : Integrable f linearLaw := by
    refine (integrable_const (2:ℝ)).mono'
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
  let Y := fun X : Sample n => ∑ i, f (X i)
  have hpi (i : Fin n) : Integrable (fun X : Sample n => f (X i)) (iid n) :=
    (measurePreserving_eval (fun _ : Fin n => linearLaw) i).integrable_comp_of_integrable hi
  have hy : Integrable Y (iid n) := integrable_finsetSum _ (fun i _ => hpi i)
  have he : (∫ X, Y X ∂iid n) = n * ∫ x, f x ∂linearLaw := by
    unfold Y
    rw [integral_finsetSum _ fun i _ => hpi i]
    have h (i : Fin n) : (∫ X, f (X i) ∂iid n) = ∫ x, f x ∂linearLaw := by
      have hp := measurePreserving_eval (fun _ : Fin n => linearLaw) i
      conv_rhs => rw [← hp.map_eq]
      rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)]
    simp_rw [h]
    simp
  have hz : perfect n j = ∫ X, gap j X + Y X - n * (∫ x, f x ∂linearLaw) ∂iid n := by
    rw [integral_sub (show Integrable (fun X => gap j X + Y X) (iid n) from (gap_int j).add hy) (integrable_const _),integral_add (gap_int j) hy,
      integral_const,probReal_univ,one_smul,he,add_sub_cancel_right]
    rfl
  rw [hz]
  apply integral_congr_ae
  filter_upwards [linearLaw_pi_interior n] with X hx
  let a := (fitAt n j X).bins
  have h (x) (hx : x ∈ Ioc (0:ℝ) 1) :
      Real.log (a.hist x) = Real.log (a.ratio x) + f x := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
    have hp : 0 < a.hist x := lt_of_lt_of_le (by positivity) (a.bounds hx).1
    have hd : 0 < density x := by unfold density; linarith [hx.1]
    unfold Occupied.ratio f
    rw [Real.log_div hp.ne' hd.ne',sub_add_cancel]
  have h1 : (∫ x, Real.log (a.hist x) ∂linearLaw) =
      (∫ x, Real.log (a.ratio x) ∂linearLaw) + ∫ x, f x ∂linearLaw := by
    rw [← integral_add (show Integrable (fun x => Real.log (a.ratio x)) linearLaw from
      (a.fit 1).logInt) hi]
    exact integral_congr_ae (support.mono h)
  have h2 : (∑ i, Real.log (a.hist (X i))) = train j X + Y X := by
    unfold train Y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h _ (Ioo_subset_Ioc_self (hx i)))
  rw [h1,h2]
  change train j X + n*(-(∫ x, Real.log (a.ratio x) ∂linearLaw)) + Y X - _ = _
  ring

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
