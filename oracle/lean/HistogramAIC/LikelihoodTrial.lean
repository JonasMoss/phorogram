module
public import HistogramAIC.LikelihoodRandom
import Mathlib.Tactic

/-! Avoiding a loss scan by comparing training gain to population grids.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
namespace Grid
variable {n j : ℕ} {L R : Fin (j+1) → ℝ}

def obs (L R : Fin (j+1) → ℝ) (x : ℝ) :=
  (∑ i, (Ioc (L i) (R i)).indicator (fun _ => Real.log (height L R i)) x) -
    Real.log (density x)

theorem Optimal.obs_bound (h : Optimal L R) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    |obs L R x| ≤ 6/((j+1:ℕ):ℝ) := by
  let w (i) := (Ioc (L i) (R i)).indicator (1 : ℝ → ℝ) x
  have hw : ∑ i, w i = 1 := by
    have hh (i) : w i = (if x ≤ R i then (1:ℝ) else 0) - (if x ≤ L i then 1 else 0) := by
      have := h.ord i
      simp [w,Set.indicator]; split_ifs <;> grind
    simp_rw [hh]
    rw [h.tel (fun t => if x ≤ t then 1 else 0)]
    simp [hx.2,not_le.mpr hx.1]
  unfold obs
  rw [← one_mul (Real.log (density x)),← hw,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← one_mul (6/((j+1:ℕ):ℝ)),← hw,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x ∈ Ioc (L i) (R i)
  · simp only [w,indicator_of_mem hi,Pi.one_apply,one_mul]
    have ha := (h.level i).1
    have hb : 1/2 ≤ density x := by unfold density; linarith [hx.1]
    have hl (a b : ℝ) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (ht : a-b ≤ R i-L i) :
        Real.log a-Real.log b ≤ 6/((j+1:ℕ):ℝ) := by
      have hp : 0 < a := by linarith
      have hq : 0 < b := by linarith
      rw [← Real.log_div hp.ne' hq.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ hq]
      linarith [show (6:ℝ)/((j+1:ℕ):ℝ) = 2*(3/((j+1:ℕ):ℝ)) by ring,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 6/((j+1:ℕ):ℝ)),(h.bounds i).2]
    rw [abs_le]
    constructor
    · linarith [hl _ _ hb ha (by unfold density height avg; linarith [hi.1,hi.2])]
    exact hl _ _ ha hb (by unfold density height avg; linarith [hi.1,hi.2])
  simp [w,hi]

theorem variance_trial (h : Optimal L R) (n : ℕ) :
    let Z := fun X : Sample n => base L R X + n*bias L R
    Integrable (fun X => Z X ^ 2) (iid n) ∧
    (∫ X, Z X ^ 2 ∂iid n) ≤ n*(6/((j+1:ℕ):ℝ))^2 := by
  let f := obs L R
  have hf : MemLp f 2 linearLaw := MemLp.of_bound
    (by apply Measurable.aestronglyMeasurable; unfold f obs density; fun_prop (disch := exact measurableSet_Ioc))
    (6/((j+1:ℕ):ℝ)) (support.mono fun x hx =>
      (Real.norm_eq_abs _).trans_le (h.obs_bound hx))
  let G := fun X : Sample n => ∑ i, f (X i)
  have hg : MemLp G 2 (iid n) := memLp_finsetSum _ fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => linearLaw) i)
  let C := (n:ℝ) - ∑ i, (n:ℝ)*(R i-L i)*height L R i
  have he : (base L R : Sample n → ℝ) = fun X => G X + C := by
    funext X
    unfold G f obs base Trade.trial C
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    simp only [binCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Set.indicator,ite_mul,one_mul,zero_mul]
    ring
  have hu : MemLp (base L R) 2 (iid n) := he.symm ▸ hg.add (memLp_const C)
  have hv := variance_sum_pi (μ := fun _ : Fin n => linearLaw)
    (X := fun _ => f) fun _ => hf
  rw [show (∑ i, fun X : Sample n => f (X i)) = G by ext; simp [G],
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  have ht : variance (base L R) (iid n) ≤ n*(6/((j+1:ℕ):ℝ))^2 := by
    rw [he,variance_add_const hg.aestronglyMeasurable,hv]
    refine mul_le_mul_of_nonneg_left ((variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_) (by positivity)
    have hb := integral_mono_ae hf.integrable_sq (integrable_const ((6/((j+1:ℕ):ℝ))^2))
      (support.mono fun x hx => sq_le_sq.mpr ((h.obs_bound hx).trans (le_abs_self _)))
    simpa only [Pi.pow_def,integral_const,probReal_univ,one_smul] using hb
  rw [variance_eq_integral hu.aemeasurable,(h.base_mean n).2] at ht
  simp only [sub_neg_eq_add] at ht
  exact ⟨(hu.add (memLp_const _)).integrable_sq,ht⟩

variable [NeZero n]

/-- Each additional count costs a bounded amount in expected excess
below the deterministic training benchmark. -/
theorem deficit (h : Optimal L R) (hj : j+1 ≤ n) (hv : radius n ≤ step n)
    (hw : ∀ i, 6*step n ≤ R i-L i) :
    ∃ B : Sample n → ℝ, Integrable B (iid n) ∧ (∫ X, B X ∂iid n) ≤ 13 ∧
      ∀ᵐ X ∂iid n, 0 ≤ B X ∧
        -train j X ≤ B X + 8*H n + n*(2/((j+1:ℕ):ℝ)^2) + n*(6/((j+1:ℕ):ℝ))^2 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hn' : 0 < (n:ℝ) := by linarith
  have hp : 1 ≤ H n := by unfold H; linarith [Real.log_natCast_nonneg n]
  have hr : 0 < radius n := by unfold radius H; positivity
  have he : (n:ℝ)*radius n = 8*H n := by unfold radius; field_simp
  have ht : 1/(n:ℝ) ≤ step n :=
    le_trans (div_le_div_of_nonneg_right (by linarith : 1 ≤ 8*H n) hn'.le) hv
  obtain ⟨A,hm,ha,hg⟩ := good_event h.toOk hj hv hw
  let Z := fun X : Sample n => base L R X + n*bias L R
  let V := (n:ℝ)*(6/((j+1:ℕ):ℝ))^2
  have hV : 0 < V := by unfold V; positivity
  obtain ⟨hi,hb⟩ := variance_trial h n
  have hi' := ((integrable_const (μ:=iid n) (1:ℝ)).indicator hm).const_mul ((n:ℝ)*H n)
  refine ⟨_,(hi.div_const V).add hi',?_,?_⟩
  · rw [integral_add' (hi.div_const V) hi',integral_div,integral_const_mul,
      ← Pi.one_def,integral_indicator_one hm]
    have hu : (n:ℝ)*H n*(iid n).real A ≤ 12 := by
      refine (mul_le_mul_of_nonneg_left ha (by unfold H; positivity : 0 ≤ (n:ℝ)*H n)).trans ?_
      field_simp
      unfold H
      nlinarith [Real.log_le_sub_one_of_pos hn']
    linarith [(div_le_one hV).mpr hb]
  filter_upwards [linearLaw_pi_interior n] with X hx
  have hxi : ∀ i, X i ∈ Ioc (0:ℝ) 1 := fun i => Ioo_subset_Ioc_self (hx i)
  have hZ : -Z X ≤ Z X^2/V + V := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hV]
    nlinarith [sq_nonneg (Z X+V)]
  have hmoves : 0 ≤ moves L R X := Finset.sum_nonneg fun i _ =>
    le_trans (le_max_right _ 0) (le_max_left _ _)
  change 0 ≤ Z X^2/V + (n:ℝ)*H n*A.indicator (1 : Sample n → ℝ) X ∧
    -train j X ≤ Z X^2/V + n*H n*A.indicator 1 X + 8*H n + n*(2/((j+1:ℕ):ℝ)^2) + V
  by_cases hbad : X ∈ A
  · rw [indicator_of_mem hbad,Pi.one_apply,mul_one]
    have hbias : 0 ≤ 2/((j+1:ℕ):ℝ)^2 := by positivity
    refine ⟨by unfold H; positivity,?_⟩
    linarith [(neg_le_abs (train j X)).trans (train_bound j hxi),
      mul_nonneg hn'.le hbias,div_nonneg (sq_nonneg (Z X)) hV.le]
  rw [indicator_of_notMem hbad,mul_zero,add_zero]
  obtain ⟨h0,h1⟩ := hg X hbad
  refine ⟨by positivity,?_⟩
  unfold Z at *
  linarith [mul_le_mul_of_nonneg_left h.bias_upper hn'.le,realise_moves h.toOk hxi hr hv ht hw h0 h1]


omit [NeZero n] in
theorem scale_cost {c : ℝ} (hc : 0 < c) (hf : 1 ≤ factor n)
    (hl : c*scale n ≤ ((j+1:ℕ):ℝ)) :
    (n:ℝ)*(2/((j+1:ℕ):ℝ)^2) + n*(6/((j+1:ℕ):ℝ))^2 ≤
      38/c^3*H n*(j+1:ℕ) := by
  let k := ((j+1:ℕ):ℝ)
  have hk : 0 < k := by unfold k; positivity
  unfold scale at hl
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < factor n)] at hl
  have hh := pow_le_pow_left₀ (show 0 ≤ c*root n by unfold root; positivity) hl 3
  rw [mul_pow,root_cube,mul_pow,factor_cube] at hh
  have hu : c^3*n ≤ k^3*H n := by
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold H; linarith [Real.log_natCast_nonneg n]
  change (n:ℝ)*(2/k^2) + n*(6/k)^2 ≤ 38/c^3*H n*k
  field_simp
  linarith

end Grid
open Grid
variable {c M : ℝ}

/-- Simultaneous one-sided control over the count window without
any upper bound on the selected histogram's KL loss. -/
theorem training_small (hc : 0 < c) (hM : 0 < M) :
    SmallOn c M (fun n _ j X => max 0 (-train j X/H n)) := by
  intro ε he
  let K := 21+38/c^3
  have hK : 0 < K := by unfold K; positivity
  have hall := (window (M:=M) hc).and ((sublinear hM zero_lt_one).and
    ((scales.2.1.eventually_ge_atTop (K*M/ε)).and
      (small_logs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/5000000)))))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hall] with m hall'
  let n := m+1
  obtain ⟨⟨hn,hf,hw⟩,hu,hf',hs⟩ := hall'
  change 16 ≤ root n at hn
  change H n^2 / root n < 1/5000000 at hs
  have hp : 1 ≤ H n := by unfold H; linarith [Real.log_natCast_nonneg n]
  have hp' : 0 < H n := by linarith
  have hq : 0 < root n := by linarith
  have hv : radius n ≤ step n := by
    rw [div_lt_iff₀ hq] at hs
    have hsmall : 5000000*H n ≤ root n := by nlinarith
    unfold radius step
    rw [← root_cube n]
    field_simp
    nlinarith
  let N := ⌊M*scale n⌋₊
  have hsc : 0 ≤ M*scale n := by unfold scale root factor; positivity
  have hN : (N:ℝ) ≤ M*scale n := Nat.floor_le hsc
  have hcost : K*(M*scale n) ≤ ε*root n := by
    unfold scale
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < factor n)]
    rw [div_le_iff₀ he] at hf'
    linarith [mul_le_mul_of_nonneg_right hf' hq.le]
  have one (i : Fin N) : ∃ B : Sample n → ℝ, Integrable B (iid n) ∧
      (∫ X, B X ∂iid n) ≤ 13 ∧ ∀ᵐ X ∂iid n, 0 ≤ B X ∧
        (windowAt c M n i → -train i X/H n ≤ B X + (8+38/c^3)*(M*scale n)) := by
    by_cases hi : windowAt c M n i
    · obtain ⟨L,R,h⟩ := exists_optimal i
      have hj : i.val+1 ≤ n := by
        exact_mod_cast hi.2.trans (by simpa only [one_mul] using hu : M*scale n ≤ n)
      obtain ⟨B,hb,he',ha⟩ := deficit h hj hv
        (fun u => ((hw i hi.1 hi.2).2.trans (h.bounds u).1))
      refine ⟨B,hb,he',?_⟩
      filter_upwards [ha] with X hX
      refine ⟨hX.1,fun _ => (div_le_iff₀ hp').mpr ?_⟩
      have hk : 1 ≤ M*scale n := le_trans (by simp : (1:ℝ) ≤ (i.val+1:ℕ)) hi.2
      linarith [hX.2, scale_cost hc hf hi.1,
        mul_le_mul_of_nonneg_left hi.2 (show 0 ≤ 38/c^3*H n by positivity),
        mul_le_mul_of_nonneg_right hk hp'.le,mul_le_mul_of_nonneg_left hp hX.1]
    exact ⟨_,integrable_const (0:ℝ),by simp,ae_of_all _ fun X => ⟨le_rfl,fun h => (hi h).elim⟩⟩
  choose B hi hb ha using one
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hi i)
  refine ⟨_,hsum.add (integrable_const ((8+38/c^3)*(M*scale n))),?_,?_⟩
  · rw [integral_add' hsum (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_finsetSum _ fun i _ => hi i]
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    unfold K at hcost
    linarith
  filter_upwards [ae_all_iff.mpr ha] with X hX
  have h0 : 0 ≤ ∑ i, B i X := Finset.sum_nonneg fun i _ => (hX i).1
  have h1 : 0 ≤ (∑ i, B i X) + (8+38/c^3)*(M*scale n) := by positivity
  refine ⟨h1,?_⟩
  intro j hj
  let i : Fin N := ⟨j,Nat.lt_of_succ_le (Nat.le_floor hj.2)⟩
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le h1 (((hX i).2 hj).trans (add_le_add
    (Finset.single_le_sum (f:=fun i => B i X) (fun u _ => (hX u).1) (Finset.mem_univ i)) le_rfl))

/-- Convert the loss-dependent pilot budget to a relative error.
The correction itself absorbs the term C/H. -/
theorem relative_budget {E Z C T D P G R H : ℝ} (hh : 1 ≤ H)
    (hp : |E-Z| ≤ P+D/H) (hz : |Z-C| ≤ G)
    (hr : -T/H ≤ R) (hd : Z = T+D) :
    |E-C| ≤ P+2*G+R+C/H := by
  have h0 : 0 < H := by linarith
  have hG : 0 ≤ G := (abs_nonneg _).trans hz
  have h1 : (Z-C)/H ≤ G := (div_le_iff₀ h0).mpr
    (((le_abs_self _).trans hz).trans (le_mul_of_one_le_right hG hh))
  rw [sub_div] at h1
  have h2 : D/H = Z/H + -T/H := by rw [← add_div,hd]; ring
  linarith [abs_sub_le E Z C]

/-- Expected maximum relative error on the critical window. The only
remaining hypothesis concerns the two perturbations and block maxima. -/
theorem random_of_blocks (hc : 0 < c) (hM : 0 < M) (hb : BlockBounds c M) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) := by
  obtain ⟨δ,hd,hl⟩ := window_lower hc M
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs : 0 < ε*δ/8 := by positivity
  filter_upwards [hl,eventual_pilot c hM hs,centered_gap hb _ hs,
    training_small hc hM _ hs,(tendsto_add_atTop_nat 1).eventually
      (scales.1.eventually_ge_atTop (4/ε))] with m hlow hp hg hr hh
  let n := m+1
  obtain ⟨P,hi,hp',hP⟩ := hp
  obtain ⟨G,hg',hge,hG⟩ := hg
  obtain ⟨R,hr',hre,hR⟩ := hr
  have hroot : 0 < root n := by unfold root n; positivity
  have hpos := mul_pos hd hroot
  let A := fun X => P X + 2*G X + R X
  have ha : Integrable A (iid n) := (hi.add (hg'.const_mul _)).add hr'
  have hu : (∫ X, A X ∂iid n) ≤ ε/2*(δ*root n) := by
    unfold A
    have hpg : Integrable (fun X => P X + 2*G X) (iid n) := hi.add (hg'.const_mul 2)
    rw [integral_add hpg hr',integral_add hi (hg'.const_mul 2),
      integral_const_mul]
    refine (add_le_add (add_le_add hp' (mul_le_mul_of_nonneg_left hge (by norm_num : (0:ℝ) ≤ 2))) hre).trans ?_
    change ε*δ/8/2*root n + 2*(ε*δ/8*root n) + ε*δ/8*root n ≤ _
    linarith [mul_pos he hpos]
  have hh' : 1 ≤ H n := by unfold H; linarith [Real.log_natCast_nonneg n]
  have ht : 1/H n ≤ ε/4 := by
    change 4/ε ≤ H n at hh
    rw [div_le_iff₀ he] at hh
    rw [div_le_iff₀ (by linarith : 0 < H n)]
    linarith
  have bound : ∀ᵐ X ∂iid n, ‖worst c M X‖ ≤ A X/(δ*root n) + ε/4 := by
    filter_upwards [hP,hG,hR] with X p g r
    have hA : 0 ≤ A X := by unfold A; linarith [p.1,g.1,r.1]
    rw [Real.norm_eq_abs,abs_of_nonneg (worst_nonneg X)]
    unfold worst
    apply Finset.sup'_le
    intro j _
    split
    · rename_i hj
      have hC := hpos.trans_le (hlow j hj)
      have ht' := (le_max_right (0:ℝ) (-train j X/H n)).trans
        ((le_abs_self _).trans (r.2 j hj))
      have hy := relative_budget hh' (p.2 j hj) (g.2 j hj) ht' rfl
      rw [div_sub_one hC.ne',abs_div,abs_of_pos hC]
      refine (div_le_div_of_nonneg_right hy hC.le).trans ?_
      rw [add_div,show perfect n j / H n / perfect n j = 1/H n by
        have hH : 0 < H n := by linarith
        field_simp
        exact div_self hC.ne']
      exact add_le_add (div_le_div_of_nonneg_left hA hpos (hlow j hj)) ht
    positivity
  have hv := (ha.div_const (δ*root n)).add (integrable_const (ε/4))
  have hw := hv.mono' worst_meas.aestronglyMeasurable bound
  rw [Real.dist_eq,sub_zero,← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _ |>.trans
    (integral_mono_ae hw.norm hv bound)) ?_
  rw [integral_add' (ha.div_const _) (integrable_const _),integral_div,
    integral_const,probReal_univ,one_smul]
  linarith [(div_le_iff₀ hpos).mpr hu]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
