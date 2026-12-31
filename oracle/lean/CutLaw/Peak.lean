module
public import FactorFour.Limit
import FixedBin.GaussianArgmax
import Mathlib.Tactic

/-! The limit process, several Brownian motions minus a quadratic form, has almost surely exactly
one highest point. See oracle/note/fixed-bin/README.md, "The regular limit in Lean". -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HistogramAIC.Linear
variable {k : ℕ} {η a : ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ}

/-- u is the only highest point of g among the displacements of the interior cuts. -/
structure IsPeak (g : (Fin (k+1) → ℝ) → ℝ) (u : Fin (k+1) → ℝ) : Prop where
  moves : Moves u
  best : ∀ v, Moves v → v ≠ u → g v < g u

theorem IsPeak.le {g : (Fin (k+1) → ℝ) → ℝ} {u v : Fin (k+1) → ℝ} (h : IsPeak g u)
    (hv : Moves v) : g v ≤ g u := by
  by_cases e : v = u
  · rw [e]
  · exact (h.best v hv e).le

theorem moves_closed : IsClosed {u : Fin (k+1) → ℝ | Moves u} :=
  (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

theorem value_cont (hc : Continuous Q) (p : Paths k) : Continuous (limitValue P Q p) := by
  unfold limitValue
  refine (continuous_finsetSum _ fun j _ => continuous_const.mul ((B_cont (p j)).comp ?_)).sub hc
  fun_prop

theorem value_zero (hQ : Approx P Q) (p : Paths k) : limitValue P Q p 0 = 0 := by
  have h0 : Q 0 = 0 := by simpa using hQ.1 0 0
  simp [limitValue,h0]

/-- The limit process falls off quadratically. -/
theorem value_tame (hf : Density P.f) (hQ : Approx P Q) (hη : 0 < η) {d D : ℝ} {p : Paths k}
    (ht : Tame P η d D p) {u : Fin (k+1) → ℝ} (hu : Moves u) :
    limitValue P Q p u ≤ D - d * ‖u‖^2 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨a,h1,h2,h3⟩ := ((payoff_unif hf hQ p (norm_nonneg u) he).and
    ((eventually_gt_atTop (‖u‖/η)).and (eventually_gt_atTop 0))).exists
  have h4 := (abs_le.mp (h1 u hu le_rfl)).1
  have hn : ‖a⁻¹ • u‖ = a⁻¹ * ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h3)]
  have h5 := ht.2 a (a⁻¹ • u) (hu.smul _) (by
    rw [hn,inv_mul_eq_div,div_le_iff₀ h3]
    rw [div_lt_iff₀ hη] at h2; linarith)
  rw [hn,mul_inv_cancel_left₀ h3.ne'] at h5
  linarith

theorem exists_top (hf : Density P.f) (hQ : Approx P Q) (hc : Continuous Q) (hη : 0 < η)
    {d D : ℝ} (hd : 0 < d) {p : Paths k} (ht : Tame P η d D p) :
    ∃ u, Moves u ∧ ∀ v, Moves v → limitValue P Q p v ≤ limitValue P Q p u := by
  let S := Metric.closedBall (0 : Fin (k+1) → ℝ) (√(D/d)) ∩ {u | Moves u}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right moves_closed
  have h0 : (0 : Fin (k+1) → ℝ) ∈ S := ⟨by simp,rfl,rfl⟩
  obtain ⟨u,hu,hm⟩ := hS.exists_isMaxOn ⟨0,h0⟩ (value_cont (P := P) hc p).continuousOn
  refine ⟨u,hu.2,fun v hv => ?_⟩
  by_cases h : ‖v‖ ≤ √(D/d)
  · exact hm ⟨by simpa using h,hv⟩
  · have h1 := value_tame hf hQ hη ht hv
    have h2 : D/d < ‖v‖^2 := Real.lt_sq_of_sqrt_lt (not_le.mp h)
    rw [div_lt_iff₀ hd] at h2
    have h3 : limitValue P Q p 0 ≤ limitValue P Q p u := hm h0
    rw [value_zero hQ] at h3
    linarith

/-- The Gaussian part of the limit process. -/
def swing (P : Problem k) (u : Fin (k+1) → ℝ) (p : Paths k) : ℝ :=
  ∑ j, P.coef j * B (p j) (ext P.f (P.s j) * u j)

theorem swing_gaussian : IsGaussianProcess (fun u p => swing P u p) (paths k) := by
  classical
  apply paths_gaussian.of_isGaussianProcess
  intro u
  let I : Finset (Fin (k+1) × ℝ) := Finset.univ.image fun j => (j,ext P.f (P.s j) * u j)
  exact ⟨I,
    { toFun y := ∑ j, P.coef j * y ⟨(j,ext P.f (P.s j) * u j),by simp [I]⟩
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }, by simp [swing]⟩

theorem swing_cov (u v : Fin (k+1) → ℝ) : cov[swing P u, swing P v; paths k] =
    ∑ j, P.coef j^2 * (min (ext P.f (P.s j) * u j) (ext P.f (P.s j) * v j) -
      min (ext P.f (P.s j) * u j) 0 - min 0 (ext P.f (P.s j) * v j)) := by
  have hm (j : Fin (k+1)) (x : ℝ) : MemLp (fun p : Paths k => P.coef j * B (p j) x) 2 (paths k) :=
    ((paths_gaussian.hasGaussianLaw_eval (j,x)).memLp_two).const_mul _
  unfold swing
  rw [covariance_fun_sum_fun_sum (fun j => hm j _) (fun j => hm j _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_]
  · rw [covariance_const_mul_left,covariance_const_mul_right,paths_cov,ite_eq_left rfl]
    ring
  · rw [covariance_const_mul_left,covariance_const_mul_right,paths_cov,ite_eq_right hj.symm]
    ring

theorem swing_var (u v : Fin (k+1) → ℝ) : Var[swing P u - swing P v; paths k] =
    ∑ j, P.coef j^2 * |ext P.f (P.s j) * u j - ext P.f (P.s j) * v j| := by
  have h (u : Fin (k+1) → ℝ) : MemLp (swing P u) 2 (paths k) :=
    (swing_gaussian.hasGaussianLaw_eval u).memLp_two
  rw [variance_sub (h u) (h v),← covariance_self (h u).aemeasurable,
    ← covariance_self (h v).aemeasurable,swing_cov,swing_cov,swing_cov,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize ext P.f (P.s j) * u j = x
  generalize ext P.f (P.s j) * v j = y
  have : |x-y| = x + y - 2*min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h,abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h,abs_of_nonneg (by linarith)]; ring
  rw [this,min_self,min_self,min_comm 0 x,min_comm 0 y]
  ring

theorem value_unique (hf : Density P.f)
    (hj : ∀ j, j ≠ 0 → j ≠ Fin.last k → P.coef j ≠ 0) (hc : Continuous Q) :
    ∀ᵐ p ∂paths k, ∀ u v, Moves u → Moves v →
      (∀ x, Moves x → limitValue P Q p x ≤ limitValue P Q p u) →
      (∀ x, Moves x → limitValue P Q p x ≤ limitValue P Q p v) → u = v := by
  have hg : IsGaussianProcess (fun (u : {u : Fin (k+1) → ℝ // Moves u}) p => swing P u.val p)
      (paths k) := swing_gaussian.comp_right Subtype.val
  have h := EmpiricalProcess.GaussianArgmax.ae_eq_of_isMax_add hg (fun u => -Q u.val)
    (ae_of_all _ fun p => ?_) (fun v => ?_) fun u v hne => ?_
  · filter_upwards [h] with p hp u v hu hv h1 h2
    exact congrArg Subtype.val (hp ⟨u,hu⟩ ⟨v,hv⟩ (fun x => h1 x.val x.2) fun x => h2 x.val x.2)
  · exact (value_cont (P := P) hc p).comp continuous_subtypeVal
  · change Continuous fun u : {u : Fin (k+1) → ℝ // Moves u} =>
      cov[swing P u.val, swing P v.val; paths k]
    simp only [swing_cov]
    refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
    have : Continuous fun u : {u : Fin (k+1) → ℝ // Moves u} => ext P.f (P.s j) * u.val j :=
      continuous_const.mul ((continuous_apply j).comp continuous_subtypeVal)
    exact ((this.min continuous_const).sub (this.min continuous_const)).sub continuous_const
  · change Var[swing P u.val - swing P v.val; paths k] ≠ 0
    rw [swing_var]
    have hex : ∃ j, u.val j ≠ v.val j := by
      by_contra! h; exact hne (Subtype.ext (funext h))
    obtain ⟨j,hj'⟩ := hex
    have h0 : j ≠ 0 := by rintro rfl; exact hj' (u.2.1.trans v.2.1.symm)
    have h1 : j ≠ Fin.last k := by rintro rfl; exact hj' (u.2.2.trans v.2.2.symm)
    have hpos : 0 < ext P.f (P.s j) := hf.pos _ (clip_mem _)
    refine (Finset.sum_pos' (fun i _ => by positivity) ⟨j,Finset.mem_univ j,?_⟩).ne'
    rw [← mul_sub]
    exact mul_pos (sq_pos_of_ne_zero (hj j h0 h1))
      (abs_pos.mpr (mul_ne_zero hpos.ne' (sub_ne_zero.mpr hj')))

theorem ae_peak (hf : Density P.f)
    (hj : ∀ j, j ≠ 0 → j ≠ Fin.last k → P.coef j ≠ 0) (hQ : Approx P Q) (hc : Continuous Q)
    (hη : 0 < η) {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d) (ht : ∀ᵐ p ∂paths k, Tame P η d (E p) p) :
    ∀ᵐ p ∂paths k, ∃ u, IsPeak (limitValue P Q p) u := by
  filter_upwards [ht,value_unique hf hj hc] with p h1 h2
  obtain ⟨u,hu,hm⟩ := exists_top hf hQ hc hη hd h1
  refine ⟨u,hu,fun v hv hne => (hm v hv).lt_of_ne fun he => hne ?_⟩
  exact h2 v u hv hu (fun x hx => (hm x hx).trans_eq he.symm) hm

/-- Displacements in the window whose payoff at scale a is best up to δ. The competitors pay a
little more for their excess loss. -/
def Close (P : Problem k) (η a δ : ℝ) (p : Paths k) (h : Loc k η) : Prop :=
  ∀ h' : Loc k η, payoff P a p (disp h') - δ * (a^2 * excess P (P.s + disp h')) ≤
    payoff P a p (disp h) + δ

/-- Rational displacements are dense. -/
theorem loc_dense {v : Fin (k+1) → ℝ} (hv : Moves v) (hn : ‖v‖ < η) {τ : ℝ} (hτ : 0 < τ) :
    ∃ h : Loc k η, ‖disp h - v‖ ≤ τ := by
  let τ' := min τ (η - ‖v‖)
  have hτ' : 0 < τ' := lt_min hτ (by linarith)
  have hq (j : Fin (k+1)) : ∃ q : ℚ, (j = 0 ∨ j = Fin.last k → q = 0) ∧ |(q:ℝ) - v j| ≤ τ' := by
    by_cases hj : j = 0 ∨ j = Fin.last k
    · have hz : v j = 0 := by rcases hj with rfl | rfl; exacts [hv.1,hv.2]
      exact ⟨0,fun _ => rfl,by simpa [hz] using hτ'.le⟩
    · obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show v j - τ' < v j by linarith)
      exact ⟨q,fun h => absurd h hj,by rw [abs_le]; constructor <;> linarith⟩
  choose q h1 h2 using hq
  have hd : ‖(fun j => (q j:ℝ)) - v‖ ≤ τ' := (pi_norm_le_iff_of_nonneg hτ'.le).mpr h2
  have hb : ‖fun j => (q j:ℝ)‖ ≤ η := by
    have := norm_le_norm_add_norm_sub' (fun j => (q j:ℝ)) v
    linarith [min_le_right τ (η - ‖v‖)]
  exact ⟨⟨q,⟨by simp [h1 0 (Or.inl rfl)],by simp [h1 _ (Or.inr rfl)]⟩,hb⟩,
    hd.trans (min_le_left _ _)⟩

/-- **Stability.** At a large scale every nearly best displacement is close to the highest point
of the limit process, and its payoff is close to the highest value. -/
theorem stable (hf : Density P.f) (hQ : Approx P Q) (hc : Continuous Q) (hη : 0 < η)
    {d D : ℝ} (hd : 0 < d) {p : Paths k} (ht : Tame P η d D p) {u : Fin (k+1) → ℝ}
    (hu : IsPeak (limitValue P Q p) u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ a : ℝ in atTop, ∀ h : Loc k η, Close P η a δ p h →
      ‖a • disp h - u‖ ≤ ε ∧ |payoff P a p (disp h) - limitValue P Q p u| ≤ ε := by
  let g := limitValue P Q p
  have hg : Continuous g := value_cont hc p
  have hg0 : 0 ≤ g u := (value_zero hQ p).symm.trans_le (hu.le ⟨rfl,rfl⟩)
  let K := √((D+1)/d)
  let S := Metric.closedBall (0 : Fin (k+1) → ℝ) K ∩ ({v | Moves v} ∩ {v | ε ≤ ‖v-u‖})
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (moves_closed.inter (isClosed_le (by fun_prop) (by fun_prop)))
  obtain ⟨γ,hγ,hγS⟩ : ∃ γ > 0, ∀ v ∈ S, g v ≤ g u - γ := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,by simp [he]⟩
    · obtain ⟨x,hx,hm⟩ := hS.exists_isMaxOn hne hg.continuousOn
      refine ⟨g u - g x,sub_pos.mpr (hu.best x hx.2.1 ?_),fun v hv => by
        have : g v ≤ g x := hm hv
        linarith⟩
      rintro rfl
      have : ε ≤ ‖x-x‖ := hx.2.2
      simp at this; linarith
  let M := |Q u| + 8
  have hM : 0 < M := by positivity
  let ε₀ := min (min (γ/2) ε) 1
  have hε₀ : 0 < ε₀ := lt_min (lt_min (by positivity) hε) one_pos
  let δ := ε₀/M
  have hδ : 0 < δ := by positivity
  have hδM : δ*M = ε₀ := div_mul_cancel₀ _ hM.ne'
  have hδ1 : δ ≤ 1 := (div_le_one hM).mpr ((min_le_right _ _).trans (by unfold M; linarith [abs_nonneg (Q u)]))
  have hgQ : ∀ᶠ v in 𝓝 u, g u - δ < g v ∧ Q v < Q u + 1 :=
    (hg.continuousAt.eventually_const_lt (by linarith)).and
      (hc.continuousAt.eventually_lt_const (by linarith))
  obtain ⟨ρ,hρ,hρu⟩ := Metric.eventually_nhds_iff.mp hgQ
  let R := max K (‖u‖+1)
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  obtain ⟨r,hr,hqr⟩ := hQ.2 (1/(R^2+1)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [payoff_unif hf hQ p hR hδ,eventually_gt_atTop ((‖u‖+1)/η),
    eventually_gt_atTop ((R+1)/r),eventually_gt_atTop 0] with a ha ha1 ha2 ha0 h hh
  have hia : 0 < a⁻¹ := inv_pos.mpr ha0
  have hnorm (v : Fin (k+1) → ℝ) : ‖a⁻¹ • v‖ = a⁻¹ * ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hia]
  -- a competitor close to the peak
  obtain ⟨h',hh'⟩ := loc_dense (η := η) (hu.moves.smul a⁻¹) (by
    rw [hnorm,inv_mul_eq_div,div_lt_iff₀ ha0]
    rw [div_lt_iff₀ hη] at ha1; linarith) (show 0 < a⁻¹*(min ρ 1/2) by positivity)
  let v := a • disp h'
  have hvm : Moves v := Moves.smul h'.2.1 a
  have hva : a⁻¹ • v = disp h' := inv_smul_smul₀ ha0.ne' _
  have hvu : ‖v - u‖ ≤ min ρ 1/2 := by
    have e : v - u = a • (disp h' - a⁻¹ • u) := by
      rw [smul_sub,smul_inv_smul₀ ha0.ne']
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos ha0]
    have := mul_le_mul_of_nonneg_left hh' ha0.le
    rwa [mul_inv_cancel_left₀ ha0.ne'] at this
  have hvR : ‖v‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' v u
    linarith [min_le_right ρ 1,le_max_right K (‖u‖+1)]
  obtain ⟨h1,h2⟩ := hρu (y := v) (by rw [dist_eq_norm]; linarith [min_le_left ρ 1])
  have h3 := (abs_le.mp (ha v hvm hvR)).1
  rw [hva] at h3
  have h4 : a^2 * excess P (P.s + disp h') ≤ Q u + 2 := by
    have h5 := (abs_le.mp (hqr (a⁻¹ • v) (hvm.smul _) (by
      rw [hnorm,inv_mul_eq_div,div_lt_iff₀ ha0]
      rw [div_lt_iff₀ hr] at ha2; linarith))).2
    rw [hQ.1,hnorm,hva] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg a)
    have e1 : a^2*(excess P (P.s + disp h') - a⁻¹^2 * Q v) =
        a^2*excess P (P.s + disp h') - Q v := by field_simp
    have e2 : a^2*(1/(R^2+1)*(a⁻¹*‖v‖)^2) = ‖v‖^2/(R^2+1) := by field_simp
    have h7 : ‖v‖^2/(R^2+1) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [pow_le_pow_left₀ (norm_nonneg _) hvR 2])
    rw [e1,e2] at h6
    linarith
  have h5 := hh h'
  have h6 : δ * (a^2 * excess P (P.s + disp h')) ≤ δ*(|Q u| + 2) :=
    mul_le_mul_of_nonneg_left (h4.trans (by linarith [le_abs_self (Q u)])) hδ.le
  have h7 : g u - ε₀ + δ ≤ payoff P a p (disp h) := by
    have : ε₀ = δ*(|Q u| + 2) + 6*δ := by rw [← hδM]; unfold M; ring
    change -δ ≤ _ - g v at h3
    linarith
  -- the point itself
  let x := a • disp h
  have hxm : Moves x := Moves.smul h.2.1 a
  have hxa : a⁻¹ • x = disp h := inv_smul_smul₀ ha0.ne' _
  have hxK : ‖x‖ ≤ K := by
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hd).mpr ?_)
    have h8 := ht.2 a _ h.2.1 h.2.2
    change _ ≤ D - d*(a*‖disp h‖)^2 at h8
    change payoff P a p (disp h) ≤ _ at h8
    have e : ‖x‖ = a*‖disp h‖ := by
      unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha0]
    rw [e]
    have : ε₀ ≤ 1 := min_le_right _ _
    linarith
  have h9 := abs_le.mp (ha x hxm (hxK.trans (le_max_left _ _)))
  rw [hxa] at h9
  have h10 : g x ≤ g u := hu.le hxm
  have h9' : payoff P a p (disp h) ≤ g x + δ := by have := h9.2; change _ - g x ≤ _ at this; linarith
  have hεs : ε₀ ≤ γ/2 ∧ ε₀ ≤ ε :=
    ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _)⟩
  have hδε : δ ≤ ε₀ := by
    rw [← hδM]; exact le_mul_of_one_le_right hδ.le (by unfold M; linarith [abs_nonneg (Q u)])
  constructor
  · by_contra! hlt
    have := hγS x ⟨by simpa using hxK,hxm,hlt.le⟩
    linarith [hεs.1]
  · change |_ - g u| ≤ ε
    rw [abs_le]
    constructor <;> linarith [hεs.2]

end OracleCount.FactorFour.CutLaw
