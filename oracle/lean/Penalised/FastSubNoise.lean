module
public import Penalised.FastSubcritical
import Mathlib.Tactic

/-! Weighted noise at subcritical prices from the two uniform empirical bounds. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {α γ M q K : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem Model.evaluation_lip (h : Model f g α M) (γ : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
      |f l ^ γ - f u ^ γ| ≤ J*(u-l) := by
  let P := fun t => (f t ^ α)^2 * f t ^ (α-1)
  have hp (a : ℝ) : ContinuousOn (fun x => f x ^ a) (Icc (0:ℝ) 1) :=
    h.dens.cont.continuousOn.rpow_const fun x hx => Or.inl (h.regular.pos x hx).ne'
  have hc : ContinuousOn P (Icc (0:ℝ) 1) := ((hp α).pow 2).mul (hp (α-1))
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  have hz' : 0 < P z := by have := h.regular.pos z hz; unfold P; positivity
  let G := √(h.C^3/P z)
  have hg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖g x‖ ≤ G := by
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hz').mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (hmin hx) (sq_nonneg _)).trans ?_
    unfold P
    rw [sq_abs]
    rw [← Bias.profile_cube g α (h.regular.pos x hx)]
    exact pow_le_pow_left₀ (h.regular.nn x hx) (h.regular.bound x hx) 3
  obtain ⟨a,ha,ha'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    h.dens.cont.continuousOn
  obtain ⟨b,hb,hb'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    h.dens.cont.continuousOn
  have hpow : ContDiffOn ℝ 1 (fun t : ℝ => t^γ) (Icc (f a) (f b)) := by
    intro t ht
    exact (Real.contDiffAt_rpow_const_of_ne ((h.regular.pos a ha).trans_le ht.1).ne').contDiffWithinAt
  obtain ⟨J,hj⟩ := hpow.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨J*G,by unfold G; positivity,?_⟩
  intro x y hx hxy hy
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hxy,hy⟩
  have hh := hj.dist_le_mul _ ⟨ha' hx',hb' hx'⟩ _ ⟨ha' hy',hb' hy'⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := y) (f := g) (C := G) (by
      intro t ht
      rw [uIoc_of_le hxy] at ht
      exact hg _ (Icc_subset_Icc hx hy (Ioc_subset_Icc_self ht)))
  rw [← h.dens.ftc,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] at hi
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (f x) (f y)] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hi J.coe_nonneg)

theorem Model.evaluation_weights (h : Model f g α M) (γ : ℝ) :
    ∃ K J : ℝ, 0 < K ∧ 0 ≤ J ∧ ∀ D, FreePartition D →
      (∀ e ∈ D, 0 ≤ powerWeight f γ e ∧ powerWeight f γ e ≤ K*h.V) ∧
      AdjacentBound D (powerWeight f γ) J ∧
      (∀ e ∈ D, 0 ≤ K*powerWeight f α e-powerWeight f γ e ∧
        K*powerWeight f α e-powerWeight f γ e ≤ K*h.V) ∧
      AdjacentBound D (fun e => K*powerWeight f α e-powerWeight f γ e) J := by
  obtain ⟨K,hK,hk⟩ := h.domination γ
  obtain ⟨J,hJ,hj⟩ := h.evaluation_lip γ
  have hJ' := h.J_nn
  refine ⟨K,K*h.J+J,hK,by positivity,?_⟩
  intro D hv
  have hcomp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f x ^ γ ≤ K * f x ^ α := by
    have := h.regular.pos x hx
    exact ((div_lt_iff₀ (by positivity : 0 < f x ^ α)).mp (hk x hx)).le
  obtain ⟨ha,hb⟩ := power_weights h.dens.cont hv h.J_nn
    (fun x hx => ⟨h.v_pos.le.trans (h.weights _ hx).1,(h.weights _ hx).2⟩) h.lip
  obtain ⟨hz,hd⟩ := power_weights h.dens.cont hv hJ (fun x hx =>
    ⟨Real.rpow_nonneg (h.regular.pos x hx).le γ,
      (hcomp x hx).trans (mul_le_mul_of_nonneg_left (h.weights x hx).2 hK.le)⟩) hj
  refine ⟨hz,?_,?_,?_⟩
  · intro x t y hx hy
    have hxy := (hv.proper _ hx).2.1.trans (hv.proper _ hy).2.1
    exact (hd _ _ _ hx hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hK.le hJ')) (sub_nonneg.mpr hxy.le))
  · intro e he
    obtain ⟨hl,_,hr⟩ := hv.proper e he
    obtain ⟨x,hx,heq⟩ := Bias.avg_attained h.dens.cont (hv.proper e he)
    refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (hz _ he).1).trans
      (mul_le_mul_of_nonneg_left (ha _ he).2 hK.le)⟩
    change Bias.avg f e ^ γ ≤ K * Bias.avg f e ^ α
    rw [← heq]
    exact hcomp _ ⟨hl.trans hx.1.le,hx.2.le.trans hr⟩
  intro x t y hx hy
  rw [show K*powerWeight f α (x,t)-powerWeight f γ (x,t) -
      (K*powerWeight f α (t,y)-powerWeight f γ (t,y)) =
      K*(powerWeight f α (x,t)-powerWeight f α (t,y)) -
      (powerWeight f γ (x,t)-powerWeight f γ (t,y)) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hK,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb _ _ _ hx hy) hK.le) (hd _ _ _ hx hy)

/-- Saturation for the fitting power also forces saturation at every evaluation power. -/
theorem Model.noise_transfer (h : Model f g α M) (hw : Dense w) (γ : ℝ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hq : 1/2 < q) (hq' : q < 1)
    (hv : ∀ᶠ z in l, Valid (w z.1) (E z.1 z.2))
    (hs : ∀ᶠ z in l, ((E z.1 z.2).card:ℝ)/scale z.1 ≤ K)
    (hf : Tendsto (fun z => charge (densLaw f) z.2 (E z.1 z.2) (scale z.1) (Λ z.1) q
      (powerWeight f α)) l (𝓝 0)) :
    Tendsto (fun z => fluctuation γ f z.2 (scale z.1) (Λ z.1) (E z.1 z.2) -
      Bias.priceCount f γ (Λ z.1) (scale z.1) (E z.1 z.2)) l (𝓝 0) := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  obtain ⟨P,J,hP,hJ,hwts⟩ := h.evaluation_weights γ
  obtain ⟨C,B,hC,_,hco⟩ := hw.uniform_rate h.a_pos h.A_pos h.dens h.means
    (mul_nonneg hP.le h.V_nn) hJ
  have hc : ∀ᶠ z in probFilter μ, Controls (densLaw f) z.2 (w z.1) (Λ z.1) (scale z.1)
      (P*h.V) J (C*rate w z.1) := by
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hco
      (tendsto_const_nhds.div_atTop hw.gap_top)
  have he : Tendsto (fun z => 2*(C*rate w z.1)*(2+P*(K*h.V))) l (𝓝 0) := by
    simpa [Function.comp_def] using
      ((((hw.rate_zero.comp ht).const_mul C).const_mul 2).mul_const (2+P*(K*h.V)))
  let η := min (2*q-1) (1-q)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  apply saturation_limit (K := P) hη hf he
  filter_upwards [hv,hs,hc.filter_mono hl,ht.eventually (hw.gap_top.eventually
    (eventually_ge_atTop 1)),ht.eventually (hw.scales.count_top.eventually
    (eventually_gt_atTop 0))] with z hD hsize hh hL hd
  obtain ⟨hz,hj,hb,hk⟩ := hwts _ hD.1
  have hr : 0 ≤ C*rate w z.1 := mul_nonneg hC.le
    (add_nonneg (div_nonneg (Real.log_nonneg hL) (zero_le_one.trans hL)) (sqrt_nonneg _))
  have hbd := hh.transfer hD hz hj hb hk hr hd hη.le
    (show η ≤ 2*q-1 from min_le_left _ _) (min_le_right _ _)
  apply hbd.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hr)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hP.le
  obtain ⟨ha,_⟩ := power_weights h.dens.cont hD.1 h.J_nn
    (fun x hx => ⟨h.v_pos.le.trans (h.weights _ hx).1,(h.weights _ hx).2⟩) h.lip
  have hsum : total (E z.1 z.2) (powerWeight f α) ≤
      (E z.1 z.2).card * h.V := by
    simpa [total] using Finset.sum_le_sum (fun e he => (ha e he).2)
  exact (div_le_div_of_nonneg_right hsum hd.le).trans (by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hsize h.V_nn)

/-- The normalized weighted noise has the same limit as the weighted long count. -/
theorem Model.subcritical_noise {s : ℝ} (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto (fun z => p z.1) l (𝓝 q)) (he : PriceRows f α w p E)
    (hm : MatchingShorts f α w M q l) :
    Tendsto (fun z => fluctuation γ f z.2 (scale z.1) (Λ z.1) (E z.1 z.2)) l
      (𝓝 (allocation f g γ/s)) := by
  have := h.dens.prob
  obtain ⟨K,_,hk⟩ := (h.subcritical_cost hw hl hq hq' hp he hm).1
  obtain ⟨hf,_,hu⟩ := h.subcritical hw hg hl hq hq' hs heff hp he hm
  have hn := h.noise_transfer hw γ hl hq hq'
    (((probFilter_ae μ he).filter_mono hl).mono fun _ hz => hz.valid) hk hf
  simpa only [sub_add_cancel,zero_add] using hn.add hu

end OracleCount.Penalised.Extreme.Fast
