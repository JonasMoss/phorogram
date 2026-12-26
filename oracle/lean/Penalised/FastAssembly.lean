module
public import Penalised.FastSelection
import Mathlib.Tactic

/-! Simultaneous certification of fitted histograms above and at the transition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Asymptotics

/-- Common inputs of the uniform expansion, lower bound and construction.
No assumptions on selected partitions or their risks occur here. -/
structure Model (f g : ℝ → ℝ) (γ M : ℝ) where
  dens : Dens f g
  power : 0 ≤ γ
  mass : M = ∫ x in (0:ℝ)..1, Bias.profile f g γ x
  positive : 0 < M
  a : ℝ
  A : ℝ
  v : ℝ
  V : ℝ
  J : ℝ
  C : ℝ
  a_pos : 0 < a
  A_pos : 0 < A
  v_pos : 0 < v
  V_nn : 0 ≤ V
  J_nn : 0 ≤ J
  C_nn : 0 ≤ C
  means : Slopes f a A
  weights : ∀ t ∈ Icc (0:ℝ) 1, v ≤ f t ^ γ ∧ f t ^ γ ≤ V
  lip : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l)
  regular : Bias.Regular f g γ V C
  geometry : ∃ K H Z, Geometry f γ K H Z
  modulus : ∃ Z p, Bias.Modulus f g γ Z p
  layout : ∃ b B P k, Bias.Layout f g γ b B P k

variable {f g : ℝ → ℝ} {γ M p W : ℝ} {w : ℕ → ℝ}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "err" => Bias.draftRate w

theorem draft_nn (w : ℕ → ℝ) (n : ℕ) : 0 ≤ Bias.draftRate w n :=
  add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem Dense.draft_zero (hw : Dense w) : Tendsto (Bias.draftRate w) atTop (𝓝 0) := by
  unfold Bias.draftRate
  simpa only [relativeRate,sqrt_zero,zero_add] using ((log_ratio hw.gap_top).sqrt.add hw.relative_zero)

theorem Dense.rate_bounds (hw : Dense w) : ∀ᶠ n in atTop,
    rate w n ≤ err n ∧ 1/(scale n*Λ n) ≤ err n := by
  filter_upwards [hw.count_large,hw.gap_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1)] with n hd hl hg
  change 1 ≤ log (Λ n) at hg
  have hl' : 0 < Λ n := by linarith
  have hd' := hl'.trans_le hd
  have hg' : 0 < log (Λ n) := by linarith
  have hu : log (Λ n)/Λ n ≤ 1 := (div_le_one hl').mpr (by linarith [log_le_sub_one_of_pos hl'])
  have hs : log (Λ n)/Λ n ≤ √(log (Λ n)/Λ n) := by
    apply le_sqrt_of_sq_le
    exact pow_le_of_le_one (by positivity) hu (by decide : 2 ≠ 0)
  refine ⟨add_le_add hs le_rfl,le_trans ?_ (le_add_of_nonneg_right
    (sqrt_nonneg _ : 0 ≤ relativeRate w n))⟩
  refine le_trans ?_ hs
  field_simp
  nlinarith [hl.trans hd]

private theorem root_anti (hm : 0 < M) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    Price.root (M^3/12) q ≤ Price.root (M^3/12) p := by
  have := hp.trans_le hpq
  exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity) hp hpq)
    (by positivity)

def ceilingCost (M : ℝ) := 3*Price.root (M^3/12) 1

theorem ceiling_pos (hm : 0 < M) : 0 < ceilingCost M :=
  mul_pos (by norm_num) (Price.root_pos (by positivity) one_pos)

theorem benchmark_le (hm : 0 < M) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    Price.benchmark (M^3/12) p ≤ ceilingCost M := by
  unfold Price.benchmark Price.effective ceilingCost
  rw [ite_eq_right (not_lt.mpr hp)]
  have h := Price.root_pos (by positivity : 0 < M^3/12) (zero_lt_one.trans_le hp)
  linarith only [mul_le_mul_of_nonneg_right hp' h.le,root_anti hm one_pos hp]

theorem Model.upper (h : Model f g γ M) (hw : Dense w) :
    ∀ᶠ n in atTop, ∀ p ∈ Icc (1:ℝ) 2, ∃ c E, Valid (w n) E ∧
      shorts E (splitAt (scale n) (Λ n)) = ∅ ∧
      M/(12*c^2)+p*(c*M) = Price.benchmark (M^3/12) p ∧
      |Bias.priceCount f γ (Λ n) (scale n) E - c*M| ≤ err n ∧
      |Bias.scaledBias f γ (scale n) E-M/(12*c^2)| ≤ err n := by
  have hm := h.positive
  obtain ⟨b,B,P,k,hP⟩ := h.layout
  let c := fun t => Price.root (M^3/12) t/M
  have hanti (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) : c y ≤ c x :=
    div_le_div_of_nonneg_right (root_anti hm hx hy) hm.le
  have hc : 0 < c 2 := div_pos (Price.root_pos (by positivity) (by norm_num)) hm
  obtain ⟨η,hη,hu⟩ := Bias.matching hw h.regular h.power h.V_nn hP hc
    (hanti 1 2 one_pos (by norm_num)) h.mass hm.le
  filter_upwards [hu,hη.bound one_pos] with n hu he
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn w n)] at he
  intro p hp
  obtain ⟨E,hE,hs,h1,h2⟩ := hu (c p) ⟨hanti _ _ (zero_lt_one.trans_le hp.1) hp.2,
    hanti _ _ one_pos hp.1⟩
  have hle := (le_abs_self _).trans he
  exact ⟨c p,E,hE,hs,optimal_cost hm hp.1,h1.trans hle,h2.trans hle⟩

theorem Model.lower (h : Model f g γ M) (hw : Dense w) (hW : 0 < W) :
    ∀ᶠ n in atTop, ∀ D, FreePartition D → (D.card:ℝ)/scale n*h.v ≤ cap W →
      Bias.scaledBias f γ (scale n) D ≤ cap W →
      0 < Bias.priceCount f γ (Λ n) (scale n) D ∧
      M^3/(12*(Bias.priceCount f γ (Λ n) (scale n) D)^2)-err n ≤
        Bias.scaledBias f γ (scale n) D := by
  have hm := h.positive
  have hv := h.v_pos
  have hc : 0 < cap W := by unfold cap; positivity
  let t := √(24*cap W/M)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨Z,p,hp⟩ := h.modulus
  obtain ⟨η,hη,hu⟩ := Bias.uniform hw h.regular h.power h.C_nn h.V_nn
    (show 0 ≤ cap W/h.v by positivity) ht h.mass hm hp
  filter_upwards [hu,hη.bound one_pos,hw.scales.count_top.eventually (eventually_gt_atTop 0)]
    with n hu he hd
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn w n)] at he
  intro D hD hcard hb
  have h1 : (D.card:ℝ) ≤ cap W/h.v * scale n := by
    field_simp at hcard ⊢
    exact hcard
  have h2 : 12*Bias.scaledBias f γ (scale n) D ≤ t^2*(M/2) := by
    rw [show t^2 = 24*cap W/M from sq_sqrt (by positivity)]
    field_simp
    linarith
  obtain ⟨hl,hl'⟩ := hu D hD h1 h2
  exact ⟨lt_of_lt_of_le (by positivity) hl,(sub_le_sub_left ((le_abs_self _).trans he) _).trans hl'⟩

/-- The event is simultaneous in the near-maximizer and price ratio. -/
def Selected (M γ : ℝ) (f : ℝ → ℝ) (w L d e : ℝ) {n : ℕ} (X : Fin n → ℝ) :=
  ∀ p ∈ Icc (1:ℝ) 2, ∀ D, NearMax w 1 (criterion γ (p*L) X) D →
    Bias.scaledBias f γ d D + tally γ f d D ≤ cap (ceilingCost M) ∧
    Certified M p e f γ L d X D

theorem Model.certification (h : Model f g γ M) (hw : Dense w) :
    ∃ C B G : ℝ, 0 < C ∧ 0 < B ∧ 0 < G ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ Selected M γ f (w n) (Λ n) (scale n) (C*err n) X}
        ≤ B/n^2 + G/Λ n := by
  have := h.dens.prob
  obtain ⟨K,H,Z,hgeom⟩ := h.geometry
  obtain ⟨S,B,G,hS,hB,hG,hsc⟩ := hw.score_expansion h.dens h.means h.a_pos h.A_pos
    h.power hgeom h.v_pos h.V_nn h.weights h.J_nn h.lip (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨T,F,hT,hF,hco⟩ := hw.uniform_rate h.a_pos h.A_pos h.dens h.means h.V_nn h.J_nn
  let W := ceilingCost M
  have hW : 0 < W := ceiling_pos h.positive
  let C := S+T+1
  have hC : 0 < C := by unfold C; positivity
  have he : Tendsto (fun n => C*err n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hw.draft_zero.const_mul C
  refine ⟨multiplier W*C,B,G+F,by unfold multiplier cap; positivity,hB,by positivity,?_⟩
  filter_upwards [hsc,hco,h.upper hw,h.lower hw hW,hw.rate_bounds,
    hw.gap_top.eventually (eventually_gt_atTop 0),
    hw.scales.count_top.eventually (eventually_gt_atTop 0),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))]
    with n hsc hco hu hl hr hL hd hsmall
  rw [add_div G,← add_assoc]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hsc hco))
  intro X hbad
  apply or_iff_not_imp_left.mpr
  intro hn hctrl
  apply hbad
  intro p hp D hD
  obtain ⟨c,E,hE,hs,hopt,h1,h2⟩ := hu p hp
  have hn' := draft_nn w n
  have hle : err n ≤ C*err n := le_mul_of_one_le_left hn' (by unfold C; linarith)
  have hnn (P) (hP : FreePartition P) : 0 ≤ Bias.scaledBias f γ (scale n) P :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he =>
      nonneg_gap hgeom h.dens.cont h.power e (hP.proper _ he))
  rw [mul_assoc (multiplier W)]
  refine certify h.dens.cont h.v_pos h.weights h.J_nn h.lip hd hL hp.1 hp.2
    (hn'.trans hle) hsmall.le (mul_le_mul_of_nonneg_right (by unfold C; linarith : S ≤ C) hn')
    ((mul_le_mul_of_nonneg_left hr.1 hT.le).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith : T ≤ C) hn'))
    (hr.2.trans hle) hW.le (benchmark_le h.positive hp.1 hp.2) hopt
    (not_not.mp hn) hctrl hD hE hs (h1.trans hle) (h2.trans hle) hnn ?_
  intro P hP hm hb
  obtain ⟨hpos,hlo⟩ := hl P hP hm hb
  exact ⟨hpos,(sub_le_sub_left hle _).trans hlo⟩

end OracleCount.Penalised.Extreme.Fast
