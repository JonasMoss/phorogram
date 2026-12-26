module
public import Penalised.FastBudget
import Mathlib.Tactic

/-! An integrable bound on the selected cost outside the relative-count exceptional set. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {γ M p d L w r K H S T : ℝ} {n : ℕ} {X : Fin n → ℝ}
  {D : Bins} {Z : Finset ℝ} {F C : ℝ → ℝ}

private theorem sandwich {B Q N x y a b c : ℝ}
    (hb : 0 ≤ B) (hq : 0 ≤ Q) (hn : 0 ≤ N)
    (hp : p ∈ Icc (1:ℝ) 2) (ha : a ≤ 1/32) (hb' : b ≤ 1/32) (hc : c ≤ 1)
    (ht : 0 ≤ T) (hN : N ≤ 3/4*Q+1+T) (hy : |y| ≤ (1+B+Q)/32+S)
    (hx : |x-(B-N+p*Q+y)| ≤ a*N + |p| *(b*Q+c))
    (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) :
    (B+N)/8-6-2*T-S ≤ x ∧ x ≤ 3*(B+Q)+4+S := by
  rw [abs_of_pos (show 0 < p by linarith [hp.1])] at hx
  have h1 := mul_le_mul_of_nonneg_right ha hn
  have h2 := mul_le_mul_of_nonneg_right hb' hq
  have h3 := mul_le_mul_of_nonneg_right hp.2 (show 0 ≤ b*Q+c by positivity)
  constructor <;> linarith only [hb,hq,hn,h1,h2,h3,hc,hN,ht,(abs_le.mp hx).1,
    (abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2,
    mul_le_mul_of_nonneg_right hp.1 hq,mul_le_mul_of_nonneg_right hp.2 hq]

set_option maxHeartbeats 800000 in
theorem Model.sandwich (h : Model f g γ M) (geom : Geometry f γ K H Z)
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hl : 1 ≤ L) (hg : 1 ≤ log L)
    (hid : (n:ℝ) = d^3*L) (hp : p ∈ Icc (1:ℝ) 2)
    (hx : ∀ i, X i ∈ Ico (0:ℝ) 1) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hb : Budgets f X h.a h.A w L d S) (hs : ScoreOK f X w h.A r F C)
    (hf : F γ*r ≤ 1/32) (hc : C γ*r ∈ Icc (0:ℝ) (1/32)) (ha : h.A^γ/d ≤ 1)
    (hsmall : crossRate L*centeredCost h.a h.A K H Z 1 (1/h.v) ≤ 1/32)
    (hsmall' : crossRate L*(4*globalFactor h.a h.A*(K+1)*Z.card+2*h.A) ≤ 1)
    (hD : Valid w D)
    (hN : fluctuation γ f X d L D ≤ 3/4*tally γ f d D + 1 + T) :
    let x := (baseline γ f X - criterion γ (p*L) X D)/(d*L)
    let B := Bias.scaledBias f γ d D
    let N := fluctuation γ f X d L D
    (B+N)/8-6-2*T-S ≤ x ∧ x ≤ 3*(B+tally γ f d D)+4+S := by
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  have hA := h.A_pos
  have hB : 0 ≤ Bias.scaledBias f γ d D := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun e he => nonneg_gap geom h.dens.cont h.power _ (hD.1.proper e he))
  obtain ⟨hQ,hm,_,hN'⟩ := measures h.dens.cont h.v_pos h.weights hd' hD.1 X hl'
  have hP : 1 ≤ 1+S := by linarith
  have hq := global_budget hP h.dens hn h.a_pos hA hd' hl' hg hid hb.2
  have hy := centered_budget hP hb.1 hq h.dens hn h.means h.a_pos hA hd hl hg hid hx hD h.power geom
  apply Fast.sandwich hB hQ hN' hp hf hc.2 ha hT hN _
    (score_error h.dens.cont h.power hD hd' hl' hid hs.1 hs.2 p) hc.1 (by positivity)
  refine hy.trans ?_
  rw [add_sub_cancel_left,mul_add]
  refine add_le_add ?_ (by linarith only [mul_le_mul_of_nonneg_right hsmall' hS])
  have hle := simplify_cost (Z := Z) h.a_pos hA geom.k geom.h h.v_pos hB hQ hm
  refine (mul_le_mul_of_nonneg_left hle (show 0 ≤ crossRate L from sqrt_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ 1 + Bias.scaledBias f γ d D + tally γ f d D by positivity)]

theorem Model.loss_dom (h : Model f g γ M) (hk : ∀ x ∈ Icc (0:ℝ) 1, f x^(1:ℝ)/f x^γ < K)
    (hn : 2 ≤ n) (hd : 0 < d) (hl : 0 < L) (hid : (n:ℝ) = d^3*L)
    (hr : r ≤ 1/2) (hx : Relative f X w r) (hD : Valid w D) :
    d^2*histLoss f X D ≤ K*(Bias.scaledBias f γ d D + fluctuation γ f X d L D) := by
  have hb := (realized_bound h.dens h.means h.a_pos hn zero_le_one (K := 0) le_rfl
    (by intros; simp) hr hx hD hd hl hid).2.2
  rw [realized_one h.dens.cont hD.1,add_zero,one_mul] at hb
  refine hb.trans ?_
  rw [mul_add]
  apply add_le_add
  · unfold Bias.scaledBias total
    rw [mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have ho : Bias.Inside e := hD.1.proper e he
    have hnn : 0 ≤ Bias.gap f (Bias.mix K (-1) (Bias.phi γ) (Bias.phi 1)) e := by
      have hc : Continuous (Bias.mix K (-1) (Bias.phi γ) (Bias.phi 1) ∘ f) :=
        ((continuous_const.mul (Bias.phi_cont h.power)).add
          (continuous_const.mul (Bias.phi_cont zero_le_one))).comp h.dens.cont
      rw [← Bias.centered h.dens.cont hc ho (Bias.mix K (-1) (Bias.psi γ) (Bias.psi 1))]
      obtain ⟨x,hx',hx''⟩ := Bias.avg_attained h.dens.cont ho
      rw [← hx'']
      have sub := Icc_subset_Icc ho.1 ho.2.2
      apply intervalIntegral.integral_nonneg ho.2.1.le
      intro y hy
      refine Bias.support_mix h.regular h.power zero_le_one sub (convex_Icc _ _) ?_
        hy (Ioo_subset_Icc_self hx')
      intro z hz
      simp only [Bias.ratio,neg_one_mul,neg_div]
      linarith [hk z (sub hz)]
    rw [Bias.gap_mix h.dens.cont h.power zero_le_one] at hnn
    linarith
  unfold fluctuation noise
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (mul_pos hd hl).le
  apply Finset.sum_le_sum
  intro e he
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ho := hD.1.proper e he
  obtain ⟨x,hx',hx''⟩ := Bias.avg_attained h.dens.cont ho
  have hm := Icc_subset_Icc ho.1 ho.2.2 (Ioo_subset_Icc_self hx')
  change Bias.avg f e^1 ≤ K * Bias.avg f e^γ
  rw [← hx'']
  exact ((div_lt_iff₀ (rpow_pos_of_pos (h.regular.pos x hm) γ)).mp (hk x hm)).le

variable {u b : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap u
local notation "δ" => countScale (Fast.gap u)
local notation "μ" => iidLaw (densLaw f)

set_option maxHeartbeats 1400000 in
theorem Model.envelope (h : Model f g γ M) (hw : Dense u) (hb : Margin u b)
    (hE : FittedRows f γ u b E) :
    ∃ W B C : ℝ, 0 < W ∧ 0 < B ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∃ (R : (Fin n → ℝ) → ℝ) (A : Set (Fin n → ℝ)),
        (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧ (∫ X, R X ∂μ n) ≤ C/Λ n ∧
        (μ n).real A ≤ B/n^2 ∧
        ∀ᵐ X ∂μ n, X ∉ A → (δ n)^2*histLoss f X (E n X) ≤ W+R X := by
  have := h.dens.prob
  obtain ⟨K,H,Z,hgeom⟩ := h.geometry
  obtain ⟨F,C,B,hfc,hB,hsc⟩ := hw.score_bound h.dens h.means h.a_pos h.A_pos
  obtain ⟨c,B',hc,hB',hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  obtain ⟨P,hP,hp⟩ := hw.budgets h.dens h.means h.a_pos h.A_pos
  obtain ⟨Q,hQ,hq⟩ := h.noise_budget hw
  obtain ⟨U,hU,hu⟩ := h.domination 1
  have hW := ceiling_pos h.positive
  have hcr : Tendsto (fun n => crossRate (Λ n)) atTop (𝓝 0) := by
    simpa [crossRate] using (log_ratio hw.gap_top).sqrt
  have small (x y : ℝ) (hy : 0 < y) :
      ∀ᶠ n in atTop, x*relativeRate u n ≤ y ∧ crossRate (Λ n)*x ≤ y := by
    have h1 := hw.relative_zero.const_mul x
    have h2 := hcr.mul_const x
    rw [mul_zero] at h1
    rw [zero_mul] at h2
    exact (h1.eventually (ge_mem_nhds hy)).and (h2.eventually (ge_mem_nhds hy))
  refine ⟨U*(24*ceilingCost M+160),B+B',16*U*(P+Q),by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hp,hq,hsc,hrel,hE,h.upper hw,eventually_ge_atTop 2,
    hw.gap_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_ge_atTop (h.A^γ)),
    hb.pos,hb.zero.eventually (ge_mem_nhds zero_lt_one),
    hw.draft_zero.eventually (ge_mem_nhds zero_lt_one),
    small (F γ) (1/32) (by norm_num),small (C γ) (1/32) (by norm_num),
    small c (1/2) (by norm_num),
    small (centeredCost h.a h.A K H Z 1 (1/h.v)) (1/32) (by norm_num),
    small (4*globalFactor h.a h.A*(K+1)*Z.card+2*h.A) 1 one_pos]
    with n hp hq hsc hrel hfit hupper hn hl hg hd ha hb₁ hb₂ he hf hc' hr hs hs'
  obtain ⟨S,hS,hi,hm,hsx⟩ := hp
  obtain ⟨T,hT,hj,ht,htx⟩ := hq
  let A := {X : Fin n → ℝ | ¬ ScoreOK f X (u n) h.A (relativeRate u n) F C} ∪
    {X | ¬ Relative f X (u n) (c*relativeRate u n)}
  have hst : Integrable (fun X => S X+T X) (μ n) := hi.add hj
  refine ⟨fun X => 16*U*(S X+T X),A,fun X => mul_nonneg (by positivity)
    (add_nonneg (hS X) (hT X)),hst.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul,integral_add hi hj,mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add hm ht) (by positivity)
  · rw [add_div]
    exact (measureReal_union_le _ _).trans (add_le_add hsc hrel)
  filter_upwards [hsx,htx,hfit,h.dens.reg n] with X hsx htx hD hx hgood
  simp only [A,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hgood
  let p := 1+b n
  have hpr : p ∈ Icc (1:ℝ) 2 := ⟨by unfold p; linarith,by unfold p; linarith⟩
  have hl' : 0 < Λ n := by linarith
  have hd' : 0 < δ n := by linarith
  have hid := scale_identity n hl'
  have bound := fun D (hD : Valid (u n) D) => h.sandwich hgeom hn hd hl hg hid hpr
    (fun i => Ioo_subset_Ico_self (hx.mem i)) (hS X) (hT X) hsx hgood.1 hf.1
    ⟨mul_nonneg (hfc γ).2 (sqrt_nonneg _),hc'.1⟩ ((div_le_one hd').mpr ha)
    hs.2 hs'.2 hD (htx D hD)
  obtain ⟨a,D,hv,hshort,hopt,h1,h2⟩ := hupper p hpr
  have hq' := (measures h.dens.cont h.v_pos h.weights hd' hv.1 X hl').1
  have eq : tally γ f (δ n) D = Bias.priceCount f γ (Λ n) (δ n) D := by
    rw [tally_eq f γ (Λ n),shortCount,hshort]; simp [total]
  rw [← eq] at h1
  have cost : Bias.scaledBias f γ (δ n) D + tally γ f (δ n) D ≤ ceilingCost M + 3 := by
    have he' := draft_nn u n
    linarith only [hopt,benchmark_le h.positive hpr.1 hpr.2,(abs_le.mp h2).2,
      mul_le_mul_of_nonneg_left (abs_le.mp h1).2 (show 0 ≤ p by linarith [hpr.1]),
      mul_le_mul_of_nonneg_right hpr.2 he',mul_le_mul_of_nonneg_right hpr.1 hq',he]
  refine (h.loss_dom hu hn hd' hl' hid hr.1 hgood.2 hD.valid).trans ?_
  rw [show U*(24*ceilingCost M+160)+16*U*(S X+T X) =
    U*(24*ceilingCost M+160+16*(S X+T X)) by ring]
  apply mul_le_mul_of_nonneg_left _ hU.le
  have hcmp : criterion γ (p*Λ n) X D ≤ criterion γ (p*Λ n) X (E n X) + 1 := hD.bound D hv
  have h₁ := (bound _ hD.valid).1
  have h₂ := (bound D hv).2
  have h₃ := div_le_div_of_nonneg_right hcmp (mul_pos hd' hl').le
  have h₄ := one_div_le_one_div_of_le one_pos (one_le_mul_of_one_le_of_one_le hd hl)
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,cost]

end OracleCount.Penalised.Extreme.Fast
