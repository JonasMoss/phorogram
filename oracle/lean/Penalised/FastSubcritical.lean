module
public import Penalised.FastSaturation
import Mathlib.Tactic

/-! Subcritical selection given empirical competitors with asymptotically optimal cost. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {γ M S T : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "err" => Bias.draftRate w

/-- Arbitrarily close comparison partitions, with uniformly bounded bias and count.
The partition may depend on the data and the requested precision. -/
def MatchingShorts (f : ℝ → ℝ) (γ : ℝ) (w : ℕ → ℝ) (M q : ℝ)
    (l : Filter (Σ n : ℕ, Fin n → ℝ)) :=
  ∃ W : ℝ, 0 < W ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l,
    ∃ P, Valid (w z.1) P ∧ sizeTerm γ f (countScale (Fast.gap w) z.1) P ≤ W ∧
      proxy γ q f z.2 (countScale (Fast.gap w) z.1) (Fast.gap w z.1) P ≤ Price.benchmark (M^3/12) q + ε

private def boundSize (A q W : ℝ) := 2*(|A|+4+W)/(q-1/2)

private theorem size_control {q B Q N A W e : ℝ} (hq : 1/2 < q) (hq' : q < 1)
    (hW : 0 < W) (he' : e ≤ (q-1/2)/4)
    (hb : 0 ≤ B) (ht : 0 ≤ Q)
    (hn : N ≤ Q/2 + e*(1+Q))
    (hc : B-N+q*Q ≤ A + e + e*(1+B+Q+W) + e) :
    B + Q ≤ boundSize A q W := by
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  have h1 : e ≤ 1 := by linarith
  have h2 : 0 ≤ 1-e-(q-1/2)/2 := by linarith
  have h3 : 0 ≤ (q-1/2)/2-2*e := by linarith
  linarith only [hn,hc,le_abs_self A,mul_nonneg h2 hb,mul_nonneg h3 ht,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4+W by positivity)]

private theorem close_control {q B Q N A W e K U : ℝ} (hq : 1/2 < q) (hq' : q < 1)
    (hW : 0 < W) (he : 0 ≤ e)
    (hb : 0 ≤ B) (ht : 0 ≤ Q) (hk : B+Q ≤ K)
    (hn : N ≤ Q/2 + e*(1+Q)) (hs : N ≤ Q-U + e*(1+Q))
    (hc : B-N+q*Q ≤ A + e + e*(1+B+Q+W) + e)
    (hl : A - e ≤ B + (2*q-1)*U) :
    |B+(2*q-1)*U-A| ≤ (3*K+6+W)*e ∧
    |q*Q-N-(2*q-1)*U| ≤ (3*K+6+W)*e := by
  have hK : 0 ≤ K := by linarith
  have hcost : B-N+q*Q ≤ A + (3+K+W)*e := by
    linarith only [hc,mul_le_mul_of_nonneg_left hk he]
  have hch : -(1+K)*e ≤ q*Q-N-(2*q-1)*U := by
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 2-2*q by linarith),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*q-1 by linarith),
      mul_le_mul_of_nonneg_right (show Q ≤ K by linarith) he]
  have h1 : 0 ≤ K*e := by positivity
  have h2 : 0 ≤ W*e := by positivity
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [hl,hcost,hch,h1,h2,he]

variable {q : ℝ}
local notation "μ" => iidLaw (densLaw f)

set_option maxHeartbeats 1400000 in
theorem Model.subcritical_cost (h : Model f g γ M) (hw : Dense w)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hq : 1/2 < q) (hq' : q < 1)
    (hp : Tendsto (fun z => p z.1) l (𝓝 q)) (he : PriceRows f γ w p E)
    (hm : MatchingShorts f γ w M q l) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ z in l, ((E z.1 z.2).card:ℝ)/scale z.1 ≤ C) ∧
    Tendsto (fun z => Bias.scaledBias f γ (scale z.1) (E z.1 z.2) +
      (2*q-1)*Bias.priceCount f γ (Λ z.1) (scale z.1) (E z.1 z.2)) l
        (𝓝 (Price.benchmark (M^3/12) q)) ∧
    Tendsto (fun z => charge (densLaw f) z.2 (E z.1 z.2) (scale z.1) (Λ z.1) q
      (powerWeight f γ)) l (𝓝 0) := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  have hD := (probFilter_ae μ he).filter_mono hl
  obtain ⟨S,T,hS,hT,hsc,hco⟩ := h.events hw (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨W,hW,hmatch⟩ := hm
  let A := Price.benchmark (M^3/12) q
  let K := boundSize A q W
  have hK : 0 < K := div_pos (by positivity) (sub_pos.mpr hq)
  have hkcap : K ≤ cap K := by unfold cap; linarith
  let C := 3*K+6+W
  have hC : 0 < C := by unfold C; positivity
  let B := fun z : Σ n : ℕ, Fin n → ℝ => Bias.scaledBias f γ (scale z.1) (E z.1 z.2) +
    (2*q-1)*Bias.priceCount f γ (Λ z.1) (scale z.1) (E z.1 z.2)
  let H := fun z : Σ n : ℕ, Fin n → ℝ =>
    charge (densLaw f) z.2 (E z.1 z.2) (scale z.1) (Λ z.1) q (powerWeight f γ)
  let R := S+T+1
  let r := fun z : Σ n : ℕ, Fin n → ℝ => R*err z.1 + |p z.1-q|
  have hr : Tendsto r l (𝓝 0) := by
    simpa [Function.comp_def,r] using
      (((hw.draft_zero.const_mul R).comp ht).add (hp.sub_const q).abs)
  have hall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ z in l,
      ((E z.1 z.2).card:ℝ)/scale z.1 ≤ K/h.v ∧ |B z - A| < δ ∧ |H z| < δ := by
    let e := min ((q-1/2)/4) (δ/(2*C))
    have he₀ : 0 < e := lt_min (by linarith) (by positivity)
    have he' : C*e < δ := by
      have hi := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
        (show e ≤ δ/(2*C) from min_le_right _ _)
      linarith
    filter_upwards [hsc.filter_mono hl,hco.filter_mono hl,hD,hmatch e he₀,
      ht.eventually (h.lower hw hK),ht.eventually hw.rate_bounds,
      ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
      ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0)),
      hp.eventually (Icc_mem_nhds (by linarith : 0 < q) hq'),
      hr.eventually (ge_mem_nhds he₀)] with z hs hc hd hu hlow hrate hL hd' hprice hsmall
    obtain ⟨P,hP,hsize,hcost⟩ := hu
    let D := E z.1 z.2
    have hn := draft_nn w z.1
    have hle (t : ℝ) (ht : t ≤ R) : t*err z.1 ≤ e :=
      (mul_le_mul_of_nonneg_right ht hn).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans hsmall)
    have herr : err z.1 ≤ e := by simpa using hle 1 (by unfold R; linarith)
    have hnn (F : Bins) (hF : FreePartition F) : 0 ≤ Bias.scaledBias f γ (scale z.1) F := by
      obtain ⟨_,_,_,hgeom⟩ := h.geometry
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i hi =>
        nonneg_gap hgeom h.dens.cont h.power i (hF.proper _ hi))
    obtain ⟨hQ,hcard,_,_⟩ := measures h.dens.cont h.v_pos h.weights hd' hd.valid.1 z.2 hL
    have hQ' := (measures h.dens.cont h.v_pos h.weights hd' hP.1 z.2 hL).1
    have hB := hnn D hd.valid.1
    have hcmp := move_price hd' hL hprice ((add_le_add
      (mul_le_mul_of_nonneg_right (show S ≤ R by unfold R; linarith) hn)
        (le_refl |p z.1-q|)).trans hsmall) hs hd hP hB hQ (hnn P hP.1) hQ'
    have hobj := hcmp.trans (add_le_add (add_le_add hcost
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsize) he₀.le)) (hrate.2.trans herr))
    unfold proxy sizeTerm at hobj
    obtain ⟨hz,had⟩ := power_weights h.dens.cont hd.valid.1 h.J_nn
      (fun x hx => ⟨h.v_pos.le.trans (h.weights _ hx).1,(h.weights _ hx).2⟩) h.lip
    have hnoise : fluctuation γ f z.2 (scale z.1) (Λ z.1) D ≤
        Price.noiseCap 1 (Bias.priceCount f γ (Λ z.1) (scale z.1) D)
        (shortCount f γ (Λ z.1) (scale z.1) D) + e*(1+tally γ f (scale z.1) D) :=
      (hc D hd.valid _ hz had 1).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hrate.1 hT).trans (hle T (by unfold R; linarith)))
          (add_nonneg zero_le_one hQ)))
    simp only [Price.noiseCap,lt_self_iff_false,↓reduceIte] at hnoise
    have hn₁ := hnoise.trans (add_le_add (min_le_right _ _) le_rfl)
    have hn₂ := hnoise.trans (add_le_add (min_le_left _ _) le_rfl)
    rw [← tally_eq] at hn₁
    rw [show shortCount f γ (Λ z.1) (scale z.1) D =
      tally γ f (scale z.1) D - Bias.priceCount f γ (Λ z.1) (scale z.1) D by
        rw [tally_eq f γ (Λ z.1),add_sub_cancel_left]] at hn₂
    have hbound := size_control hq hq' hW (show e ≤ (q-1/2)/4 from min_le_left _ _)
      hB hQ hn₁ hobj
    have hcard' : (D.card:ℝ)/scale z.1*h.v ≤ K := hcard.trans
      ((le_add_of_nonneg_left hB).trans hbound)
    obtain ⟨hpos,hlo⟩ := hlow D hd.valid.1 (hcard'.trans hkcap)
      (((le_add_of_nonneg_right hQ).trans hbound).trans hkcap)
    have hA : 0 < M^3/12 := by have := h.positive; positivity
    have ht' : 0 < 2*q-1 := by linarith
    have hgap := Price.long_gap hA ht' hpos
    have haux := (show 0 ≤ (2*q-1)*(Bias.priceCount f γ (Λ z.1) (scale z.1) D -
      Price.root (M^3/12) (2*q-1))^2/Bias.priceCount f γ (Λ z.1) (scale z.1) D
      by positivity).trans hgap
    rw [div_mul_eq_div_div] at hlo
    have hlow' : A-e ≤ B z := by
      unfold A B Price.benchmark Price.effective
      rw [ite_eq_left hq']
      unfold D at haux hlo
      linarith only [hlo,haux,herr]
    obtain ⟨hb,hh⟩ := close_control hq hq' hW he₀.le hB hQ hbound hn₁ hn₂ hobj hlow'
    exact ⟨(le_div_iff₀ h.v_pos).mpr hcard',hb.trans_lt he',hh.trans_lt he'⟩
  exact ⟨⟨K/h.v,div_pos hK h.v_pos,(hall 1 one_pos).mono fun _ hz => hz.1⟩,
    Metric.tendsto_nhds.mpr fun δ hδ => (hall δ hδ).mono fun _ hz => by
      rw [Real.dist_eq]; exact hz.2.1,
    Metric.tendsto_nhds.mpr fun δ hδ => (hall δ hδ).mono fun _ hz => by
      rw [Real.dist_eq,sub_zero]; exact hz.2.2⟩

theorem subcritical_slope (hm : 0 < M) (hq : q < 1) {s : ℝ}
    (hs : 0 < s) (he : 2*q-1 = s^3) :
    Price.benchmark (M^3/12) q = s^2*(3*target M/2) := by
  have hA : 0 < M^3/12 := by positivity
  have ht : s*Price.root (M^3/12) (s^3) = target M := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    dsimp only
    rw [mul_pow,Price.root_cube hA (by positivity : 0 < s^3),target,Price.root_cube hA one_pos]
    field_simp
  unfold Price.benchmark Price.effective
  rw [ite_eq_left hq,he,← ht]
  ring

/-- A matching empirical competitor implies saturation and determines the projection
bias and weighted long count for every nonnegative evaluation power. -/
theorem Model.subcritical {α s : ℝ} (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto (fun z => p z.1) l (𝓝 q)) (he : PriceRows f α w p E)
    (hm : MatchingShorts f α w M q l) :
    Tendsto (fun z => charge (densLaw f) z.2 (E z.1 z.2) (scale z.1) (Λ z.1) q
      (powerWeight f α)) l (𝓝 0) ∧
    Tendsto (fun z => Bias.scaledBias f γ (scale z.1) (E z.1 z.2)) l
      (𝓝 (s^2*(allocation f g γ/2))) ∧
    Tendsto (fun z => Bias.priceCount f γ (Λ z.1) (scale z.1) (E z.1 z.2)) l
      (𝓝 (allocation f g γ/s)) := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  obtain ⟨⟨K,_,hc⟩,hcost,hcharge⟩ := h.subcritical_cost hw hl hq hq' hp he hm
  rw [subcritical_slope h.positive hq' hs heff,heff] at hcost
  exact ⟨hcharge,h.long_transfer_scaled hg (hw.scales.count_top.comp ht)
    (((probFilter_ae μ he).filter_mono hl).mono fun _ hz => hz.valid.1)
    (hw.gap_top.comp ht) hc s hs hcost⟩

end OracleCount.Penalised.Extreme.Fast
