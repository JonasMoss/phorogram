module
public import Penalised.FastEscape
import Mathlib.Tactic

/-! Optimality among all deterministic nonnegative price sequences. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

variable {ε : ℕ → ℝ}

/-- Any price sequence with upper limit at most half the critical price
has diverging scaled expected loss. -/
theorem Model.expected_escape (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n) (hlo : ∀ r : ℝ, 1/2 < r → ∀ᶠ n in atTop, p n ≤ r)
    (he : PriceRows f α w p E) (hm : LightMix w ε)
    (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n)) :
    Tendsto (fun n => (d n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n) atTop atTop := by
  have := h.dens.prob
  have ht := probFilter_fst μ
  have hh := h.loss_escape hw hg le_rfl (ht.eventually hp)
    (fun r hr => ht.eventually (hlo r hr)) he hm
  refine tendsto_atTop.mpr fun c => ?_
  exact (expected_of_floor h hg he hm hpos hi (lt_add_one c)
    (hh.eventually (eventually_gt_atTop _))).mono fun _ hz => hz.le

/-- A bad subsequence would have to remain below every price strictly
above half. On precisely such subsequences the scaled loss diverges. -/
theorem Model.universal_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    {c : ℝ} (hc : c < allocation f g γ/2) :
    letI := h.dens.prob
    ∀ᶠ z in probFilter μ, c < (d z.1)^2 * powerLoss γ (ε z.1) f z.2 (E z.1 z.2) := by
  have := h.dens.prob
  let good := fun z : Σ n, Fin n → ℝ =>
    c < (d z.1)^2 * powerLoss γ (ε z.1) f z.2 (E z.1 z.2)
  let F := probFilter μ ⊓ 𝓟 {z | ¬ good z}
  have hl : F ≤ probFilter μ := inf_le_left
  have hbad : ∀ᶠ z in F, ¬ good z :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
  have hlo : ∀ r : ℝ, 1/2 < r → ∀ᶠ z in F, p z.1 ≤ r := by
    intro r hr
    let q := fun n => max r (p n)
    let price := fun n => r*Λ n
    let D := powerEstimator α w price
    let P : Fit := fun n => if r ≤ p n then E n else D n
    have hprice : ∀ᶠ n in atTop, 0 ≤ price n := by
      filter_upwards [hw.gap_top.eventually (eventually_ge_atTop 0)] with n hn
      exact mul_nonneg (by linarith) hn
    have hP : PriceRows f α w q P := by
      filter_upwards [he,powerEstimator_rows h.power hw hprice] with n hn hd
      filter_upwards [hn] with X hx
      by_cases hz : r ≤ p n
      · simpa only [P,q,ite_eq_left hz,max_eq_right hz] using hx
      simpa only [P,q,ite_eq_right hz,max_eq_left (le_of_not_ge hz),D,price] using hd.2 X
    have hh := h.half_floor hw hg hr (Eventually.of_forall fun n => le_max_left r (p n))
      hP hm hpos hc
    filter_upwards [hh.filter_mono hl,hbad] with z hz hb
    by_contra! hlt
    exact hb (by simpa only [P,ite_eq_left hlt.le] using hz)
  have ht := h.loss_escape hw hg hl (((probFilter_fst μ).eventually hp).filter_mono hl) hlo he hm
  exact (eventually_inf_principal.mp (ht.eventually (eventually_gt_atTop c))).mono
    fun _ hi => Classical.byContradiction fun hbad => hbad (hi hbad)

theorem Model.expected_universal_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n))
    {c : ℝ} (hc : c < allocation f g γ/2) :
    ∀ᶠ n in atTop, c < (d n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n := by
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  exact expected_of_floor h hg he hm hpos hi hy (h.universal_floor hw hg hp he hm hpos hy')

end OracleCount.Penalised.Extreme.Fast
