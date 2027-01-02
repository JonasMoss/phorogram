module
public import Penalised.FastUniversal
import Mathlib.Tactic

/-! A strict expected-risk gap for every nonunit limiting price ratio. Diverging price ratios force diverging risk by the supporting-line inequalities at all positive scales. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedSeparation
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ α M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

variable {ε : ℕ → ℝ}
variable (m : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) (ha : 0 < allocation f g γ)
    (he : PriceRows f α w p E) (hm : LightMix w ε)
    (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X))
      (iidLaw (densLaw f) n))
include m hw hg ha he hm hpos hi

theorem overpriced (hp : Tendsto p atTop atTop) :
    Tendsto (fun n => (δ n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n) atTop atTop := by
  have := m.dens.prob
  have ht := probFilter_fst μ
  have hn := probFilter_ae μ he
  have hq := m.overprice hw le_rfl (hp.comp ht) hn
  have hx : Tendsto (fun x : ℝ => 3*x^2*allocation f g γ) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0:ℝ)<3)).atTop_mul_const ha
  refine tendsto_atTop.mpr fun c => ?_
  obtain ⟨x,hx',hx''⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hx.eventually (eventually_gt_atTop (2*(c+1))))).exists
  have hb := m.escape_support hg (hw.scales.count_top.comp ht)
    (hn.mono fun _ hz => hz.valid.1) hq hx' hx''
  refine (expected_of_floor m hg he hm hpos hi (lt_add_one c) ?_).mono fun _ h => h.le
  filter_upwards [hb,hn,ht.eventually hm.valid,ht.eventually hpos] with z hz hv hm' hp'
  exact hz.trans_le (m.projection_floor hg hm' hp' hv.valid.1 _).2

theorem separated (hnn : ∀ᶠ n in atTop, 0 ≤ p n)
    (hp : Tendsto p atTop atTop ∨ ∃ q ≠ (1:ℝ), Tendsto p atTop (𝓝 q)) :
    ∃ c > allocation f g γ/2, ∀ᶠ n in atTop,
      c < (δ n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n := by
  have := m.dens.prob
  rcases hp with hp|⟨q,hq,hp⟩
  · exact ⟨_,lt_add_one _,(overpriced m hw hg ha he hm hpos hi hp).eventually
      (eventually_gt_atTop _)⟩
  rcases le_or_gt q (1/2) with hl|hl
  · have ht := m.expected_escape hw hg hnn (fun _ hr =>
      hp.eventually (ge_mem_nhds (hl.trans_lt hr))) he hm hpos hi
    exact ⟨_,lt_add_one _,ht.eventually (eventually_gt_atTop _)⟩
  have ha' : 0 < allocation f g γ/2 := by positivity
  rcases lt_or_gt_of_ne hq with hq|hq
  · let s := (2*q-1)^(1/3:ℝ)
    have h : 0 < 2*q-1 := by linarith
    have hs : 0 < s := by unfold s; positivity
    have h₃ : 2*q-1 = s^3 := by
      unfold s
      rw [← rpow_mul_natCast h.le]
      norm_num
    have hgap := lt_mul_of_one_lt_right ha'
      ((show (1:ℝ) < 3 by norm_num).trans_le (subcritical_factor hs))
    obtain ⟨c,hc,hc'⟩ := exists_between hgap
    exact ⟨c,hc,m.expected_subcritical_floor hw hg hl hq hs h₃ hp he hm hpos hi hc'⟩
  let s := q^(1/3:ℝ)
  have hs : 1 < s := one_lt_rpow hq (by norm_num)
  have h₃ : s^3 = q := by
    unfold s
    rw [← rpow_mul_natCast (by linarith : 0 ≤ q)]
    norm_num
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_mul_of_one_lt_left ha'
    (one_lt_pow₀ hs (by decide : 2 ≠ 0)))
  obtain ⟨y,hy,hy'⟩ := exists_between hc'
  refine ⟨c,hc,expected_of_floor m hg he hm hpos hi hy ?_⟩
  have ht := probFilter_fst μ
  have hb := m.bias_fixed hw hg le_rfl hs.le (by rw [h₃]; exact hp.comp ht) he
  filter_upwards [hb.eventually (lt_mem_nhds hy'),probFilter_ae μ he,
    ht.eventually hm.valid,ht.eventually hpos] with z hz hv hm' hp'
  exact hz.trans_le (m.projection_floor hg hm' hp' hv.valid.1 _).2

end OracleCount.Penalised.Extreme.Fast.AttainedSeparation
