module
public import Penalised.FastAttainedNoise
import Mathlib.Tactic

/-! The realised long-bin loss converges in probability on either side of the transition, without a margin hypothesis. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedProbability
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ α M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)
def longLoss (γ : ℝ) (f : ℝ → ℝ) (E : Fit) (w : ℕ → ℝ)
    (n : ℕ) (X : Fin n → ℝ) :=
  powerLoss γ (mix γ n) f X (longs (E n X) (splitAt (countScale (Fast.gap w) n) (Fast.gap w n)))

theorem cut (d L : ℝ) : d⁻¹/L^6 = splitAt d L := by
  simp [splitAt,div_eq_mul_inv,mul_comm]

variable (H : MarkedCell.Model f g b U T) (m : Model f g α M) (hg : 0 ≤ γ)
    (hw : Dense w) (reg : Regime atTop id (Fast.gap w) (fun i => (countScale (Fast.gap w) i)⁻¹) w)
    (hp : Tendsto p atTop (𝓝 1)) (he : PriceRows f α w p E)
include H m hg hw reg hp he

theorem limit :
    ConvergesProb μ (fun i X => (δ i)^2 * longLoss γ f E w i X)
      (allocation f g γ/2) := by
  have := m.dens.prob
  rw [convergesProb_iff]
  have ht := probFilter_fst μ
  have hn := probFilter_ae μ he
  obtain ⟨s,t,hs,ht',hsc,hco⟩ := m.events hw (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨⟨C,_,hc⟩,hcost⟩ := m.above (p := p) hw ht (hp.comp ht) hs ht' hsc hco hn
  have hd := hw.scales.count_top.comp ht
  have hL := hw.gap_top.comp ht
  have hbias := (m.long_transfer hg hd (hn.mono fun _ hx => hx.valid.1) hL hc hcost).1
  have hu := H.pos.trans_le H.ordered
  obtain ⟨B,hB,hlo⟩ := LocateProjection.loss H hg
  obtain ⟨A,hA,hhi⟩ := AttainedCell.upper H hg
  obtain ⟨F,_,hgt⟩ := ShapeHeight.eventual_dens reg H.pos hu 1
  let K := ShapeHeight.coeff b U 1
  have hgood : ∀ᶠ z in probFilter μ, ShapeHeight.Heights f z.2 (w z.1) b U K := by
    change Tendsto (fun i => (μ i).real {X | ¬ ShapeHeight.Heights f X (w i) b U K}) atTop (𝓝 0)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      ((tendsto_const_nhds (x := F)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [hgt] with i hi
    obtain ⟨h₁,h₂⟩ := hi H.dens H.slopes
    simp only [pow_one,id_eq] at h₁
    refine le_trans (measureReal_mono ?_) h₁
    exact fun X h => by_contra fun h' => h (h₂ X h')
  have h₁ := hbias.sub (((tendsto_const_nhds (x := B)).div_atTop hL).mul_const C)
  have h₂ := hbias.add ((AttainedNoise.zero hw A C b U).comp ht)
  rw [zero_mul,sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hn,hc,ht.eventually (eventually_ge_atTop 2),ht.eventually reg.pos,
      ht.eventually reg.cube,hL.eventually (eventually_ge_atTop 1)] with z hf hcard hnum hv hcube hl
    have hh := hlo hnum hv hl hcube hf.valid.1 z.2
    rw [inv_inv,cut,inv_mul_eq_div] at hh
    have herr := mul_le_mul_of_nonneg_left hcard
      (div_nonneg hB (zero_le_one.trans hl))
    apply sub_le_iff_le_add.mpr
    refine le_trans hh ?_
    exact add_le_add le_rfl herr
  filter_upwards [hn,hc,ht.eventually (eventually_ge_atTop 2),
    hd.eventually (eventually_gt_atTop 0),hL.eventually (eventually_ge_atTop 1),
    hgood,AttainedNoise.good H hw] with z hf hcard hnum hd' hl hx hy
  have hl' := zero_lt_one.trans_le hl
  exact (hhi hnum hd' hl' (scale_identity z.1 hl') hf.valid hx).trans (add_le_add le_rfl
    (AttainedNoise.rate H.pos hu hd' hl hA.le hf.valid hy hcard))

end OracleCount.Penalised.Extreme.Fast.AttainedProbability
