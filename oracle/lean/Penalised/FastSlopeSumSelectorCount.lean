module
public import Penalised.FastSlopeSumSelector
import Mathlib.Tactic

/-! Surcharge secants for the tile pressure via the selected short counts.
See oracle/notes/response-pressure.md, Integration and the remaining long-only target. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSelector
open MeasureTheory Filter Set ShapeReplace SlopeSumBounds SlopeSumFit SlopeSumMarked
  SlopeSumTrial SlopeSumOffer OuterCode
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ}
  {w α γ h L K p v q x δ : ℝ} {fit : (Fin n → ℝ) → Bins}

def number (h L : ℝ) (D : Bins) : ℝ := (shorts D (h/L^6)).card

theorem fee_sum (h L q : ℝ) (D : Bins) :
    ∑ e ∈ D, fee h L q e = number h L D * q := by
  unfold fee number shorts
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem number_nonneg (h L : ℝ) (D : Bins) : 0 ≤ number h L D := Nat.cast_nonneg _

theorem Pick.count_meas (r : Pick μ f α γ w h L K p v q x δ fit) :
    Measurable fun Y => number h L (fit Y) := by
  obtain ⟨c,hc,rfl⟩ := r.coded
  have hs := sum_meas hc (g := fun _ => fee h L 1) (fun _ he =>
    Measurable.ite (measurableSet_le (he.snd.sub he.fst) measurable_const)
      measurable_const measurable_const)
  simpa only [fee_sum,mul_one] using hs

theorem count_bound (J : Site n k f α γ w h L p v x) {D : Bins}
    (hD : Feasible w x (x+tileWidth h L) D) :
    number h L D ≤ tileWidth h L/w := by
  have hl : 0 < L := by linarith [J.safe.level]
  have hs := Finset.sum_le_sum hD.2
  rw [Finset.sum_const,nsmul_eq_mul,SlopeSumOffer.length J.safe.small.1 hl hD] at hs
  have hc : number h L D ≤ (D.card:ℝ) := by
    unfold number
    exact_mod_cast Finset.card_le_card (show shorts D (h/L^6) ⊆ D from Finset.filter_subset _ _)
  exact hc.trans ((le_div_iff₀ J.safe.width).mpr hs)

theorem Pick.count_integrable [IsFiniteMeasure μ] (r : Pick μ f α γ w h L K p v q x δ fit)
    (J : Site n k f α γ w h L p v x) : Integrable (fun Y => number h L (fit Y)) μ := by
  refine (integrable_const (tileWidth h L/w)).mono' r.count_meas.aestronglyMeasurable ?_
  filter_upwards [r.near] with Y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (number_nonneg ..)]
  exact count_bound J hy.feasible

theorem Pick.offer_integrable [IsFiniteMeasure μ] (r : Pick μ f α γ w h L K p v q x δ fit)
    (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K) (q' : ℝ) :
    Integrable (fun Y => offer f α γ h L K p v q' Y (fit Y)) μ := by
  have hs := r.statistic (F := offer f α γ h L K p v q')
    (SlopeSumOffer.code J.safe.cont J.safe.loss n α h L K p v q')
  refine (integrable_const (tileWidth h L * SlopeSumEnvelope.ceiling n k +
    h * (n * (K + |q'|)))).mono' hs.aestronglyMeasurable ?_
  filter_upwards [r.near] with Y hy
  rw [Real.norm_eq_abs]
  exact SlopeSumOffer.crude J hk Y q' hy.feasible

theorem slope (Y : Fin n → ℝ) (D : Bins) (f : ℝ → ℝ) (α γ h L K p v q q' : ℝ) :
    offer f α γ h L K p v q Y D - offer f α γ h L K p v q' Y D =
      (q'-q)*h * number h L D := by
  simp only [offer,marked,reward,Finset.sum_add_distrib,Finset.sum_sub_distrib,fee_sum]
  ring

theorem point (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K) {Y : Fin n → ℝ} {D : Bins}
    (hd : Trial w x (x+tileWidth h L) δ
      (marked α p Y (reward γ f h L K v q Y)) D) (q' : ℝ) :
    value f α γ w h L K p v q x Y - value f α γ w h L K p v q' x Y ≤
      (q'-q)*h * number h L D + h*δ := by
  have hu : value f α γ w h L K p v q x Y ≤ offer f α γ h L K p v q Y D + h*δ := by
    refine SlopeSumOffer.below J q Y ?_
    intro B hb
    unfold offer
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hd.bound B hb) J.safe.small.1.le
  linarith only [hu,slope Y D f α γ h L K p v q q',SlopeSumOffer.above J hk q' Y hd.feasible]

def pressure (μ : Measure (Fin n → ℝ)) (f : ℝ → ℝ) (α γ w h L K p v x q : ℝ) :=
  (∫ Y, value f α γ w h L K p v q x Y ∂μ) / tileWidth h L

def rate (μ : Measure (Fin n → ℝ)) (h L : ℝ) (fit : (Fin n → ℝ) → Bins) :=
  (∫ Y, number h L (fit Y) ∂μ) / L^4

theorem rate_nonneg (μ : Measure (Fin n → ℝ)) (h L : ℝ) (fit : (Fin n → ℝ) → Bins) :
    0 ≤ rate μ h L fit := div_nonneg (integral_nonneg fun _ => number_nonneg ..)
      (by positivity)

theorem Pick.secant [IsProbabilityMeasure μ] (r : Pick μ f α γ w h L K p v q x δ fit)
    (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K) (q' : ℝ) :
    pressure μ f α γ w h L K p v x q - pressure μ f α γ w h L K p v x q' ≤
      (q'-q)*rate μ h L fit + δ/L^4 := by
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  have hi := SlopeSumOffer.integrable (ν := μ) J hk q
  have hi' := SlopeSumOffer.integrable (ν := μ) J hk q'
  have hc := (r.count_integrable J).const_mul ((q'-q)*h)
  have him := integral_mono_ae (hi.sub hi') (hc.add (integrable_const (h*δ)))
    (r.near.mono fun Y hy => point J hk hy q')
  rw [integral_sub' hi hi',integral_add' hc (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at him
  unfold pressure rate tileWidth
  rw [← sub_div]
  exact (div_le_div_of_nonneg_right him (by positivity)).trans_eq (by field_simp)

theorem Pick.unit [IsProbabilityMeasure μ] (r : Pick μ f α γ w h L K p v q x 1 fit)
    (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K) (q' : ℝ) :
    pressure μ f α γ w h L K p v x q - pressure μ f α γ w h L K p v x q' ≤
      (q'-q)*rate μ h L fit + 1/L^4 :=
  r.secant J hk q'

end OracleCount.Penalised.Extreme.Fast.SlopeSumSelector
