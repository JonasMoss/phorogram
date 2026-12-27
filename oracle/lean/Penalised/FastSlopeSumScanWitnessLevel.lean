module
public import Penalised.FastSlopeSumScanWitness
public import Penalised.FastSlopeSumRunCore
public import Penalised.FastLocatePenalty
import Mathlib.Tactic

/-! Freeze the surcharge once per tile and compare the exponential tails
to the price criterion. See oracle/notes/rare-exterior.md, Tilted fits on
an interior window, and oracle/notes/response-profile.md, Two tests on
interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessLevel
open Real Set Filter Topology ScanSampleRate MarkedPieces SlopeSumBounds
  SlopeSumCapMean ScanBlocks

variable {f g : ℝ → ℝ} {D S : Bins} {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {l U T x y u v α γ K d q q' c L h z η ε : ℝ}

theorem band (ha : 0 ≤ α) (hl : 0 < l) (hv : l ≤ v)
    (hq : q ∈ Icc 0 (c*log L)) (z : ℝ) :
    z + q/v^α ∈ Icc z (z + c/l^α*log L) := by
  have hl' := rpow_pos_of_pos hl α
  have hv' := hl'.trans_le (rpow_le_rpow hl.le hv ha)
  refine ⟨le_add_of_nonneg_right (div_nonneg hq.1 hv'.le),add_le_add le_rfl ?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left hq.1 hl' (rpow_le_rpow hl.le hv ha)).trans
    (div_le_div_of_nonneg_right hq.2 hl'.le)

/-- All charges in a tile, including those chosen after the window, can
use the same reference height. The estimate works up to surcharge L. -/
theorem frozen (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (α : ℝ) :
    ∃ B ≥ (0:ℝ), Tendsto (fun i => B*(W i*(V i)^5)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
      ∀ y ∈ Icc x (x+tileWidth (W i) (V i)), ∀ q ∈ Icc 0 (V i), ∀ z : ℝ,
      |z+q/(ext f y)^α-(z+q/(ext f x)^α)| ≤ B*(W i*(V i)^5) := by
  obtain ⟨M,H⟩ := model hf P
  obtain ⟨J,hJ,h⟩ := LocatePenalty.lipschitz P.pos U (-α)
  have hM := H.nn
  have hu := P.pos.trans_le H.ordered
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : ext f t ∈ Icc (l/2) (2*U) :=
    ⟨(half_le_self P.pos.le).trans (H.lower _ ht),(H.upper _ ht).trans (by linarith)⟩
  refine ⟨J*M,by positivity,by simpa only [mul_zero] using (small reg 5).const_mul (J*M),?_⟩
  filter_upwards [reg.level.eventually (eventually_ge_atTop 0),reg.pos]
    with i hL hh x hx y hy q hq z
  obtain ⟨e,he,hx,he'⟩ := hx
  obtain ⟨hl,_,hr⟩ := P.partition.proper _ (P.subset he)
  have ht : Icc x (x+tileWidth (W i) (V i)) ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (hl.trans hx.le) (he'.le.trans hr)
  have h₁ := ht hy
  have h₂ := ht (left_mem_Icc.mpr (hy.1.trans hy.2))
  have hd : |y-x| ≤ tileWidth (W i) (V i) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact sub_le_iff_le_add'.mpr hy.2
  rw [add_sub_add_left_eq_sub,div_eq_mul_inv,div_eq_mul_inv,← mul_sub,abs_mul,abs_of_nonneg hq.1,
    ← rpow_neg (H.positive _ h₁).le,← rpow_neg (H.positive _ h₂).le]
  refine (mul_le_mul hq.2 ((h _ (hm _ h₁) _ (hm _ h₂)).trans
    (mul_le_mul_of_nonneg_left ((H.lip _ h₁ _ h₂).trans
      (mul_le_mul_of_nonneg_left hd hM)) hJ)) (abs_nonneg _) hL).trans_eq ?_
  unfold tileWidth
  ring

theorem coarse (ha : 0 ≤ α) (hl : 0 < l) (hv : l ≤ v) (hk : 0 ≤ K) (hε : ε ≤ 1)
    (z q : ℝ) :
    ε + |z+q/v^α-(z+q/v^α)| ≤ 1 ∧ (1+4*K)/v^α ≤ (1+4*K)/l^α ∧
      (1+4*K)/l^α+3*1 < (1+4*K)/l^α+4 := by
  refine ⟨by simpa using hε,?_,by linarith⟩
  exact div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos hl α) (rpow_le_rpow hl.le hv ha)

/-- For a prescribed slack η, a single positive d works for both shifted
selectors. Keep q in the common scan offset even though each fit pays q'. -/
theorem fine (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hc : 0 < c) (hq : 0 < q) (hη : 0 < η) :
    ∃ d ∈ Ioo 0 q, ∃ m > (0:ℝ), ∃ tol > (0:ℝ), ∃ e > (0:ℝ), tol+3*e < η ∧
    ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
    ∀ y ∈ Icc x (x+tileWidth (W i) (V i)), ∀ q' ∈ Icc (q-d) (q+d),
      q' ∈ Icc 0 (c*log (V i)) ∧ (1/(V i)+2*m)/(ext f y)^α ≤ tol ∧
      ∀ z ε : ℝ, ε ≤ e/2 →
        z+q/(ext f x)^α ∈ Icc z (z+c/l^α*log (V i)) ∧
        ε + |z+q'/(ext f y)^α-(z+q/(ext f x)^α)| ≤ e := by
  obtain ⟨B,hB,hlim,hbound⟩ := frozen reg hf P α
  have hl := P.pos
  have hl' := rpow_pos_of_pos hl α
  let d := min (q/2) (η*l^α/16)
  have hd : 0 < d := by unfold d;positivity
  have hd' : d < q := (min_le_left _ _).trans_lt (half_lt_self hq)
  have ht : 0 < η*l^α/16 := by positivity
  have htop := (tendsto_log_atTop.comp reg.level).const_mul_atTop hc
  refine ⟨d,⟨hd,hd'⟩,η*l^α/32,by positivity,η/8,by positivity,η/4,by positivity,
    by linarith only [hη],?_⟩
  filter_upwards [hbound,hlim.eventually (gt_mem_nhds (by positivity : 0 < η/16)),
    reg.level.eventually (eventually_ge_atTop q),htop.eventually (eventually_ge_atTop (q+d)),
    reg.level.inv_tendsto_atTop.eventually (gt_mem_nhds ht)]
    with i hi hb hlq hlog hs x hx y hy q' hq'
  have hdiff := hi x hx y hy q ⟨hq.le,hlq⟩
  obtain ⟨e,he,hx,he'⟩ := hx
  obtain ⟨h₁,_,h₂⟩ := P.partition.proper _ (P.subset he)
  have hy' := Icc_subset_Icc (h₁.trans hx.le) (he'.le.trans h₂)
  have hv := P.lower y (hy' hy)
  have hv' := rpow_le_rpow hl.le hv ha
  have hpow := hl'.trans_le hv'
  have hq'' : q ∈ Icc 0 (c*log (V i)) :=
    ⟨hq.le,(le_add_of_nonneg_right hd.le).trans hlog⟩
  refine ⟨⟨(sub_nonneg.mpr hd'.le).trans hq'.1,hq'.2.trans hlog⟩,?_,?_⟩
  · rw [div_le_iff₀ hpow,one_div]
    change (V i)⁻¹ < η*l^α/16 at hs
    linarith only [hs,mul_le_mul_of_nonneg_left hv' hη.le]
  intro z ε hε
  refine ⟨band ha hl (P.lower x (hy' (left_mem_Icc.mpr (hy.1.trans hy.2)))) hq'' z,?_⟩
  have hadd : |z+q'/(ext f y)^α-(z+q/(ext f y)^α)| ≤ η/16 := by
    rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hpow,div_le_iff₀ hpow]
    have h₃ : d ≤ η*l^α/16 := min_le_right ..
    rw [abs_le]
    constructor <;> linarith only [h₃,hq'.1,hq'.2,mul_le_mul_of_nonneg_left hv' hη.le]
  have hex := (abs_sub_le _ (z+q/(ext f y)^α) _).trans (add_le_add hadd ((hdiff z).trans hb.le))
  linarith only [hex,hε]

/-- Convert the rare-event scale to the width of the risk comparison.
This is valid without any upper bound on the offset. -/
theorem scale (hA : 0 < MarkedRisk.amplitude γ f S) {i : ℕ} (hL : 0 < V i)
    (Z : ℕ → ℝ) :
    rare (LocateProbe.offset Z V i) ≤
      PressurePair.width γ f S Z V i / MarkedRisk.amplitude γ f S / V i := by
  have h : LocateProbe.offset Z V i =
      EndpointPrice.offset (V i) (LocatePrice.correction Z V i) := by
    unfold LocateProbe.offset LossProbe.center EndpointPrice.offset LocatePrice.correction
      EndpointPrice.price
    ring
  rw [h,EndpointPrice.rare_eq hL]
  apply div_le_div_of_nonneg_right _ hL.le
  rw [le_div_iff₀ hA,mul_comm,PressurePair.width,MarkedResponse.scale]
  exact le_add_of_nonneg_left (by positivity)

/-- The exponential in the unrestricted surcharge test comes from the
positive lower bound on the shift q/v^α alone. -/
theorem tail (hA : 0 < MarkedRisk.amplitude γ f S) {i : ℕ} (hL : 0 < V i)
    (ha : 0 ≤ α) (hv : 0 < v) (hu : v ≤ U) (hq : 0 ≤ q) (Z : ℕ → ℝ) (η : ℝ) :
    rare (LocateProbe.offset Z V i + q/v^α - η) ≤
      (exp (η/2)/MarkedRisk.amplitude γ f S)*exp (-(1/(2*U^α))*q)*
        PressurePair.width γ f S Z V i / V i := by
  have hq' := div_le_div_of_nonneg_left hq (rpow_pos_of_pos hv α)
    (rpow_le_rpow hv.le hu ha)
  calc
    _ ≤ (exp (η/2)*exp (-(1/(2*U^α))*q))*rare (LocateProbe.offset Z V i) := by
      rw [rare,rare,← exp_add,← exp_add,exp_le_exp,
        show -(1/(2*U^α))*q = -(q/U^α)/2 by ring]
      linarith only [hq']
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (scale hA hL Z) (by positivity)).trans_eq ?_
      ring

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessLevel
