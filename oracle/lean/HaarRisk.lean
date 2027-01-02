module
public import HaarRisk.Aggregate
public import HaarRisk.FiniteRate
public import HaarRisk.HighInformation
public import HaarRisk.Dictionary
public import HaarRisk.RationalRisk
public import HaarRisk.RecursiveModel
public import HaarRisk.RationalPhase
public import HaarRisk.BridgeShift
public import HaarRisk.ContinuousMax
public import HaarRisk.MeanBound
public import HaarRisk.MacroRisk
public import HaarRisk.GaussianLimit
public import HaarRisk.EmpiricalGap
public import HaarRisk.KmtAdapter
public import HaarRisk.EmpiricalUnconditional
public import HaarRisk.Block
public import HaarRisk.Band
public import HaarRisk.Kakutani
public import HaarRisk.Reconstruction
public import HaarRisk.Separation
public import HaarRisk.Occupancy
public import HaarRisk.Gap
public import HaarRisk.TranslatedHaar
public import HaarRisk.Knot

/-! # Information in interval-tree geometry

See oracle/notes/haar-risk-lean.md for conventions, applications, and the
distinction between the Gaussian comparison and the sample risk theorem.
-/
open MeasureTheory Filter
open scoped Topology
noncomputable section
public section
namespace OracleCount.HaarRisk
open GeneralPilot Information

variable {f : ℝ → ℝ} {η : ℝ}
  {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
  {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
  {T : ∀ n, Y n → Tree}

/-- Only the description determining the tree is charged. Pruning can use
the entire sample and the true density. -/
theorem geometry (hf : H1Density f) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hx : ∀ n, (ρ n).fst = iidLaw (densLaw (ext f)) n)
    (hv : ∀ n y, (T n y).Valid η 0 1)
    {U : ∀ n, ((Fin n → ℝ) × Y n) → Tree} (hp : ∀ n z, Prunes (U n z) (T n z.2))
    (hs : ∀ n d b, 0 < b → Measurable (fun z : (Fin n → ℝ) × Y n =>
      (complete d 0 1 (T n z.2)).score (ext f) (widthScale n) (1/b) b (b^5) z.1 0 1))
    (hint : ∀ n, Integrable (fun z => (U n z).loss (ext f) z.1 0 1) (ρ n))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, haarK * J f - ε ≤ widthScale n ^ 2 *
      ∫ z, (U n z).loss (ext f) z.1 0 1 ∂ρ n :=
  transfer hf.dens hη hη' (haar_floor hf hη) hx hv hp hs hint hfin hi ε he

/-- The same floor for arbitrary coordinate selection. No hereditary condition
on the kept coordinates is required. -/
theorem geometry_contrasts (hf : H1Density f) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hx : ∀ n, (ρ n).fst = iidLaw (densLaw (ext f)) n)
    (hv : ∀ n y, (T n y).Valid η 0 1)
    (keep : ∀ n, ((Fin n → ℝ) × Y n) → ℝ → ℝ → ℝ → Bool)
    (hs : ∀ n d b, 0 < b → Measurable (fun z : (Fin n → ℝ) × Y n =>
      (complete d 0 1 (T n z.2)).score (ext f) (widthScale n) (1/b) b (b^5) z.1 0 1))
    (hint : ∀ n, Integrable (fun z => (T n z.2).contrastLoss (ext f) z.1 (keep n z) 0 1) (ρ n))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, haarK * J f - ε ≤ widthScale n ^ 2 *
      ∫ z, (∫ x in (0:ℝ)..1, (f x - (T n z.2).reconstruct z.1 (keep n z) 0 1 x)^2) ∂ρ n := by
  filter_upwards [transfer_contrasts hf.dens hη hη' (haar_floor hf hη) hx hv keep hs hint
    hfin hi ε he, eventually_gt_atTop 0] with n hn hn0
  refine hn.trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [contrastLoss_eq hf.dens.cont (hv n _) hn0]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro x hx'
  simp only [ext_eq hx']

/-- Strong converse for measurable contrast losses. Only the success event
needs to be measurable. This version needs no moment bound on selected loss. -/
theorem geometry_probability (hf : H1Density f) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hx : ∀ n, (ρ n).fst = iidLaw (densLaw (ext f)) n)
    (hv : ∀ n y, (T n y).Valid η 0 1)
    (keep : ∀ n, ((Fin n → ℝ) × Y n) → ℝ → ℝ → ℝ → Bool)
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε)
    (ha : ∀ n, MeasurableSet {z | widthScale n ^ 2 *
      (T n z.2).contrastLoss (ext f) z.1 (keep n z) 0 1 < haarK * J f - ε}) :
    Tendsto (fun n => (ρ n).real {z | widthScale n ^ 2 *
      (T n z.2).contrastLoss (ext f) z.1 (keep n z) 0 1 < haarK * J f - ε}) atTop (𝓝 0) := by
  obtain ⟨b,hb,δ,hδ,hbound⟩ := band_converse hf hη he
  refine HistogramInfo.rate_transfer (fun _ => measureReal_nonneg) hδ ?_ hi
  filter_upwards [hbound,hfin,eventually_gt_atTop 0,scale_top.eventually (eventually_gt_atTop 0)]
    with n hn hk hn0 hm
  refine (le_div_iff₀ (mul_pos hδ hm)).mp (hn (ρ n) (hx n) hk _ (ha n) ?_)
  intro y
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (widthScale n*b) (by norm_num : (1:ℝ)<2)
  refine ⟨complete d 0 1 (T n y),complete_valid (hv n y) hη' d,
    complete_fine (hv n y) hm ?_,?_⟩
  · rw [sub_zero,mul_one,← mul_div_assoc,mul_one]
    exact (le_div_iff₀ hb).mpr hd.le
  intro X hX
  refine lt_of_le_of_lt ?_ hX
  rw [div_le_iff₀ hm,mul_right_comm,← pow_succ,scale_cube]
  exact score_le_contrasts hf.dens.cont (hv n y) hη' hn0 (keep n (X,y)) d
end OracleCount.HaarRisk
