module
public import Penalised.FastRawSetup
public import Penalised.FastRawPiece
public import Penalised.FastRawError
import Mathlib.Tactic

/-! Expected weighted counts of short starts versus long endpoints
on one closed slope of the empirical histogram. There are no hypotheses
about the probability of marks or the quality of the chosen grid. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawLaw
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventMeas ScanPooled ScanBlocks EventCoeff RawSmooth RawTransfer

variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f F r v : ℝ → ℝ}
  {p q α b U s T M β R τ γ ε H : ℝ}

/-- All constants and error sequences are chosen before the near
maximiser. The padding ε is in interface weight units and γ is the
scan tolerance. Both may be arbitrarily small fixed numbers. -/
theorem uniform (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (ht : τ ∈ Ioc (0:ℝ) 1)
    (piece : Piece f F p q b U s T M β)
    (hc : ContinuousOn r (Icc p q))
    (hr : ∀ y ∈ Icc p q, 10*τ ≤ r y ∧ r y ≤ R ∧ (F y)^2/ext f y*(r y)^3 = 6)
    (hv : ContinuousOn v (Icc p q)) (hH : 0 ≤ H) (hw : ∀ y ∈ Icc p q, v y ∈ Icc 0 H)
    (he : ε ∈ Ioc (0:ℝ) 1) (hγ : 0 < γ) :
    ∃ lo hi E₁ E₂ : ℕ → ℝ,
      Tendsto lo atTop (𝓝 (exp (-γ/2))) ∧ Tendsto hi atTop (𝓝 (exp (γ/2))) ∧
      Tendsto (fun i => Y i * V i * E₁ i) atTop (𝓝 0) ∧
      Tendsto (fun i => Y i * V i * E₂ i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
        (∀ᵐ X ∂data f (N i),
          NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
        let count := RawTransfer.mean (data f (N i)) fit (Y i) (V i)
        let a := count true ((Icc p q).indicator v)
        let l := count false (RawPiece.lower p q v r ε)
        let u := count false (RawPiece.upper p q v r ε)
        rare (x i) * lo i * l ≤ a + E₁ i ∧ a ≤ rare (x i) * hi i * u + E₂ i := by
  have ht₀ := ht.1
  have hr' (y) (hy : y ∈ Icc p q) : r y ∈ Icc 0 R :=
    ⟨(by positivity : 0 ≤ 10*τ).trans (hr y hy).1,(hr y hy).2.1⟩
  obtain ⟨ξ,_,δ,hδ,η₀,hη₀,hbr⟩ := RawBracket.uniform hv hc hw hr' he.1
  let η := min η₀ τ
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min hη₀.1 ht.1,(min_le_right ..).trans ht.2⟩
  have hbr' := hbr η ⟨hη.1.le,min_le_left ..⟩
  have hr'' (y) (hy : y ∈ Icc p q) := And.intro
    ((mul_le_mul_of_nonneg_left (show η ≤ τ from min_le_right ..)
      (by norm_num : (0:ℝ) ≤ 10)).trans (hr y hy).1) (hr y hy)
  obtain ⟨B,_,D,_,C,_,K,_,hz'⟩ := RawSetup.uniform reg hx hz ha hb hu hs hf hfu hT hM hβ
    hR hη ht (half_pos hγ) (half_lt_self hγ) piece hr''
  let m := RawBracket.cap H R
  let a := RawSetup.ceiling R
  let t := γ/2 * b^α
  let θ := fun i => volume.real (EventGrid.grid τ (V i))/τ
  let cost := fun i => RawRate.cost b τ (T*τ) (W i) (Y i) (V i)
    (K/(N i:ℝ)^2) (K/(Y i*V i^6)) B τ C
  let G := fun i => RawTransfer.loss (Y i) τ (V i) D m
  let E := fun i => lowerError (lowerRate (V i) (x i) γ) (G i) m a t (cost i)
  let E' := fun i => upperError (upperRate (V i) (x i) γ) (G i) m a t (cost i)
  have hθ : Tendsto θ atTop (𝓝 1) := EventGrid.fraction reg.level ht.1
  have hq := EventTile.shift_one reg.level
  obtain ⟨hE',hE⟩ := RawError.errors reg hx ht.1 b T K B C D m a t γ
  refine ⟨fun i => exp (-γ/2)*EventApply.shift (V i)*θ i,
    fun i => exp (γ/2)/EventApply.shift (V i)/θ i,E,fun i => E' i/θ i,?_,?_,hE,?_,?_⟩
  · simpa using (hq.const_mul (exp (-γ/2))).mul hθ
  · have hu' := ((tendsto_const_nhds (x := exp (γ/2))).div hq one_ne_zero).div hθ one_ne_zero
    rw [div_one,div_one] at hu'
    exact hu'.congr (fun _ => rfl)
  · have hdiv := hE'.div hθ one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr (fun i => ?_)
    change Y i * V i * E' i / θ i = _
    rw [mul_div_assoc]
  have hy : Tendsto (fun i => Y i*τ) atTop (𝓝 0) := by simpa using reg.h_zero.mul_const τ
  have := hf.prob
  filter_upwards [hz',hy.eventually (gt_mem_nhds hδ),hθ.eventually (lt_mem_nhds zero_lt_one)]
    with i hi hδ' hθ' fit obs hfit
  obtain ⟨hup,hlo⟩ := RawPiece.transfer hv hc hw hr' hH hR.le (Ioc_subset_Icc_self he) hbr'
    hδ'.le (hi fit obs hfit)
  intro count a' l u
  change θ i * a' ≤ upperRate (V i) (x i) γ * u + E' i at hup
  change lowerRate (V i) (x i) γ * (θ i * l) ≤ a' + E i at hlo
  rw [RawError.upper_eq] at hup
  rw [RawError.lower_eq] at hlo
  constructor
  · exact le_trans (le_of_eq (by ring)) hlo
  have hdiv := (le_div_iff₀ hθ').mpr ((mul_comm a' (θ i)).le.trans hup)
  exact hdiv.trans_eq (by ring)

end OracleCount.Penalised.Extreme.Fast.RawLaw
