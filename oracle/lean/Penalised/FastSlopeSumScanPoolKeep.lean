module
public import Penalised.FastSlopeSumScanPoolSharp
public import Penalised.FastEventGrid
import Mathlib.Tactic

/-! Use the original retained event for all scan counts. The window
exception enters the deterministic error bound just once. See
oracle/notes/response-profile.md, Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolKeep
open Real Set Filter Topology MeasureTheory ScanPooled ScanBlocks
open EventApply EventMeas EventCoeff SlopeSumScanPool SlopeSumScanPoolSharp

variable {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c L z Z H d e tol lo up T J ρ η γ D a₁ a₂ : ℝ}
  {fit : (Fin n → ℝ) → Bins} {I G : Set (Fin n → ℝ)}
  {s : ScanPooled.Setup f F y h τ σ κ c L n} {ht : 0 < OuterGain.core L}
  {μ : Measure (Fin n → ℝ)} {ι : Type} {o : ι → ℝ}

theorem cut_cost [IsFiniteMeasure μ] (hI : MeasurableSet I)
    (hi : μ.real Iᶜ ≤ T) (E : Set (Fin n → ℝ)) :
    (μ.restrict I).real E ≤ μ.real E ∧ μ.real E ≤ (μ.restrict I).real E + T := by
  rw [measureReal_restrict_apply' hI]
  refine ⟨measureReal_mono inter_subset_left,?_⟩
  have hsub : E ⊆ E ∩ I ∪ Iᶜ :=
    fun x hx => (Classical.em (x ∈ I)).imp (fun hin => ⟨hx,hin⟩) id
  exact (measureReal_mono hsub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl hi))

theorem restrict [IsFiniteMeasure μ] (hb : Bounds μ fit y h τ L z γ a₁ a₂ D o)
    (ha : 0 ≤ a₁) (ha' : 0 ≤ a₂) (hI : MeasurableSet I) (hi : μ.real Iᶜ ≤ T/L^6) :
    Bounds (μ.restrict I) fit y h τ L z γ a₁ a₂ (D+T) o := by
  have hh := measureReal_nonneg.trans hi
  have hp : 0 ≤ a₂ * rare (z-γ) / EventApply.shift L := by
    unfold rare EventApply.shift ScanTile.penalty
    positivity
  have hq : 0 ≤ a₁ * rare (z+γ) * EventApply.shift L := by
    unfold rare EventApply.shift ScanTile.penalty
    positivity
  dsimp only [Bounds] at hb ⊢
  rw [add_div]
  constructor
  · refine (cut_cost hI hi _).1.trans (hb.1.trans ?_)
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hp) (le_add_of_nonneg_right hh)
    linarith only [(cut_cost hI hi (cuts fit (h/L^6) y h (Ioo 0 τ))).2]
  have hs : (μ.restrict I).real (cuts fit (h/L^6) y h (interior L o)) - (D/L^6+T/L^6) ≤
      μ.real (cuts fit (h/L^6) y h (interior L o)) - D/L^6 := by
    exact sub_le_sub (cut_cost hI hi _).1 (le_add_of_nonneg_right hh)
  linarith only [hb.2,mul_le_mul_of_nonneg_left hs hq,
    (cut_cost hI hi (marks fit (h/L^6) y h (Ioo 0 τ))).2]

def constant (κ τ T J : ℝ) := EventTile.constant κ τ T J + T

theorem constant_pos (hκ : 0 ≤ κ) (hτ : 0 < τ) (hT : 0 ≤ T) (hJ : 0 ≤ J) :
    0 < constant κ τ T J := by
  unfold constant EventTile.constant
  positivity


theorem kept (hat : At L z H γ lo up a₁ a₂)
    (ha : 0 ≤ a₁) (ha' : 0 ≤ a₂) (hτ : 0 < τ) (hL : 1 ≤ L)
    (hI : MeasurableSet I) (hi : (data f n).real Iᶜ ≤ T/L^9)
    (hG : MeasurableSet G) (hg : (data f n).real G ≤ J/L^6)
    (hc : Covered s fit (Iᶜ ∪ G) z Z H d e tol lo up ht)
    (hd : 0 < d) (hm : 0 < ScanMargin.margin L) (hr : 4*ScanMargin.margin L ≤ OuterGain.core L)
    (hZ : Z*log L ≤ (log L)^2) (he : tol+3*e < γ) (obs : Observable fit (data f n)) :
    Bounds ((data f n).restrict I) fit y h τ L z γ a₁ a₂
      (constant κ τ T J) (EventGrid.origin τ L) := by
  have := s.dens.prob
  have hp := zero_lt_one.trans_le hL
  have hT : 0 ≤ T := by
    simpa only [zero_mul] using (le_div_iff₀ (pow_pos hp _)).mp (measureReal_nonneg.trans hi)
  have hbad := hi.trans (div_le_div_of_nonneg_left hT (pow_pos hp 6)
    (pow_le_pow_right₀ hL (by decide : 6 ≤ 9)))
  have hex : (data f n).real (Iᶜ ∪ G) ≤ (T+J)/L^6 := by
    rw [add_div]
    exact (measureReal_union_le ..).trans (add_le_add hbad hg)
  have hc' := hat hc hd hm hr hZ he obs (hI.compl.union hG)
    (EventTile.charge_le hτ hL hex) (EventGrid.packing hτ.le hp)
  exact restrict hc' ha ha' hI hbad

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolKeep
