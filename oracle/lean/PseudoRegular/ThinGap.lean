module

public import PseudoRegular.ThinMove
import Mathlib.Tactic

open Set Filter TopologicalSpace
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D : Set ℝ} {x y z x' y' z' c s ε : ℝ} {n : ℕ} {K L : Compacts ℝ}

theorem thin_move_of_edist (h : edist K L < ENNReal.ofReal ε) :
    ∀ z ∈ (K : Set ℝ), ∃ u ∈ (L : Set ℝ), |u-z| ≤ ε := by
  intro z hz
  rw [Compacts.edist_eq] at h
  obtain ⟨u,hu,hzu⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hz h
  rw [edist_comm,edist_lt_ofReal,Real.dist_eq] at hzu
  exact ⟨u,hu,hzu.le⟩

/-- A positive price for bins produces a jump at singleton sets only.
At zero price no restriction on the compact set is required. -/
theorem thinRaw_bin_continuousAt (hs : 0 ≤ s)
    (h0 : s = 0 ∨ (K : Set ℝ) = ∅ ∨ sInf (K : Set ℝ) < sSup (K : Set ℝ)) :
    ContinuousAt (fun L : Compacts ℝ => thinRaw false s L) K := by
  rcases (K : Set ℝ).eq_empty_or_nonempty with hk|hk
  · rw [Compacts.coe_eq_empty.mp hk]
    have he : ∀ᶠ L in 𝓝 (⊥ : Compacts ℝ), L = ⊥ :=
      Compacts.isClopen_singleton_bot.isOpen.eventually_mem (mem_singleton _)
    exact tendsto_const_nhds.congr' (he.mono fun L hL => congrArg (fun M : Compacts ℝ =>
      thinRaw false s M) hL.symm)
  have hk0 : s = 0 ∨ sInf (K : Set ℝ) < sSup (K : Set ℝ) :=
    h0.imp_right fun h => h.resolve_left hk.ne_empty
  have hli := continuous_sInf_compacts.tendsto K
  have hls := continuous_sSup_compacts.tendsto K
  have hl0 : ∀ᶠ L : Compacts ℝ in 𝓝 K, s = 0 ∨ sInf (L : Set ℝ) < sSup (L : Set ℝ) := by
    rcases hk0 with h|h
    · exact Eventually.of_forall fun _ => Or.inl h
    exact (hli.eventually_lt hls h).mono fun _ h => Or.inr h
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let w := (sSup (K : Set ℝ) - sInf (K : Set ℝ))^2
  have hw : 0 ≤ w := sq_nonneg _
  let δ := η / (w+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * w / 2 < η := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),show δ = η / (w+1) from rfl,
      div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  have hev : ∀ᶠ L : Compacts ℝ in 𝓝 K, edist L K < ENNReal.ofReal δ :=
    EMetric.tendsto_nhds.mp tendsto_id _ (ENNReal.ofReal_pos.mpr hd)
  have hcost := ((((hls.sub hli).pow 2).const_mul δ).div_const 2).eventually_lt_const hd'
  filter_upwards [eventually_nonempty_compacts hk, hl0, hev, Metric.tendsto_nhds.mp hli δ hd,
    Metric.tendsto_nhds.mp hls δ hd, hcost] with L hl h0' he hx hy hc
  rw [Real.dist_eq] at hx hy
  have he' : edist K L < ENNReal.ofReal δ := by rwa [edist_comm]
  have h1 := thinRaw_bin_move hs hk hl hk0 hd.le (thin_move_of_edist he') hx.le hy.le
  rw [abs_sub_comm] at hx hy
  have h2 := thinRaw_bin_move hs hl hk h0' hd.le (thin_move_of_edist he) hx.le hy.le
  rw [Real.dist_eq,abs_lt]
  change δ * (sSup (L : Set ℝ) - sInf (L : Set ℝ))^2 / 2 < η at hc
  unfold w at hd'
  constructor <;> linarith only [h1,h2,hc,hd']

theorem thinRaw_zero_continuous : Continuous (fun K : Compacts ℝ => thinRaw false 0 K) :=
  continuous_iff_continuousAt.mpr fun _ => thinRaw_bin_continuousAt le_rfl (Or.inl rfl)


theorem thinCost_bin_continuousAt (hs : 0 ≤ s)
    (h0 : s = 0 ∨ (K : Set ℝ) = ∅ ∨ sInf (K : Set ℝ) < sSup (K : Set ℝ)) :
    ContinuousAt (fun L : Compacts ℝ => thinCost false s L) K :=
  (thinRaw_bin_continuousAt hs h0).sub thinRaw_zero_continuous.continuousAt

theorem thinRaw_zero_mode (r : Bool) (A : Set ℝ) :
    thinRaw r 0 A = thinRaw false 0 A := by
  simp [thinRaw]

theorem thinCost_lowerSemicontinuous (r : Bool) (hs : 0 ≤ s) :
    LowerSemicontinuous (fun K : Compacts ℝ => thinCost r s K) := by
  rcases hs.eq_or_lt with rfl|hs
  · simpa only [thinCost,thinRaw_zero_mode r,sub_self] using
      (lowerSemicontinuous_const : LowerSemicontinuous (fun _ : Compacts ℝ => (0 : ℝ)))
  simpa only [thinCost,sub_eq_add_neg,Pi.neg_apply] using
    (thinRaw_lowerSemicontinuous r hs).add thinRaw_zero_continuous.neg.lowerSemicontinuous

end OracleCount.PseudoRegular
