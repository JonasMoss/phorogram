module

public import GridGeneral.PlacedNear
public import GridGeneral.PlacedRisk
public import SharpRisk.KnotRisk

/-! # The risk on placed grids

A grid of G n ~ l n^(1/3) cells, placed by a density r ≥ c > 0. The least loss with knots on the
grid has mean about n^(-2/3) times the integral of the grid constant with local mesh 1/(l r(x)).

* `placed_uniform`: the limit is uniform over placements close to r in L¹.
* `placed_risk`: the limit for placements R n that converge to r in L¹.
* `placed_critical_risk`: the case R n = r.

First the L¹ distances have a finite sum. The general case follows by contradiction: bad placements
along a sequence of sample sizes can be completed by r at the other sizes. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g r : ℝ → ℝ} {R : ℕ → ℝ → ℝ} {G : ℕ → ℕ} {P : ℕ → ℕ → ℝ} {c l : ℝ}

/-- The meshes of the placements form a mesh sequence. -/
theorem PlacedSeq.meshSeq (h : PlacedSeq r R G P c l) (hs : Summable fun n => l1 (R n) r) :
    MeshSeq P G (fun x => 1 / (l * r x)) (2 / (c * l)) l := by
  classical
  refine ⟨h.meshFn, h.total, h.mesh, h.count, h.gap, fun m hm => ?_⟩
  let φ (n : ℕ) : ℝ → ℝ :=
    if Mesh (P n) (G n) then blockErr (R n) r (P n) m (G n / m) else fun _ => 0
  have hφ : ∀ᵐ x ∂unitVol, Tendsto (fun n => φ n x) atTop (𝓝 0) := by
    refine ae_tendsto_of_summable (fun n x => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) hs <;>
      simp only [φ] <;> split_ifs with h1
    · exact (blockErr_integral (h.seq n) h.lim h1 hm).1 x
    · exact le_rfl
    · exact blockFn_measurable _ _ _
    · exact measurable_const
    · exact blockFn_integrable _ _ _
    · exact integrable_const _
    · exact (blockErr_integral (h.seq n) h.lim h1 hm).2
    · rw [integral_zero]; exact l1_nonneg _ _
  have hd : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 ∧ HasDerivAt (prim r) (r x) x := by
    unfold unitVol
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume 1),
      ae_restrict_of_ae h.lim.int.ae_hasDerivAt_integral] with x hx hne h1
    have hx' : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
    exact ⟨⟨hx.1.le, hx.2.lt_of_ne hne⟩, h1 hx' 0 left_mem_uIcc⟩
  filter_upwards [hφ, hd, h.lim.low] with x h1 h2 h3
  refine h.near hm h2.1 h3 h2.2 (h1.congr' ?_)
  filter_upwards [h.mesh] with n h4
  simp only [φ, ite_eq_left h4]

/-- The scaled mean of the least loss with knots placed by r. -/
def placedRisk (f r : ℝ → ℝ) (G n : ℕ) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (placed r G) ∂iidLaw (densLaw f) n

/-- The limit: the grid constant with local mesh 1/(l r(x)), integrated over [0,1]. -/
def placedConst (f g r : ℝ → ℝ) (l : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, gridC |g x| (f x) (1 / (l * r x))

section
variable (hD : Dens f g) (hc : 0 < c) (hl : 0 < l) (hr : Placement r c)
  (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
include hD hc hl hr hG

theorem placed_summable (hR : ∀ n, Placement (R n) c) (hs : Summable fun n => l1 (R n) r) :
    Tendsto (fun n => placedRisk f (R n) (G n) n) atTop (𝓝 (placedConst f g r l)) := by
  have hex (n : ℕ) : ∃ p, 0 < G n → Mesh p (G n) ∧ (∀ i ≤ G n, prim (R n) (p i) = i / G n) ∧
      placed (R n) (G n) = meshSet p (G n) := by
    by_cases h0 : 0 < G n
    · obtain ⟨p, hp⟩ := (hR n).exists_mesh hc h0
      exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => 0, fun h => absurd h h0⟩
  choose P hP using hex
  have h0 := crit_pos hl hG
  have h : PlacedSeq r R G P c l := ⟨hc, hl, hr, hR, hs.tendsto_atTop_zero, hG,
    h0.mono fun n h1 => (hP n h1).1, h0.mono fun n h1 => (hP n h1).2.1⟩
  have h1 := (h.meshSeq hs).risk hD
  rw [placedConst, intervalIntegral.integral_of_le zero_le_one]
  refine h1.congr' ?_
  filter_upwards [h0] with n h2
  rw [placedRisk, (hP n h2).2.2]

/-- Placements along a sequence of sample sizes, with fast convergence. -/
theorem placed_along {ν : ℕ → ℕ} (hν : StrictMono ν) (hR : ∀ k, Placement (R k) c)
    (hs : ∀ k, l1 (R k) r ≤ (1/2)^k) :
    Tendsto (fun k => placedRisk f (R k) (G (ν k)) (ν k)) atTop (𝓝 (placedConst f g r l)) := by
  let S : ℕ → ℝ → ℝ := Function.extend ν R fun _ => r
  have hS (k : ℕ) : S (ν k) = R k := hν.injective.extend_apply _ _ _
  have hS' (n : ℕ) (h : ¬ ∃ k, ν k = n) : S n = r := Function.extend_apply' _ _ _ h
  have h1 (n : ℕ) : Placement (S n) c := by
    by_cases h : ∃ k, ν k = n
    · obtain ⟨k, rfl⟩ := h
      rw [hS]; exact hR k
    · rw [hS' n h]; exact hr
  have h2 : Summable fun n => l1 (S n) r := by
    refine (hν.injective.summable_iff fun n hn => ?_).1 ?_
    · rw [hS' n hn]; simp [l1]
    · refine Summable.of_nonneg_of_le (fun _ => l1_nonneg _ _) (fun k => ?_)
        (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
      simp only [Function.comp, hS]; exact hs k
  refine ((placed_summable hD hc hl hr hG h1 h2).comp hν.tendsto_atTop).congr fun k => ?_
  simp only [Function.comp, hS]

/-- **Uniformity.** All placements close to r in L¹ have nearly the limiting risk for r. -/
theorem placed_uniform {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ᶠ n in atTop, ∀ s, Placement s c →
    l1 s r ≤ η → |placedRisk f s (G n) n - placedConst f g r l| ≤ ε := by
  by_contra hne
  push Not at hne
  obtain ⟨ν, hν, h1⟩ := extraction_forall_of_frequently fun k : ℕ =>
    hne ((1/2)^k) (by positivity)
  choose R hR using h1
  have h2 := placed_along hD hc hl hr hG hν (fun k => (hR k).1) fun k => (hR k).2.1
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 h2) ε hε).exists
  rw [Real.dist_eq] at hk
  exact absurd hk (not_lt.2 (hR k).2.2.le)

/-- The limit for placements that converge in L¹. -/
theorem dens_placed_risk (hR : ∀ᶠ n in atTop, Placement (R n) c)
    (hs : Tendsto (fun n => l1 (R n) r) atTop (𝓝 0)) :
    Tendsto (fun n => placedRisk f (R n) (G n) n) atTop (𝓝 (placedConst f g r l)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := placed_uniform hD hc hl hr hG (half_pos hε)
  filter_upwards [h1, hR, hs.eventually_le_const hη] with n h2 h3 h4
  rw [Real.dist_eq]
  exact (h2 _ h3 h4).trans_lt (half_lt_self hε)

end

/-! ### Densities in H¹[0,1] -/

theorem ext_placedConst (f r : ℝ → ℝ) (l : ℝ) :
    placedConst (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) r l = placedConst f (deriv f) r l := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  rw [indicator_of_mem hx, ext_eq (Ioc_subset_Icc_self hx)]

theorem ext_placedRisk (h : H1Density f) (r : ℝ → ℝ) (G n : ℕ) : placedRisk (ext f) r G n =
    (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (placed r G) ∂sampleLaw f n := by
  simp only [placedRisk, h.law_ext, knotLoss_ext]

/-- **The risk on placed grids, with placements that converge.** -/
theorem placed_risk (h : H1Density f) (hc : 0 < c) (hl : 0 < l) (hr : Placement r c)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
    (hR : ∀ᶠ n in atTop, Placement (R n) c)
    (hs : Tendsto (fun n => ∫ x in (0:ℝ)..1, |R n x - r x|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (placed (R n) (G n)) ∂sampleLaw f n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x)))) := by
  have h1 := dens_placed_risk h.dens hc hl hr hG hR hs
  rw [ext_placedConst] at h1
  simp only [ext_placedRisk h] at h1
  exact h1

/-- **The risk on a placed grid.** -/
theorem placed_critical_risk (h : H1Density f) (hc : 0 < c) (hl : 0 < l) (hr : Placement r c)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (placed r (G n)) ∂sampleLaw f n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x)))) :=
  placed_risk h hc hl hr hG (Eventually.of_forall fun _ => hr) (by simp)

end OracleCount.GridGeneral
