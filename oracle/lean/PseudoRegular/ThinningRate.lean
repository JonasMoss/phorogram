module

public import PseudoRegular.ThinningComparison
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Budget

/-- A is integrated expected cost per unit time. A block of length D
costs O(√D) in cuts. The remainder constant may depend on D. -/
def TilingEstimate (A : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ R : ℝ, ∀ᶠ N : ℝ in atTop,
    |A N - A D| ≤ C / √D + R/N

/-- All real horizons, with an explicit finite-block error. -/
theorem TilingEstimate.rate {A : ℝ → ℝ} {C : ℝ} (h : TilingEstimate A C) :
    ∃ γ, Tendsto A atTop (𝓝 γ) ∧ ∀ D, 1 ≤ D → |γ - A D| ≤ C / √D := by
  have hi : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hc : Cauchy (Filter.map A atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    have hv := (tendsto_const_nhds (x := C)).div_atTop Real.tendsto_sqrt_atTop
    obtain ⟨D,hD,h1⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (hv.eventually_lt_const (show 0 < ε/4 by positivity))).exists
    obtain ⟨R,hR⟩ := h D hD
    have hr := ((tendsto_const_nhds (x := R)).div_atTop hi).eventually_lt_const
      (show 0 < ε/4 by positivity)
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hR.and hr)
    refine ⟨A '' Ici n, image_mem_map (Ici_mem_atTop n), ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [Real.dist_eq]
    refine (abs_sub_le _ (A D) _).trans_lt ?_
    rw [abs_sub_comm (A D)]
    exact (add_le_add (hn x hx).1 (hn y hy).1).trans_lt
      (by linarith [(hn x hx).2, (hn y hy).2])
  obtain ⟨γ,hγ⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨γ,hγ,fun D hD => ?_⟩
  obtain ⟨R,hR⟩ := h D hD
  have hr := ((tendsto_const_nhds (x := R)).div_atTop hi).const_add (C / √D)
  simpa using le_of_tendsto_of_tendsto ((hγ.sub_const (A D)).abs) hr hR


/-- At horizons made of whole test blocks, suppose the integrated
counts of the forced singleton and saving events per block are at
least u and v respectively. Each witness contributes half a charge.
No independence of the events on different blocks is needed. -/
theorem thinning_separation {A B : ℝ → ℝ} {C D L u v : ℝ}
    (ha : TilingEstimate A C) (hb : TilingEstimate B D)
    (hl : 0 < L) (hu : 0 < u) (hv : 0 < v)
    (hw : ∀ᶠ n : ℕ in atTop,
      let N := L * n
      N * B N / 2 + n*u/2 ≤ N * A N ∧ N * A N + n*v/2 ≤ N * B N) :
    ∃ r b, Tendsto A atTop (𝓝 r) ∧ Tendsto B atTop (𝓝 b) ∧
      b/2 + u/(2*L) ≤ r ∧ r + v/(2*L) ≤ b ∧ 0 < b ∧ b/2 < r ∧ r < b := by
  obtain ⟨r,hr,-⟩ := ha.rate
  obtain ⟨b,hb',-⟩ := hb.rate
  have hn : Tendsto (fun n : ℕ => L * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hl
  have hi : ∀ᶠ n : ℕ in atTop,
      B (L*n)/2 + u/(2*L) ≤ A (L*n) ∧ A (L*n) + v/(2*L) ≤ B (L*n) := by
    filter_upwards [hw,eventually_gt_atTop 0] with n h hpos
    have hp : 0 < L * (n:ℝ) := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ hp
      convert h.1 using 1
      field_simp
    · apply le_of_mul_le_mul_left _ hp
      convert h.2 using 1
      field_simp
  have h1 := le_of_tendsto_of_tendsto (((hb'.comp hn).div_const 2).add_const (u/(2*L)))
    (hr.comp hn) (hi.mono fun _ h => h.1)
  have h2 := le_of_tendsto_of_tendsto ((hr.comp hn).add_const (v/(2*L)))
    (hb'.comp hn) (hi.mono fun _ h => h.2)
  have hu' : 0 < u/(2*L) := by positivity
  have hv' : 0 < v/(2*L) := by positivity
  exact ⟨r,b,hr,hb',h1,h2,by linarith,by linarith,by linarith⟩

end OracleCount.PseudoRegular
