module
public import GridCounts.StableWideScale
public import GridCounts.StableAnchor
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Shared turns at smaller thresholds for wide adjacent bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
When both widths are at least b one may use b in place of the
lattice spacing u in the loss allowance, provided Tb ≤ 1/t⁴.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_wide {R : ℝ} (hR : 1 ≤ R) :
    ∃ c > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∀ b : ℝ, 0 < b → T*b ≤ 1/t^4 →
          lineLaw.real {p | ¬commonWideTurns k u T b (c*q*(T^2*√T)*L*b) p} ≤ q := by
  obtain ⟨C,hC,h⟩ := anchorUsed_sum R hR
  refine ⟨anchorFactor R C,anchorFactor_pos hR hC,fun q hq hq' => ?_⟩
  have hz := (stable_large_scale.const_div_atTop (64*(20*1)^4)).mul_const R
  rw [zero_mul] at hz
  filter_upwards [h,self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop 40,
    hz.eventually (ge_mem_nhds (show 0 < q/4 by positivity))]
    with u h hu ht hq'' k hk hl hr T hT hT'
  change 0 < u at hu
  intro L t b hb hTb
  obtain ⟨n,hn,hn',hc⟩ := anchor_scale hR hC hq hq' hT hT' hl hr hb
  have ht' : 1 ≤ t := (by norm_num : (1:ℝ) ≤ 40).trans ht
  have hut := (jump_units hu (show t = _ from rfl)).1
  let γ := anchorFactor R C*q*(T^2*√T)*L*b
  have hg : 0 ≤ γ := by
    have := anchorFactor_pos hR hC
    unfold γ L
    positivity
  have bound (σ : ℝ) (hσ : |σ| = 1) : lineLaw.real (wideEvent k hu T b σ γ) ≤ q/2 := by
    have ht₀ := zero_lt_one.trans_le ht'
    have hs := wide_cutoff hu ht hut hT hb hTb
    have he := anchor_wide_compare k hu hT hb (by positivity) hn hσ hg hc hs
    refine anchor_event_le hu he ?_ (wide_tail hu ht' hut hk hr hq'')
    exact (mul_le_mul_of_nonneg_left (h hu k hk hl hr T hT hT') (by positivity)).trans hn'
  exact (measureReal_mono (wide_cover k hu T b γ)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (bound 1 (by norm_num)) (bound (-1) (by norm_num))).trans_eq (add_halves q)))

/-- A fixed multiple of Lu suffices even for thresholds tending to
zero with the mesh. Only the two bins next to the tested knot must
have length at least 1/(T t⁴). -/
theorem stable_wide_window {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        1 ≤ t*T*√T →
          lineLaw.real {p | ¬commonWideTurns k u T (1/(T*t^4)) (δ*L*u) p} ≤ q := by
  obtain ⟨c,hc,h⟩ := stable_wide hR
  refine ⟨c*q,by positivity,?_⟩
  filter_upwards [h q hq hq',self_mem_nhdsWithin] with u h hu k hk hl hr T hT hT'
  change 0 < u at hu
  intro L t ht
  have ht₀ : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  let b := 1/(T*t^4)
  have hh : c*q*L*u ≤ c*q*(T^2*√T)*L*b := by
    have hLp : 0 < L := zero_lt_one.trans_le hl
    rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
    unfold b
    field_simp
    linarith only [ht]
  refine (measureReal_mono ?_).trans (h k hk hl hr T hT hT' b (by unfold b; positivity)
    (by unfold b; change T*(1/(T*t^4)) ≤ 1/t^4; field_simp; exact le_rfl))
  intro p hp hp'
  exact hp fun _ _ _ _ hx hy => hp' (turnNear.mono hx hh) (turnNear.mono hy hh)

end OracleCount.GridCone
