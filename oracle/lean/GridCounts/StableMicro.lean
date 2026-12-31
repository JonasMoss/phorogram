module
public import GridCounts.StableMicroCount
import Mathlib.Tactic

/-! # Full-window stability at a single-bin tolerance

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
For fixed window bounds, a positive multiple of t⁻⁶ suffices for
the entire comparison to fit the selective Gaussian turning test.
This is a smaller tolerance than the conjectured multiple of Lu.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local Filter
open scoped Topology

theorem stable_micro {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      lineLaw.real (nearGap k u (g/t^6) (ε*L*t)) ≤ q := by
  obtain ⟨a,ha,B,hB,δ,hδ,hb⟩ := stable_triples hR (half_pos hε) (half_pos hq)
  obtain ⟨g,hg,hn⟩ := stable_turn_cover ha hB (half_pos hε) (half_pos hq)
  refine ⟨g,hg,?_⟩
  filter_upwards [hb,hn,stable_large_scale.eventually (eventually_ge_atTop (g/δ)),
    self_mem_nhdsWithin] with u hb hn hlarge hu k hk hl hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let L := (k:ℝ)*u
  have ht : 0 < t := by unfold t; positivity
  have hd : g/t^6 ≤ δ*L*u := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ := (div_le_iff₀' hδ).mp (show g/δ ≤ t from hlarge)
    have h₂ := (le_mul_of_one_le_right (mul_pos hδ ht).le hl)
    refine (h₁.trans h₂).trans_eq ?_
    change δ*t*L = _
    linear_combination -δ*L*t*(jump_units hu (show t = _ from rfl)).1
  obtain ⟨E,hE,he⟩ := hb k hk hl hr
  obtain ⟨F,hF,hf⟩ := hn k hk hl
  refine le_trans (measureReal_mono (μ := lineLaw) (s₂ := E ∪ F) ?_)
    ((measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)))
  rintro p ⟨j,m,hgap,⟨x,hx,hc⟩,⟨y,hy,hc'⟩⟩
  by_contra hp
  obtain ⟨N,hN,cover⟩ := hf p (fun h => hp (Or.inr h))
  have h₁ : turnNear (latticeSites 0 u) 0 (u*k) (g/t^6) (linePath p) x j := ⟨hx,hc⟩
  have h₂ : turnNear (latticeSites 0 u) 0 (u*k) (g/t^6) (linePath p) y m := ⟨hy,hc'⟩
  have h₃ := he p (fun h => hp (Or.inl h)) (h₁.mono hd)
  exact (not_le.mpr hgap) ((h₁.micro_count h₂ cover).trans
    ((add_le_add h₃ hN).trans_eq (by ring)))

end OracleCount.GridCone
