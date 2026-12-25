module

public import TameBins.TotalLowCount
public import TameBins.TotalSparse
public import TameBins.TotalCritical
import Mathlib.Tactic

/-!
# One formula for the number of bins

`total_law`: let `ρ` be the profile, `d x` the distance to 0 or to the nearest pole, `θ = d |f'| / f`,
and `N k n = n ∫ f ρ_k(n d f) θ^(1/3)`. Then the best histograms have `N 0 n` bins in first order, and
the numbers of bins with `1, 2, ...` observations are `N 1 n, N 2 n, ...` with a total error of
smaller order. This holds for every index.

The four cases only differ in the scale of `N`: `n^(2/3)` if `(f |f'|)^(1/3)` is integrable,
`n^(2/3) ∫_{n d f ≥ 1} (f |f'|)^(1/3)` for the other densities with index 3/2 (`critical_order`), the
sum of the places with `n ψ = 1` for an index in `(1, 3/2)`, and `n * farMass f n` for index 1.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open OracleCount OracleCount.SharpCount

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ}

/-- For an index in `(1, 3/2)` some end leads. -/
theorem exists_level (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (h1 : 1 < index f)
    (h2 : index f < 3 / 2) : ∃ H : Finset End, (∀ e, e ∈ H ↔ Leads f (index f).toReal e) ∧
      H.Nonempty ∧ ∃ A : End → ℕ → ℝ, ∀ e ∈ H, Level f e (A e) := by
  obtain ⟨H, hH⟩ := exists_leads hf (index f).toReal
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  obtain ⟨G, hG, ⟨e, he, hL⟩, -⟩ := exists_leading hf hl hD h1 h2
  have hA : ∀ e ∈ H, ∃ A, Level f e A := fun e he => by
    obtain ⟨a, hP⟩ := (((hH e).1 he).1.power hf ((hH e).1 he).2 hp1 hp2).exists
    obtain ⟨A, hA⟩ := hP.exists_level
    exact ⟨A, hP.level_top hA, hA.mono fun n h => h.2⟩
  choose! A hA using hA
  exact ⟨H, hH, ⟨e, (hH e).2 ⟨(hG e he).1, hL⟩⟩, A, hA⟩

/-- **The scale for index in `(1, 3/2)`.** -/
theorem low_scaled (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (h1 : 1 < index f) (h2 : index f < 3 / 2) {H : Finset End}
    (hH : ∀ e, e ∈ H ↔ Leads f (index f).toReal e) (hne : H.Nonempty) {A : End → ℕ → ℝ}
    (hA : ∀ e ∈ H, Level f e (A e)) : Scaled ρ f D (fun n => ∑ e ∈ H, A e n)
      fun k => weight ρ (index f).toReal k / (index f).toReal := by
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  obtain ⟨g1, g2⟩ := low_mean hρ hf hl h1 h2 hH hne hA
  have hlaw : ∀ {ε : ℝ}, 0 < ε → _ := fun hε => Contents.low_law_of hρ hf hl hD h2 hε
  set p := (index f).toReal
  obtain ⟨hw, hq, -⟩ := laws_goal ρ hρ
  obtain ⟨g3, g4⟩ := hw p ⟨hp1, hp2⟩
  have hp0 : 0 < p := by linarith
  have e1 : ∀ k, weight ρ p (k + 1) / p / (weight ρ p 0 / p) = lawOf ρ p (k + 1) := fun k => by
    rw [div_div_div_cancel_right₀ hp0.ne', lawOf, ite_eq_right hp1.ne']
  refine ⟨?_, div_pos g3 hp0, fun k => div_nonneg (setIntegral_nonneg measurableSet_Ioi
    fun s hs => mul_nonneg (hρ.mem k s hs).1 (Real.rpow_nonneg (le_of_lt hs) _)) hp0.le,
    by simpa only [e1] using (hq p ⟨hp1.le, hp2⟩).2, .of_forall fun n => g1 n 0, g2,
    fun ε hε => low_count hρ hf hl hD h1 h2 hH hne hA hε,
    fun ε hε => by simpa only [e1] using hlaw hε⟩
  filter_upwards [(Finset.eventually_all H).2 fun e he => (hA e he).1.eventually_gt_atTop 0]
    with n hn using Finset.sum_pos hn hne

/-- **One formula for the number of bins, for all densities in the class.** -/
theorem total_law : TotalLaw := by
  intro ρ hρ f D hf hl hD hs
  have hd := hf.density
  by_cases hr : Integrable (rate f)
  · exact (finite_scaled hρ hf hD hs hr).holds hρ hd
  rcases lt_trichotomy (index f) (3 / 2) with h2 | h2 | h2
  · rcases ((le_self_add : 1 ≤ index f)).eq_or_lt with h1 | h1
    · exact (sparse_scaled hρ hf hl hD h1.symm).holds hρ hd
    · obtain ⟨H, hH, hne, A, hA⟩ := exists_level hf hl hD h1 h2
      exact (low_scaled hρ hf hl hD h1 h2 hH hne hA).holds hρ hd
  · exact (critical_scaled hρ hf hl hD h2 hr).holds hρ hd
  · exact (hr (rate_integrable_of_index hf h2)).elim

/-- **The same for tame densities**, with one profile for all o-minimal structures. -/
theorem tame_total_law.{u, v} : ∃ ρ, IsProfile ρ ∧
    ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L → DefinableFun L Real.exp →
      ∀ f D, DefinableFun L f → Density f → IsDomain f D → (∃ x, deriv f x ≠ 0) → Holds ρ f D := by
  obtain ⟨ρ, hρ⟩ := profile_goal
  exact ⟨ρ, hρ, fun L _ hL he f D hf hd hD hs => total_law ρ hρ f D (tame_shape L hL f hf hd)
    (tame_logShape L hL he f hf hd) hD hs⟩

/-- **The number of bins at index 3/2** with an infinite integral. -/
theorem critical_order (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hidx : index f = 3 / 2) (hr : ¬Integrable (rate f)) {ε : ℝ} (hε : 0 < ε) :
    Likely f D fun n c => |(c.length : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) *
      ∫ x in {x | 1 ≤ n * (Metric.infDist x (insert 0 (poles f)) * f x)}, rate f x) - countC| ≤
        ε := by
  simpa only [integral_top hf.density] using critical_count hf hl hD hidx hr hε

end TameBins.Total
