module
public import GridCounts.StableRimShiftRate
public import GridCounts.StableRimPack
import Mathlib.Tactic

/-! # Endpoint contacts at the Gaussian square-root rate

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At a fixed height and margin choose the number of shifts inversely proportional to the height times the square root of the margin. This counts every eligible site, irrespective of which rival uses it.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def rimFactor : ℝ := 128*(exp 3-1)

theorem rimFactor_pos : 0 < rimFactor :=
  mul_pos (by norm_num) (sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num)))

theorem rim_scale {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (ha : rimFactor*A*√s ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (exp 3-1)*(32*((1+3*(n:ℝ))*A)*√s) ≤ 1 ∧
      1/(n:ℝ) ≤ 2*rimFactor*A*√s := by
  let x := rimFactor*A*√s
  have hx : 0 < x := mul_pos (mul_pos rimFactor_pos hA) (sqrt_pos.mpr hs)
  let n := ⌊1/x⌋₊
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa using (one_le_div hx).mpr ha) : 1 ≤ n)
  have h₁ : (n:ℝ)*x ≤ 1 := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have h₂ : 1 < ((n:ℝ)+1)*x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (1/x))
  have h₃ := mul_le_mul_of_nonneg_right hn hx.le
  refine ⟨n,by exact_mod_cast hn,?_,?_⟩
  · unfold x rimFactor at h₁ h₃
    linarith only [h₁,h₃]
  rw [div_le_iff₀ (zero_lt_one.trans_le hn)]
  change 1 ≤ 2*rimFactor*A*√s*n
  unfold x at h₂ h₃
  linarith only [h₂,h₃]

theorem Route.rimKnots_le_all {u r s H : ℝ} {x y : ℕ → ℝ} {j m : ℕ}
    (hx : Route (latticeSites 0 u) 0 r x j) (hy : Route (latticeSites 0 u) 0 r y m)
    (hu : 0 < u) (W : ℝ → ℝ) :
    (rimKnots W s H x j y m).card ≤ (rimAll hu s H W x j).card := by
  refine card_le_card_of_injOn (fun i => y (i+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi,_,a,ha,hl,hr,he,hH⟩ := mem_filter.mp hi
    have hz := hy.mem _ (mem_range.mp hi)
    have h₁ := lattice_sep 0 hu _ (hx.mem a ha.le) _ hz hl
    have h₂ := lattice_sep 0 hu _ hz _ (hx.mem _ ha) hr
    exact mem_biUnion.mpr ⟨a,mem_range.mpr ha,mem_filter.mpr ⟨mem_filter.mpr
      ⟨(sampleSites_finite _ _ _ hu).mem_toFinset.mpr
        ⟨hz,by linarith only [h₁],by linarith only [h₂]⟩,he⟩,hH⟩⟩
  intro i hi a ha h
  exact Nat.succ.inj (hy.mono.injOn (mem_range.mp (mem_filter.mp hi).1)
    (mem_range.mp (mem_filter.mp ha).1) h)

theorem stable_rim_rate {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ {A s : ℝ}, 0 < A → 0 < s → rimFactor*A*√s ≤ 1 →
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
        0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let t := (1/u)^((1:ℝ)/5)
          let S := latticeSites 0 u
          let L := (k:ℝ)*u
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
            ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
              BestPath S (fee (linePath p) id 0) x j →
              ((rimAll hu (s/t^2) (A/t^4) (linePath p) x j).card:ℝ) ≤ K*A*√s*L*t := by
  obtain ⟨K,hK,h⟩ := stable_rim_shifts hR hq
  refine ⟨K*(2*rimFactor),mul_pos hK (mul_pos (by norm_num) rimFactor_pos),?_⟩
  intro A s hA hs ha
  obtain ⟨n,hn,hsmall,hn'⟩ := rim_scale hA hs ha
  filter_upwards [h hA hs hn hsmall] with u h hu k hk hl hr
  intro t S L
  obtain ⟨E,hE,he⟩ := h hu k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx hb
  have hL : 0 < L := zero_lt_one.trans_le hl
  have ht : 0 < t := by unfold t; positivity
  refine (he p hp hx hb).trans ?_
  change K*L*t/n ≤ _
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ K*L*t)).trans_eq (by ring)

end OracleCount.GridCone
