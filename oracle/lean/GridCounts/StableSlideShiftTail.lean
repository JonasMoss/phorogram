module
public import GridCounts.StableSlideFlag
public import GridCounts.StableSlideShiftHit
import Mathlib.Tactic

/-! # A tail bound for flags on overlapping intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At spacing h, each length-L interval spans N = L/h shifts. The
expected forced count already includes this overlap factor, so a
single application of Markov's inequality controls all starts.
Real multiplicities allow a common bound across several directions.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_slide_shift_tail_real_max {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {h L γ : ℝ} {N : ℕ} {n : ℝ}, 0 < h → 0 < N → L = N*h → L ≤ 1 → 0 ≤ γ → 0 < n →
        ∀ (J : Finset ℕ) (E : ℕ → Set (Path × Path)),
          (∀ i ∈ J, MeasurableSet (E i)) →
          (∀ i ∈ J, n*lineLaw.real (E i) ≤ 2*exp 1*
            lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w}) →
          ∃ F : Set (Path × Path), lineLaw.real F ≤ q ∧ ∀ w ∉ F,
            ((J.filter fun i => w ∈ E i).card : ℝ) ≤ K*N/(n*max (√L) (1/((1/u)^((1:ℝ)/5)))) := by
  obtain ⟨C,hC,hc⟩ := stable_slide_shift_hit_max hR
  refine ⟨2*exp 1*C/q,by positivity,?_⟩
  filter_upwards [hc] with u hc k hk hl hr h L γ N n hh hN hL hL' hγ hn J E hE he
  have hp : 0 < L := by rw [hL]; positivity
  let f (i : ℕ) := (E i).indicator fun _ => (1:ℝ)
  let count (w : Path × Path) := ∑ i ∈ J, f i w
  have hi (i : ℕ) (hi : i ∈ J) : Integrable (f i) lineLaw :=
    (integrable_const _).indicator (hE i hi)
  have hcount (w) : count w = ((J.filter fun i => w ∈ E i).card : ℝ) := by
    simp only [count,f,Set.indicator,sum_boole]
  have hm : n*(∫ w, count w ∂lineLaw) ≤ 2*exp 1*(C*N/max (√L) (1/((1/u)^((1:ℝ)/5)))) := by
    unfold count
    have heq : (∑ i ∈ J, ∫ w, f i w ∂lineLaw) = ∑ i ∈ J, lineLaw.real (E i) :=
      sum_congr rfl fun i hi => integral_indicator_one (μ := lineLaw) (hE i hi)
    rw [integral_finsetSum _ hi,heq]
    have hs := sum_le_sum he
    rw [← mul_sum,← mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (hc k hk hl hr hh hN hL hL' hγ J) (by positivity))
  let B := (2*exp 1*C/q)*N/(n*max (√L) (1/((1/u)^((1:ℝ)/5))))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨{w | B ≤ count w},?_,fun w hw => (hcount w).symm.trans_le (not_le.mp hw).le⟩
  have hp : ∀ᵐ w ∂lineLaw, 0 ≤ count w :=
    ae_of_all _ fun w => (Nat.cast_nonneg _).trans_eq (hcount w).symm
  apply le_of_mul_le_mul_left _ hB
  refine (mul_meas_ge_le_integral_of_nonneg hp (integrable_finsetSum _ hi) B).trans ?_
  apply le_of_mul_le_mul_left _ hn
  refine hm.trans_eq ?_
  unfold B
  field_simp

theorem stable_slide_shift_tail_real {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {h L γ : ℝ} {N : ℕ} {n : ℝ}, 0 < h → 0 < N → L = N*h → L ≤ 1 → 0 ≤ γ → 0 < n →
        ∀ (J : Finset ℕ) (E : ℕ → Set (Path × Path)),
          (∀ i ∈ J, MeasurableSet (E i)) →
          (∀ i ∈ J, n*lineLaw.real (E i) ≤ 2*exp 1*
            lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w}) →
          ∃ F : Set (Path × Path), lineLaw.real F ≤ q ∧ ∀ w ∉ F,
            ((J.filter fun i => w ∈ E i).card : ℝ) ≤ K*N/(n*√L) := by
  obtain ⟨K,hK,h⟩ := stable_slide_shift_tail_real_max hR hq
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with u hu k hk hl hr h L γ N n hh hN hL hL' hγ hn J E hE he
  have hp : 0 < L := by rw [hL]; positivity
  obtain ⟨F,hF,hf⟩ := hu k hk hl hr hh hN hL hL' hγ hn J E hE he
  exact ⟨F,hF,fun w hw => (hf w hw).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hn.le))⟩

theorem stable_slide_shift_tail {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {h L γ : ℝ} {N n : ℕ}, 0 < h → 0 < N → L = N*h → L ≤ 1 → 0 ≤ γ → 0 < n →
        ∀ (J : Finset ℕ) (E : ℕ → Set (Path × Path)),
          (∀ i ∈ J, MeasurableSet (E i)) →
          (∀ i ∈ J, n*lineLaw.real (E i) ≤ 2*exp 1*
            lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*h) (i*h+L) γ w}) →
          ∃ F : Set (Path × Path), lineLaw.real F ≤ q ∧ ∀ w ∉ F,
            ((J.filter fun i => w ∈ E i).card : ℝ) ≤ K*N/(n*√L) := by
  obtain ⟨K,hK,h⟩ := stable_slide_shift_tail_real hR hq
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with u hu k hk hl hr h L γ N n hh hN hL hL' hγ hn
  exact hu k hk hl hr hh hN hL hL' hγ (Nat.cast_pos.mpr hn)

end OracleCount.GridCone
