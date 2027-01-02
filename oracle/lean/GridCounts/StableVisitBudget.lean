module
public import GridCounts.StableLongBridgeCell
public import GridCounts.StableSlideShiftTail
import Mathlib.Tactic

/-! # Counting avoided cells with an exterior prediction

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After summing the relative probability bound, the cost of a near contact
is proportional to η. The grid of candidate cells can be arbitrarily large.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_budget_rate {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ η > (0:ℝ), η ≤ 1/2 →
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {D : ℝ} {N : ℕ}, 0 < D → 2*D ≤ 1 → 0 < N →
        √(2*π*u) ≤ 2*η*(D^2/4)*√N → ∀ J : Finset ℕ,
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ((J.filter fun i : ℕ => p ∈ longBridgeCell (latticeSites 0 u) (u*k)
            (i*D) (i*D+2*D) u (D^2/4) η N).card:ℝ) ≤ C*η/√D := by
  obtain ⟨K,hK,ht⟩ := stable_slide_shift_tail_real hR hq
  refine ⟨16*K,by positivity,?_⟩
  intro η hη hη'
  filter_upwards [ht,self_mem_nhdsWithin] with u ht hu k hk hl hr D N hD hd hn hc J
  change 0 < u at hu
  let U (i : ℕ) := longBridgeCell (latticeSites 0 u) (u*k) (i*D) (i*D+2*D) u (D^2/4) η N
  have h (i : ℕ) := longBridge_cell_bound (sampleSites_finite 0 0 (u*k) hu)
    (show 0 ≤ (i:ℝ)*D by positivity) (c:=i*D+2*D) hu (by positivity : 0 ≤ D^2/4) hη hη' hn hc
  obtain ⟨E,hE,hf⟩ := ht k hk hl hr (N:=2) (n:=1/(8*η)) (γ:=0) hD
    (by decide) (by norm_num : 2*D = ((2:ℕ):ℝ)*D) hd le_rfl (by positivity) J U
    (fun i _ => (h i).1) (by
      intro i _
      rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 8*η)]
      refine (h i).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_mul_of_one_le_left measureReal_nonneg
        (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]))
  refine ⟨E,hE,fun p hp => (hf p hp).trans ?_⟩
  push_cast
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show D ≤ 2*D by linarith))
      (by positivity : 0 ≤ 1/(8*η)))).trans ?_
  field_simp
  linarith

theorem stable_visit_budget {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ η > (0:ℝ), η ≤ 1/2 ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {D : ℝ} {N : ℕ}, 0 < D → 2*D ≤ 1 → 0 < N →
        √(2*π*u) ≤ 2*η*(D^2/4)*√N → ∀ J : Finset ℕ,
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ((J.filter fun i : ℕ => p ∈ longBridgeCell (latticeSites 0 u) (u*k)
            (i*D) (i*D+2*D) u (D^2/4) η N).card:ℝ) ≤ ε/√D := by
  obtain ⟨C,hC,h⟩ := stable_visit_budget_rate hR hq
  let η := min (1/2) (ε/C)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/2 := min_le_left _ _
  have he : C*η ≤ ε := (le_div_iff₀' hC).mp (min_le_right _ _)
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [h η hη hη'] with u hu k hk hl hr D N hD hd hn hc J
  obtain ⟨E,hE,hf⟩ := hu k hk hl hr hD hd hn hc J
  exact ⟨E,hE,fun p hp => (hf p hp).trans (div_le_div_of_nonneg_right he (sqrt_nonneg D))⟩

end OracleCount.GridCone
