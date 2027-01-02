module

public import TwoNormal.TowerMove
import Mathlib.Tactic

/-!
# The two harmless changes

No change, and the bumps. The bumps are smooth and small by `Bumped`. Here we add that they are
constant off a small set.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ}

theorem active_empty {f : ℝ → ℝ} (hf : ∀ x, deriv f x = 0) : active f = ∅ :=
  eq_empty_of_forall_notMem fun x hx => hx.2 (hf x)

/-- No change. -/
theorem harmless_zero : Harmless fun _ _ _ _ _ => 0 := fun h K J hh _ => by
  refine ⟨fun _ => contDiff_const, fun i ε hε => .of_forall fun _ x => ?_,
    fun σ hσ => .of_forall fun _ => ?_, .of_forall fun _ => ⟨?_, fun _ _ => rfl⟩⟩
  · have : iteratedFDeriv ℝ i (fun _ : ℝ => (0 : ℝ)) = 0 := iteratedFDeriv_zero
    rw [this]; simpa using hε.le
  · rw [active_empty fun x => deriv_const x 0]; simpa using hσ.le
  · simpa using hh.shape

theorem req_zero (h1 : FirstStage) : Req (fun _ _ _ _ _ => 0) id mixedVar := fun ε hε => by
  obtain ⟨ϖ, h0, h2⟩ := h1 ε hε
  exact ⟨ϖ, h0, fun h K J hh hJ hp => by simpa using h2 h K J hh hJ hp⟩

/-- The height at the middle of a flat interval. -/
theorem half_le_mid (hh : Level h) (hJ : Flats h J) (k : Fin K) : 1 / 2 ≤ h (mid (J k)) := by
  obtain ⟨-, -, e1, e2⟩ := flat_facts hh hJ k
  have hm : mid (J k) ∈ J k := by
    refine e2.superset ?_
    unfold mid; constructor <;> linarith
  obtain ⟨c, hc, hs⟩ := (hJ.flat k).sides
  have mem {y : ℝ} (hy : h y = c) : y ∈ Icc (0 : ℝ) 1 := by
    by_contra h1; rw [hh.domain.support y h1] at hy; exact hc.ne hy
  obtain ⟨h1, h2⟩ := hs _ hm
  obtain ⟨y, y1, y2⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨z, z1, z2⟩ := (h2.and self_mem_nhdsWithin).exists
  exact hh.low _ ⟨(mem y1).1.trans (le_of_lt y2), (le_of_lt z2).trans (mem z1).2⟩

/-- The slope of the bumps is 0 off short intervals. -/
theorem bump_active (hh : Level h) (hJ : Flats h J) (hn : 1 < n) :
    volume.real (active (bumpSum h J n)) ≤ K * (2 * θ n) := by
  have hθ := θ_pos hn
  have hc k := half_le_mid hh hJ k
  let I (k : Fin K) : Set ℝ := Icc (mid (J k)) (mid (J k) + 2 * θ n)
  have h1 : active (bumpSum h J n) ⊆ ⋃ k, I k := by
    intro x hx
    by_contra h2
    have hcl : IsClosed (⋃ k, I k) := isClosed_iUnion_of_finite fun _ => isClosed_Icc
    have h3 : bumpSum h J n =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcl.isOpen_compl.mem_nhds h2] with y hy
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Bumps.bump_zero, mul_zero]
      intro h4
      refine hy (mem_iUnion.2 ⟨k, ?_⟩)
      have c0 : 0 < h (mid (J k)) := by linarith [hc k]
      have h5 := (div_pos_iff_of_pos_right hθ).1 h4.1
      have h6 := (div_lt_one hθ).1 h4.2
      have h7 := pos_of_mul_pos_left h5 c0.le
      exact ⟨by linarith, by nlinarith [hc k]⟩
    exact hx.2 (by rw [h3.deriv_eq, deriv_const])
  have h2 : volume (⋃ k, I k) ≠ ⊤ :=
    ((measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun k _ =>
      measure_Icc_lt_top)).ne
  refine (measureReal_mono h1 h2).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (2 * θ n) fun k _ => ?_).trans (by simp)
  simp only [I]
  rw [Real.volume_real_Icc_of_le (by linarith)]; linarith

/-- The bumps for the sample size `N j`. -/
def bumpChange (N : ℕ → ℕ) : Change := fun h _ J j => bumpSum h J (N j)

theorem harmless_bump (hB : Bumped) {N : ℕ → ℕ} (hN : StrictMono N) : Harmless (bumpChange N) :=
    fun h K J hh hJ => by
  obtain ⟨b1, b2, C, b3⟩ := hB h K J hh hJ
  have hN := hN.tendsto_atTop
  refine ⟨fun j => b1 _, fun i ε hε => hN.eventually (b2 i ε hε), fun σ hσ => ?_, ?_⟩
  · have h1 : Tendsto (fun n => K * (2 * θ n)) atTop (𝓝 0) := by
      simpa using (tendsto_θ.const_mul 2).const_mul (K : ℝ)
    filter_upwards [hN.eventually (h1.eventually_lt_const hσ),
      hN.eventually (eventually_gt_atTop 1)] with j h2 h3
    exact (bump_active hh hJ h3).trans h2.le
  · filter_upwards [hN.eventually b3] with j ⟨h1, h2, _⟩
    refine ⟨h1, fun x hx => ?_⟩
    have := h2.off x hx
    simpa [bumped, bumpChange] using this

theorem req_bump {N : ℕ → ℕ} {s : ℝ} (h2 : SecondStage N s) :
    Req (bumpChange N) N (mixedWith s) := h2

end TwoNormal
