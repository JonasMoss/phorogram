module
public import GridCounts.StableThickLaw
public import GridCounts.StableThickCells
public import GridCounts.StableWidthCoupling
public import GridCounts.ConeSampleExample
public import GridCounts.StableRunBin
import Mathlib.Tactic

/-! # Largest local count of wide bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At fixed block depth d, use the fourth moment of each visit factor
to pay for all 2^d blocks. The mesh affects only the finer depth m
at which endpoints of wide bins are separated.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal
open ProbabilityTheory OracleCount.Penalised.Local

theorem stable_thick_visits :
    ∃ A ≥ (0:ℝ), ∀ {n d m : ℕ} {T : ℝ}, 1 ≤ n → 1 ≤ d → 1 ≤ (n:ℝ)*width (d+m) →
      0 < T → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {Z : Ω → Fin n → ℝ}, MeasurePreserving Z μ (iidLaw linearLaw n) →
        ∃ F : Set Ω, μ.real F ≤ 2^d*(A/T^4) ∧
          ∀ᵐ ω ∂μ, ω ∉ F → ∀ k < 2^d, ∃ U ≤ T, BlockVisits (sampleTimes n (Z ω)) d k m U := by
  obtain ⟨A,hA,h⟩ := visit_block
  refine ⟨A,hA,?_⟩
  intro n d m T hn hd hm hT Ω _ μ _ Z hZ
  have ht : 0 < cubeTime n := by unfold cubeTime; positivity
  choose U _ _ hi hb ha using fun k : Fin (2^d) =>
    h n d k.val m _ ht (cubeTime_cube n).symm hd k.isLt hm
  let F (k : Fin (2^d)) := {ω | T^4 ≤ U k (Z ω)^4}
  have hf (k) : μ.real (F k) ≤ A/T^4 := by
    rw [le_div_iff₀' (by positivity : 0 < T^4)]
    have hj : Integrable (fun ω => U k (Z ω)^4) μ := hZ.hasLaw.integrable_comp (hi k)
    refine (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => by positivity) hj _).trans ?_
    exact (hZ.hasLaw.integral_comp (hi k).aestronglyMeasurable).trans_le (hb k)
  refine ⟨⋃ k, F k,(measureReal_iUnion_fintype_le F).trans
    ((Finset.sum_le_sum fun k _ => hf k).trans_eq (by simp)),?_⟩
  filter_upwards [hZ.quasiMeasurePreserving.ae (ae_all_iff.mpr ha)] with ω hω hF k hk
  let i : Fin (2^d) := ⟨k,hk⟩
  refine ⟨U i (Z ω),?_,hω i⟩
  exact le_of_not_gt fun h' => hF (mem_iUnion.mpr ⟨i,pow_le_pow_left₀ hT.le h'.le 4⟩)

theorem stable_thick_block :
    ∃ A ≥ (0:ℝ), ∀ {d m : ℕ} {u L R b T q : ℝ}, 1 ≤ d → 0 < u → 0 < L → L ≤ R →
      width (d+m) ≤ b/L → 0 < T → 0 < q →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q + 2^d*(A/T^4) ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 L (1/4) (linePath p) x j →
          ∀ k < 2^d, ((thickBins L b d k x j).card:ℝ) ≤
            (1+(2*(R^3/12+1/4)+2))*T*√((2:ℝ)^m) := by
  obtain ⟨A,hA,h⟩ := stable_thick_visits
  refine ⟨A,hA,?_⟩
  intro d m u L R b T q hd hu hL hR hb hT hq
  let D := 1+(2*(R^3/12+1/4)+2)
  have hR' := hL.trans_le hR
  have hD : 0 ≤ D := by unfold D; positivity
  let S := latticeSites 0 u
  let P := fun x j => ∃ k < 2^d, D*T*√((2:ℝ)^m) < ((thickBins L b d k x j).card:ℝ)
  have hs := sampleSites_finite 0 0 L hu
  refine ⟨{p | linePath p ∈ thickFail S L P},?_,?_⟩
  · obtain ⟨n,hn,hm,Ω,mo,μ,hμ,Z,W,E,hZ,hW,_,hE,hg⟩ := stable_width_coupling (d+m-1)
      (by positivity : 0 < (u/L)/2) hq
    rw [show 1+(d+m-1) = d+m by omega] at hm
    obtain ⟨F,hF,hf⟩ := h hn hd hm hT hZ
    have hw := hW.toIsPreBrownianReal
    rw [thickFail_law hs hL P hw]
    refine le_trans ?_ ((measureReal_union_le E F).trans (add_le_add hE hF))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hg,hf,hw.eval_zero_ae_eq_zero] with ω hω hf' hz
    rintro ⟨x,j,hx,⟨k,hk,hk'⟩,hc⟩
    by_contra hbad
    obtain ⟨Y,hY,hY'⟩ := hω (fun he => hbad (Or.inl he))
    obtain ⟨U,hU,hv⟩ := hf' (fun he => hbad (Or.inr he)) k hk
    exact hk'.not_ge ((hx.thickBins_contact hL hR hu hz hc Y hY hY' hb hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hD) (sqrt_nonneg _)))
  · intro p hp x j hx k hk
    refine le_of_not_gt fun h' => hp ⟨x,j,hx.1,⟨k,hk,h'⟩,?_⟩
    have hj : 0 < j := by
      by_contra! hj
      have he := hx.1.right
      rw [Nat.eq_zero_of_le_zero hj,hx.1.left] at he
      exact hL.ne he
    have hc := hx.chord_cost hs hj le_rfl
    rw [hx.1.left,hx.1.right] at hc
    linarith only [hc]

end OracleCount.GridCone
