module
public import GridCounts.StableRegionalRoot
import Mathlib.Tactic

/-! # Fourth powers as weights in the tree

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Normalize the local fourth powers before conditioning. One random
variable bounds the logarithmic cost for every choice of leaves.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

theorem regional_factors :
    ∃ B ≥ (1:ℝ), ∀ {n d m : ℕ}, 1 ≤ n → 1 ≤ d → 1 ≤ (n:ℝ)*width (d+m) →
      ∃ U : ℕ → Batch → ℝ,
        (∀ l, Measurable[regionField (treeCell d 0 l)] (U l)) ∧
        (∀ l, (∫⁻ w, ENNReal.ofReal ((U l w)^4 / B) ∂poissonSample uniformTime n) ≤ 3) ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ l < 2^d,
          BlockVisits (sampleTimes n X) d l m (U l (sampleTimes n X)) := by
  obtain ⟨A,hA,h⟩ := regional_block
  refine ⟨A+1,by linarith,?_⟩
  intro n d m hn hd hh
  have ht : 0 < cubeTime n := by unfold cubeTime; positivity
  have he (l : ℕ) : ∃ U : Batch → ℝ, Measurable[regionField (treeCell d 0 l)] U ∧
      (∫⁻ w, ENNReal.ofReal ((U w)^4 / (A+1)) ∂poissonSample uniformTime n) ≤ 3 ∧
      (l < 2^d → ∀ᵐ X ∂iidLaw linearLaw n, BlockVisits (sampleTimes n X) d l m (U (sampleTimes n X))) := by
    by_cases hl : l < 2^d
    · obtain ⟨U,hU,_,hi,hb,ha⟩ := h n d l m _ ht (cubeTime_cube n).symm hd hl hh
      rw [← regional_cell d 0 l] at hU
      refine ⟨U,hU,?_,fun _ => ha⟩
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ fun _ => by positivity),
        integral_div]
      refine (ENNReal.ofReal_le_ofReal (show _ ≤ 1 from
        (div_le_one (by positivity : 0 < A+1)).mpr (hb.trans (le_add_of_nonneg_right one_pos.le)))).trans ?_
      norm_num
    exact ⟨fun _ => 0,measurable_const,by simp,fun h => (hl h).elim⟩
  choose U hm hb ha using he
  refine ⟨U,hm,hb,?_⟩
  exact ae_all_iff.mpr fun l => ae_all_iff.mpr fun hl => ha l hl

private theorem regional_charge {B M Z U : ℝ} {p : ℕ} (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hZ : Z ≤ M) (h : B*exp M*regionalRatio^p ≤ U) :
    ENNReal.ofReal (exp (Z + (p:ℝ)*(4*log regionalRatio))) ≤ ENNReal.ofReal (U^4/B) := by
  have hr := regionalRatio_pos
  have hb := zero_lt_one.trans_le hB
  apply ENNReal.ofReal_le_ofReal
  rw [exp_add,exp_natCast_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,exp_natCast_mul,
    exp_log hr,pow_right_comm,le_div_iff₀ hb]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 4)
  rw [mul_pow,mul_pow,mul_right_comm _ _ B,mul_comm _ B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_self_pow₀ hB (by decide))
    ((exp_le_exp.mpr hZ).trans (le_self_pow₀ (one_le_exp hM) (by decide)))
    (by positivity) (by positivity)) (by positivity)

theorem regional_leaves {q : ℝ} (hq : 0 < q) :
    ∃ T > (0:ℝ), ∀ {n h m k : ℕ}, 1 ≤ n → k < 2 → 1 ≤ (n:ℝ)*width (1+h+m) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {Z : Ω → Fin n → ℝ}, MeasurePreserving Z μ (iidLaw linearLaw n) →
        ∃ G : Set Ω, μ.real G ≤ q ∧
          ∀ᵐ ω ∂μ, ω ∉ G → ∃ U : ℕ → ℝ,
            (∀ l < 2^(1+h), BlockVisits (sampleTimes n (Z ω)) (1+h) l m (U l)) ∧
            ∀ p : ℕ, ∀ A : Finset ℕ, (∀ l ∈ A, l/2^h = k) →
              (∀ l ∈ A, T*regionalRatio^p ≤ U l) →
              (p:ℝ)*(4*log regionalRatio)*A.card ≤ log 3 * (nodes h A:ℝ) := by
  obtain ⟨B,hB,h⟩ := regional_factors
  obtain ⟨C,hC,hh⟩ := regional_tree
  let M := (C+1)/q
  have hM : 0 < M := by unfold M; positivity
  refine ⟨B*exp M,by positivity,?_⟩
  intro n d m k hn hk hm Ω _ μ _ Z hZ
  obtain ⟨U,hU,hf,ha⟩ := h hn (by omega) hm
  let F l w := ENNReal.ofReal ((U l w)^4 / B)
  obtain ⟨V,hi,hv,hb,hg⟩ := hh hn hk F
    (fun l => (((hU l).pow_const 4).div_const B).ennreal_ofReal) hf
  have hi' := hZ.hasLaw.integrable_comp hi
  have hb' := (hZ.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le hb
  have hv' : 0 ≤ᵐ[μ] V ∘ Z := ae_of_all _ fun ω => hv (Z ω)
  refine ⟨{ω | M ≤ V (Z ω)},?_,?_⟩
  · refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg hv' hi' M).trans
      (hb'.trans ?_)) hM
    unfold M
    rw [div_mul_cancel₀ _ hq.ne']
    linarith
  filter_upwards [hZ.quasiMeasurePreserving.ae ha,hZ.quasiMeasurePreserving.ae hg]
    with ω hw hω hG
  refine ⟨fun l => U l (sampleTimes n (Z ω)),hw,?_⟩
  intro p A hA ht
  exact hω p A hA fun l hl => regional_charge hB hM.le (not_le.mp hG).le (ht l hl)

end OracleCount.GridCone
