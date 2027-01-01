module

public import JumpRisk.Main
public import JumpRisk.Weights.RateLimit
public import JumpRisk.Weights.Turn
public import JumpRisk.Weights.Clip

/-! # A pilot that averages dyadic trees with likelihood weights

`likPilot α θ J σ` is computed from the whole sample X of size n, with the numbers 0 < α < 1 and
0 ≤ θ < 1, the depth J n and the shifts σ₁,…,σ_S:

* `prior` is a prior on dyadic trees of constants and lines of depth at most J n, with N = n/(1-θ),
* `treeMix` is the mean of the densities under this prior, weighted by lik^α. The likelihood `lik`
  contains nθ/(1-θ) even pseudo-observations,
* `shiftMean` applies this to the sample shifted by σᵢ around the circle, shifts the result back
  and averages over i,
* `likPilot` subtracts θ, divides by 1-θ and clips to [0, 2 top X], where top X is the largest
  height of the histogram with ⌈n^{3/4}⌉ equal bins.

`shift_rate`: the Hellinger risk of `shiftMean` is o(n^{-2/3}). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot FrequencyRule Weights

/-- The mean over the shifts σ₁,…,σ_S. -/
def shiftMean {S n : ℕ} (α θ : ℝ) (J : ℕ) (σ : Fin S → ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ i, treeMix α θ J (fun j => turn (σ i) (X j)) (turn (σ i) x)) / S

/-- **The average of trees with likelihood weights.** -/
def likPilot {S : ℕ} (α θ : ℝ) (J : ℕ → ℕ) (σ : Fin S → ℝ) (n : ℕ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  min (2 * top X) (max 0 ((shiftMean α θ (J n) σ X x - θ) / (1 - θ)))

namespace Weights
variable {f F : ℝ → ℝ} {S n : ℕ} {α θ c M : ℝ} {J : ℕ → ℕ} {σ : Fin S → ℝ}

theorem treeMix_meas (hθ : θ < 1) (α : ℝ) (J : ℕ) :
    Measurable (Function.uncurry (treeMix (n := n) α θ J)) := by
  have := prior_prob (N := n / (1-θ)) (div_nonneg (Nat.cast_nonneg n) (sub_pos.2 hθ).le) J
    zero_le_one
  exact measurable_mix (dens_meas J 0 1) α θ

theorem shiftMean_meas (hθ : θ < 1) (α : ℝ) (J : ℕ) (σ : Fin S → ℝ) :
    Measurable (Function.uncurry (shiftMean (n := n) α θ J σ)) := by
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  refine (treeMix_meas hθ α J).comp (f := fun p : (Fin n → ℝ) × ℝ =>
    (fun j => turn (σ i) (p.1 j), turn (σ i) p.2)) (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun j =>
      (turn_meas (σ i)).comp ((measurable_pi_apply j).comp measurable_fst)
  · exact (turn_meas _).comp measurable_snd

theorem likPilot_meas (hθ : θ < 1) (α : ℝ) (J : ℕ → ℕ) (σ : Fin S → ℝ) (n : ℕ) :
    Measurable (Function.uncurry (likPilot α θ J σ n)) :=
  ((top_meas.comp measurable_fst).const_mul 2).min
    (measurable_const.max (((shiftMean_meas hθ α (J n) σ).sub_const θ).div_const _))

theorem likPilot_mem (X : Fin n → ℝ) (x : ℝ) :
    0 ≤ likPilot α θ J σ n X x ∧ likPilot α θ J σ n X x ≤ 2 * bins n :=
  ⟨le_min (mul_nonneg two_pos.le (top_mem X).1) (le_max_left _ _),
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (top_mem X).2 two_pos.le)⟩

theorem likPilot_l2 (hθ : θ < 1) (α : ℝ) (J : ℕ → ℕ) (σ : Fin S → ℝ) (n : ℕ) :
    L2Pilot (likPilot α θ J σ n) where
  meas := likPilot_meas hθ α J σ n
  memLp X := .of_bound ((likPilot_meas hθ α J σ n).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2 * bins n) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (likPilot_mem X x).1]; exact (likPilot_mem X x).2)

/-- The Hellinger risk of the mean over the shifts. -/
theorem shift_rate (s : Setup F θ c M) (h0F : ∀ x, x ∉ Ioc (0:ℝ) 1 → F x = 0)
    (hv : BoundedVariationOn F univ) (h0 : 0 < α) (h1 : α < 1) (hS : 0 < S)
    (hσ : ∀ i, σ i ∈ Icc (0:ℝ) 1) (hJ : ∀ n, n ≤ 2 ^ J n) :
    (∀ᶠ n : ℕ in atTop,
      Integrable (fun X => hell (shiftMean α θ (J n) σ X) (mixed θ F)) (GeneralPilot.sampleLaw F n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ) ^ (2/3:ℝ) *
      ∫ X, hell (shiftMean α θ (J n) σ X) (mixed θ F) ∂GeneralPilot.sampleLaw F n) atTop (𝓝 0) := by
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hθ := s.θ1
  have bv (i : Fin S) : BoundedVariationOn (mixed θ (spin F (σ i))) (Icc 0 1) := by
    have h2 : LipschitzWith 1 fun y : ℝ => (1-θ) * y + θ := .of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show (1-θ) * x + θ - ((1-θ) * y + θ) = (1-θ) * (x - y) by ring, abs_mul,
        abs_of_pos (sub_pos.2 hθ)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [s.θ0])
    exact (h2.comp_boundedVariationOn (spin_bv hv (σ i))).mono (subset_univ _)
  have hi (i : Fin S) := tree_rate (spin_setup s h0F (hσ i).1 (hσ i).2) (bv i) h0 h1 hJ
  -- one shift, moved back
  have mt (i : Fin S) (n : ℕ) (Y : Fin n → ℝ) : Measurable (treeMix α θ (J n) Y) :=
    (treeMix_meas hθ α (J n)).comp (measurable_const.prodMk measurable_id)
  have hh (i : Fin S) (n : ℕ) (X : Fin n → ℝ) :
      hell (fun x => treeMix α θ (J n) (fun j => turn (σ i) (X j)) (turn (σ i) x)) (mixed θ F) =
        hell (treeMix α θ (J n) fun j => turn (σ i) (X j)) (mixed θ (spin F (σ i))) :=
    turn_hell h0F s.meas (hσ i).1 (hσ i).2 (mt i n _)
  have mh (i : Fin S) (n : ℕ) : Measurable fun Y : Fin n → ℝ =>
      hell (treeMix α θ (J n) Y) (mixed θ (spin F (σ i))) :=
    measurable_hell (treeMix_meas hθ α (J n)) (spin_setup s h0F (hσ i).1 (hσ i).2).mixed_meas
  have mp (i : Fin S) (n : ℕ) := turn_sample s h0F (hσ i).1 (hσ i).2 n
  -- the mean of the losses bounds the loss of the mean
  have hle (n : ℕ) : ∀ᵐ X ∂GeneralPilot.sampleLaw F n, hell (shiftMean α θ (J n) σ X) (mixed θ F) ≤
      (∑ i, hell (treeMix α θ (J n) fun j => turn (σ i) (X j)) (mixed θ (spin F (σ i)))) / S := by
    refine s.sample_ae.mono fun X hX => ?_
    have hN : 0 ≤ (n:ℝ) / (1-θ) := div_nonneg (Nat.cast_nonneg n) (sub_pos.2 hθ).le
    have := prior_prob hN (J n) zero_le_one
    have hz (i : Fin S) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
        0 ≤ treeMix α θ (J n) (fun j => turn (σ i) (X j)) (turn (σ i) x) ∧
        treeMix α θ (J n) (fun j => turn (σ i) (X j)) (turn (σ i) x) ≤ 2 ^ J n :=
      (mix_hell (spin_setup s h0F (hσ i).1 (hσ i).2) (dens_fam hN (J n)) h0
        fun j => turn_mem (hσ i).1 (hσ i).2 (hX j)).1 _ (turn_mem (hσ i).1 (hσ i).2 hx)
    have mi (i : Fin S) : Measurable fun x =>
        treeMix α θ (J n) (fun j => turn (σ i) (X j)) (turn (σ i) x) :=
      (mt i n _).comp (turn_meas _)
    have ii (i : Fin S) : Integrable (fun x => (√(treeMix α θ (J n) (fun j => turn (σ i) (X j))
        (turn (σ i) x)) - √(mixed θ F x)) ^ 2) unitVol :=
      unit_int (B := 2 ^ J n + (M+1)) (((mi i).sqrt.sub s.mixed_meas.sqrt).pow_const 2) fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact hell_pt_le (hz i x hx).1 (hz i x hx).2 (s.mixed_nonneg _) (s.mixed_le _)
    simp only [← hh]
    simp only [hell, interval_eq]
    rw [← integral_finsetSum _ fun i _ => ii i, ← integral_div]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_finsetSum _ fun i _ => ii i).div_const _) (unit_ae.mono fun x hx => ?_)
    exact average_pt hS (fun i => (hz i x hx).1) (s.mixed_nonneg x)
  have iev : ∀ᶠ n : ℕ in atTop, ∀ i, Integrable (fun X : Fin n → ℝ =>
      hell (treeMix α θ (J n) fun j => turn (σ i) (X j)) (mixed θ (spin F (σ i)))) (GeneralPilot.sampleLaw F n) := by
    refine eventually_all.2 fun i => (hi i).1.mono fun n hn => ?_
    exact (mp i n).integrable_comp_of_integrable hn
  have ms (n : ℕ) : Measurable fun X : Fin n → ℝ => hell (shiftMean α θ (J n) σ X) (mixed θ F) :=
    measurable_hell (shiftMean_meas hθ α (J n) σ) s.mixed_meas
  constructor
  · refine iev.mono fun n hn => ?_
    refine ((integrable_finsetSum Finset.univ fun i _ => hn i).div_const S).mono'
      (ms n).aestronglyMeasurable ((hle n).mono fun X hX => ?_)
    rw [Real.norm_of_nonneg (hell_nonneg _ _)]; exact hX
  · have hl : Tendsto (fun n => (∑ i, hellRisk α θ (spin F (σ i)) J n) / S) atTop (𝓝 0) := by
      have := (tendsto_finsetSum Finset.univ fun i _ => (hi i).2).div_const (S:ℝ)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (integral_nonneg fun _ => hell_nonneg _ _)) ?_ hl
    refine iev.mono fun n hn => ?_
    have h3 := integral_mono_of_nonneg (ae_of_all _ fun _ => hell_nonneg _ _)
      ((integrable_finsetSum Finset.univ fun i _ => hn i).div_const S) (hle n)
    rw [integral_div, integral_finsetSum _ fun i _ => hn i] at h3
    have h4 (i : Fin S) : ∫ X, hell (treeMix α θ (J n) fun j => turn (σ i) (X j))
        (mixed θ (spin F (σ i))) ∂GeneralPilot.sampleLaw F n =
        ∫ Y, hell (treeMix α θ (J n) Y) (mixed θ (spin F (σ i))) ∂GeneralPilot.sampleLaw (spin F (σ i)) n := by
      rw [← (mp i n).map_eq, integral_map (mp i n).measurable.aemeasurable
        (mh i n).aestronglyMeasurable]
    simp only [h4] at h3
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    simp only [hellRisk, ← Finset.mul_sum, mul_div_assoc]

end Weights
end OracleCount.JumpRisk
