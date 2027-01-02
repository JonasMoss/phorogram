module
public import GridCounts.LLNLimit
import Mathlib.Tactic

/-! # Centered counts per unit of time

For oracle/notes/ratio-one-general.md §5, Step 4 at signed prices.
The tiled region need not have a positive limiting length. For a nonempty
family put c = (number of windows) / T and apply the finite average bound
at threshold η / c. The factor c² from the second moment absorbs the 1/c
from packing. The empty family has zero fluctuation.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G b : ℕ → ℝ}
  {R D C A η ε ζ₀ β₀ : ℝ}

private theorem weighted_bound {c x p e t : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (he : 0 ≤ e) (ht : 0 ≤ t) (hη : 0 < η) :
    (x*(p/c) + e)/(η/c/2)^2 + t/(η/c/2) ≤
      (x*(p/1) + e)/(η/2)^2 + t/(η/2) := by
  calc
    _ = (x*p*c + e*c*c)/(η/2)^2 + t*c/(η/2) := by field_simp
    _ ≤ _ := by
      rw [div_one]
      refine add_le_add (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (sq_nonneg _))
        (div_le_div_of_nonneg_right (mul_le_of_le_one_right ht hc') (by positivity))
      · exact mul_le_of_le_one_right (mul_nonneg hx hp) hc'
      exact (mul_le_of_le_one_right (by positivity) hc').trans (mul_le_of_le_one_right he hc')

private theorem weighted_limit (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hR : 0 < R) (hD : 0 ≤ D) (hβ₀ : 0 ≤ β₀) (hC : 0 < C) (hA : 0 < A)
    (hη : 0 < η) (hε : 0 < ε) (hζ₀ : 0 < ζ₀) :
    ∃ ζ ∈ Ioc 0 ζ₀, ∃ e > (0:ℝ), ∀ᶠ n in atTop, ∀ {ι : Type} [Fintype ι]
      (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R),
      (Fintype.card ι : ℝ) ≤ cubeTime n →
      (∀ i j, i ≠ j → 1/cubeTime n ≤ |(w i).x-(w j).x|) →
      ∀ (a : CountExperiment f n C A w) (β : ι → ℝ) {S : ι → (Fin n → ℝ) → ℝ},
        (∀ i, |β i| ≤ β₀) → LLNSlopes f n R ζ D e w S →
        a.law.real {z | η * cubeTime n < |∑ i, a.fluctuation S β i z|} ≤ ε := by
  obtain ⟨B,hB,hm⟩ := lln_moment hf hp hg hR hC A hD hβ₀
  obtain ⟨L,hL,h⟩ := lln_parameters hB one_pos hA hR
    (log_grid_limit (by norm_num : (1:ℝ) ≤ 11/10) hg.fine hg.rate)
  let ζ := min ζ₀ (ε/2*η^2/L)
  have hz : 0 < ζ := lt_min hζ₀ (by positivity)
  have hsmall : L*ζ/η^2 + ε/2 ≤ ε := by
    have h₁ : L*ζ/η^2 ≤ ε/2 := by
      rw [div_le_iff₀ (by positivity),mul_comm L]
      exact (le_div_iff₀ hL).mp (min_le_right _ _)
    linarith
  obtain ⟨K,hK,e,he,ht⟩ := h ζ η (ε/2) hz hη (half_pos hε)
  refine ⟨ζ,⟨hz,min_le_left _ _⟩,e,he,?_⟩
  have hT : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht,hm,hg.fine.eventually_ge_atTop 1,hT.eventually_gt_atTop 0,
    (hT.const_div_atTop 1).eventually (gt_mem_nhds hz)] with n ht' hm' hΛ hn hd'
  intro ι _ w hcard hsep a β S hβ hs
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp [not_lt.mpr (mul_pos hη hn).le, hε.le]
  have hd : 0 < 1/cubeTime n := by positivity
  have hι : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c := (Fintype.card ι : ℝ) / cubeTime n
  have hc : 0 < c := div_pos hι hn
  have hc' : c ≤ 1 := (div_le_one hn).mpr hcard
  have hlen : c ≤ Fintype.card ι * (1/cubeTime n) := by rw [← mul_div_assoc,mul_one]
  have hb := a.finite_bound hf.continuousOn hΛ hs hβ
    hB hm' hK he (div_pos hη hc) hz hd hc hlen hsep
  refine (measureReal_mono ?_).trans (hb.trans (le_trans ?_ ((ht' _ hd hd'.le).trans hsmall)))
  · intro z hz'
    simp only [mem_ofPred_eq,abs_div,abs_of_pos hι,div_lt_div_iff₀ hc hι] at hz' ⊢
    unfold c
    rw [mul_div_assoc',lt_div_iff₀ hn]
    linarith only [mul_lt_mul_of_pos_right hz' hι]
  have hΛ' : 0 < G n/cubeTime n := one_pos.trans_le hΛ
  exact weighted_bound hc hc' (by positivity) (by positivity) (by positivity)
    (by positivity) hη

/-- Step 4 at bounded signed prices. Both slope rules use the same experiment, for
any number of separated windows up to T, including no windows. -/
theorem price_weighted_lln (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hR : 0 < R) (hD : 0 ≤ D) (hβ₀ : 0 ≤ β₀) (hη : 0 < η) (hε : 0 < ε) (hζ₀ : 0 < ζ₀) :
    ∃ ζ ∈ Ioc 0 ζ₀, ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ n in atTop,
      ∀ {ι : Type} [Fintype ι] (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R),
      (Fintype.card ι : ℝ) ≤ cubeTime n →
      (∀ i j, i ≠ j → 1/cubeTime n ≤ |(w i).x-(w j).x|) →
      (∀ i, (w i).x ∈ Icc ζ (1-ζ)) →
      Nonempty (CountExperiment f n C A w) ∧
      ∀ (a : CountExperiment f n C A w) (β : ι → ℝ), (∀ i, |β i| ≤ β₀) →
        (∀ s : ι → ℝ, (∀ i, |s i| ≤ D) →
          a.law.real {z | η * cubeTime n <
            |∑ i, a.fluctuation (fun j _ => s j) β i z|} ≤ ε) ∧
        (∀ χ : ι → ℝ → ℝ, (∀ i, LocalCutoff ζ (w i).x (χ i)) →
          a.law.real {z | η * cubeTime n <
            |∑ i, a.fluctuation (fun j => cutSlope (χ j) (b n) (w j).x) β i z|} ≤ ε) := by
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  obtain ⟨C,hC,A,hA,ha⟩ := count_experiments hf' hR
  obtain ⟨M,hM,hr⟩ := lln_reflected_slopes hf hp hb hlog hnb hR
  obtain ⟨ζ,hz,e,he,ht⟩ := weighted_limit hf hp hg hR (add_nonneg hD hM) hβ₀ hC hA hη hε hζ₀
  refine ⟨ζ,hz,C,hC,A,hA,?_⟩
  filter_upwards [ha,ht,hr ζ e hz.1 he,
    lln_fixed_slopes (D := D+M) hf.continuousOn hR hz.1 he] with n ha' ht' hr' hs'
  intro ι _ w hcard hsep hx
  refine ⟨ha' w,fun a β hβ => ⟨fun s hs => ?_,fun χ hχ => ?_⟩⟩
  · exact ht' w hcard hsep a β hβ (hs' w hx s (fun i => (hs i).trans (le_add_of_nonneg_right hM)))
  have hS := hr' w hx χ hχ
  refine ht' w hcard hsep a β hβ ⟨hS.meas,?_,hS.pair⟩
  intro i
  obtain ⟨U,hm,hu,hs⟩ := hS.small i
  exact ⟨U,hm,hu,fun X hX => (hs X hX).trans (le_add_of_nonneg_left hD)⟩

end OracleCount.GridCone
