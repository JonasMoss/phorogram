module
public import GridCounts.JumpSplitBoundary
public import GridCounts.JumpBlock
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-! # Comparing the optimal count to a sum of block counts

For oracle/notes/ratio-one-general.md §§1 and 3, hypothesis (J).
Shift both terms of the boundary discrepancy together. The stationary
count then cancels exactly between the full interval and its blocks.
This comparison itself needs no independence of the blocks.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u : ℝ} {k : ℕ}

theorem jump_discrepancy_law (hk : 0 < k) (hu : 0 < u) (i : ℕ) (β : ℝ) :
    IdentDistrib (fun p => (lineBins k u β p:ℝ) - jumpHalf k u β 0 p)
      (fun p => jumpBlock k i u β p - jumpHalf k u β (u*((i:ℝ)*k)) p) lineLaw lineLaw := by
  let a := u*((i:ℝ)*k)
  let A := fun j : ℕ => {W : ℝ → ℝ |
    (fun t => W (u*j+t) - W (u*j)) ∈ stableHit u (linePrice u β)}
  have ha (j) : MeasurableSet (A j) :=
    (measurableSet_stableHit hu _).preimage
      (show Measurable (fun (W : ℝ → ℝ) t => W (u*j+t) - W (u*j)) by
        refine measurable_pi_iff.mpr fun t => ?_
        fun_prop)
  let F := fun W : ℝ → ℝ =>
    (leastBins (latticeSites 0 u) (fee W id (linePrice u β)) 0 (u*k) : ℝ) -
      ∑ j ∈ Finset.range k, (A j).indicator (fun _ => (1:ℝ)) W
  have hf : Measurable F := by
    apply Measurable.sub
    · exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_leastBins (F := fun W => fee W id (linePrice u β))
          (fun _ _ => by unfold fee energy; fun_prop) (countable_range _)
          ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity) (sampleSites_finite _ _ _ hu))
    exact Finset.measurable_sum _ fun j _ => measurable_const.indicator (ha j)
  have he (b : ℝ) : F ∘ priceTrace b = fun p =>
      (leastBins (latticeSites 0 u) (fee (priceTrace b p) id (linePrice u β)) 0 (u*k) : ℝ) -
        jumpHalf k u β b p := by
    funext p
    simp only [F,Function.comp_apply,jumpHalf,Set.indicator,A,mem_ofPred_eq,priceKnot,
      mem_preimage,priceTrace,sub_sub_sub_cancel_right,← add_assoc]
    rfl
  have h : IdentDistrib (priceTrace 0) (priceTrace a) lineLaw lineLaw :=
    ⟨(measurable_priceTrace _).aemeasurable,(measurable_priceTrace _).aemeasurable,
      priceTrace_law _ _⟩
  have hz (p : Path × Path) :
      fee (priceTrace 0 p) id (linePrice u β) = fee (linePath p) id (linePrice u β) := by
    funext x y
    simp only [fee,energy,priceTrace,zero_add,sub_sub_sub_cancel_right]
  have h' := h.comp hf
  simp only [he,hz] at h'
  exact h'

theorem jumpHalf_split (m k : ℕ) (u β : ℝ) (p : Path × Path) :
    jumpHalf (m*k) u β 0 p =
      ∑ i ∈ Finset.range m, jumpHalf k u β (u*((i:ℝ)*k)) p := by
  induction m with
  | zero => simp [jumpHalf]
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_succ,← ih]
    simp only [jumpHalf,Finset.sum_range_add,zero_add,Nat.cast_add,Nat.cast_mul,mul_add]

theorem jump_split :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ m k : ℕ, 0 < m → 0 < k →
      (∫ p, |(lineBins (m*k) u β p:ℝ) - ∑ i ∈ Finset.range m, jumpBlock k i u β p|
        ∂lineLaw) ≤ C * (m:ℝ) * (1/u)^((1:ℝ)/5) := by
  obtain ⟨B,hB,hb⟩ := jump_half_boundary
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb] with u hu h β hβ m k hm hk
  change 0 < u at hu
  let D := fun (j : ℕ) p => (lineBins j u β p:ℝ) - jumpHalf j u β 0 p
  let E := fun (i : ℕ) p => jumpBlock k i u β p - jumpHalf k u β (u*((i:ℝ)*k)) p
  have hi (j : ℕ) (hj : 0 < j) : Integrable (D j) lineLaw :=
    (integrable_lineBins hj hu β).sub (integrable_jumpHalf hu j β 0)
  have hl (i : ℕ) : IdentDistrib (D k) (E i) lineLaw lineLaw := jump_discrepancy_law hk hu i β
  have hei (i : ℕ) (_ : i ∈ Finset.range m) : Integrable (E i) lineLaw :=
    (hl i).integrable_snd (hi k hk)
  have he (p) : (lineBins (m*k) u β p:ℝ) - ∑ i ∈ Finset.range m, jumpBlock k i u β p =
      D (m*k) p - ∑ i ∈ Finset.range m, E i p := by
    unfold D E
    rw [Finset.sum_sub_distrib,jumpHalf_split]
    ring
  have hm' := hi (m*k) (Nat.mul_pos hm hk)
  have hes (i : ℕ) (hi : i ∈ Finset.range m) := (hei i hi).abs
  simp_rw [he]
  refine (integral_mono (hm'.sub (integrable_finsetSum _ hei)).abs
    (hm'.abs.add (integrable_finsetSum _ hes)) fun p =>
      (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hm'.abs (integrable_finsetSum _ hes),integral_finsetSum _ hes]
  have heq (i) : (∫ p, |E i p| ∂lineLaw) = ∫ p, |D k p| ∂lineLaw :=
    ((hl i).comp (measurable_id.abs)).integral_eq.symm
  simp only [heq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (add_le_add (h β hβ _ (Nat.mul_pos hm hk))
    (mul_le_mul_of_nonneg_left (h β hβ k hk) (Nat.cast_nonneg m))).trans ?_
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ := le_mul_of_one_le_left (show 0 ≤ B * (1/u)^((1:ℝ)/5) by positivity) h₁
  linarith only [h₂]

end OracleCount.GridCone
