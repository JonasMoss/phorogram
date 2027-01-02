module

public import HaarRisk.KnotTiltEndpoint
import Mathlib.Tactic

/-! # The expected tilted score bound on any nonempty submenu

See oracle/notes/knot-stein.md, "Uniformity over the trees". Trimming
can remove all uses of a coordinate. Give discarded options an extra
price n and pass to the limit to keep the same ambient Gaussian law.
-/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory Filter Topology

variable {ι : Type} [DecidableEq ι] (M : Menu ι)

private def surcharge (s : Finset (Finset ι)) (n : ℕ) : Menu ι :=
  {M with price := fun S => M.price S + if S ∈ s then 0 else (n : ℝ)}

private def chargedH (s : Finset (Finset ι)) (base target b u : ℝ) (n : ℕ) (z : ι → ℝ) :=
  (M.surcharge s n).H M.sets M.ne base target b u z

private theorem charged_bounds {s : Finset (Finset ι)} (hs : s.Nonempty)
    (hsub : s ⊆ M.sets) (base target b u : ℝ) (n : ℕ) (z : ι → ℝ) :
    M.H s hs base target b u z ≤ M.chargedH s base target b u n z ∧
    M.chargedH s base target b u n z ≤ M.H M.sets M.ne base target b u z := by
  constructor
  · apply Finset.sup'_le
    intro S hS
    have h := (M.surcharge s n).score_le_H (hs := M.ne) (hsub hS) base target b u z
    simpa only [surcharge, score, ite_eq_left hS, add_zero] using! h
  · apply Finset.sup'_le M.ne
    intro S hS
    refine le_trans ?_ (M.score_le_H (hs := M.ne) hS base target b u z)
    apply sub_le_sub _ le_rfl
    unfold score
    apply sub_le_sub le_rfl
    simp only [surcharge, le_add_iff_nonneg_right]
    split_ifs <;> positivity

private theorem charged_limit {s : Finset (Finset ι)} (hs : s.Nonempty)
    (hsub : s ⊆ M.sets) (base target b u : ℝ) (z : ι → ℝ) :
    Tendsto (fun n => M.chargedH s base target b u n z) atTop (𝓝 (M.H s hs base target b u z)) := by
  apply Filter.EventuallyEq.tendsto
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (M.H M.sets M.ne base target b u z - M.H s hs base target b u z))]
    with n hn
  refine le_antisymm ?_ (M.charged_bounds hs hsub base target b u n z).1
  apply Finset.sup'_le M.ne
  intro S hS
  by_cases h : S ∈ s
  · simpa only [surcharge, score, ite_eq_left h, add_zero] using!
      M.score_le_H (hs := hs) h base target b u z
  · have he : (M.surcharge s n).score z S = M.score z S - n := by
      simp only [surcharge, score, ite_eq_right h, sub_add_eq_sub_sub]
    rw [he]
    change M.score z S - n - u * M.tiltedCost base target b z S ≤ _
    linarith only [hn, M.score_le_H (hs := M.ne) hS base target b u z]

variable [Fintype ι]

private theorem charged_mean {s : Finset (Finset ι)} (hs : s.Nonempty)
    (hsub : s ⊆ M.sets) (base target b u : ℝ) :
    Tendsto (fun n => ∫ z, M.chargedH s base target b u n z ∂law ι) atTop
      (𝓝 (∫ z, M.H s hs base target b u z ∂law ι)) := by
  apply tendsto_integral_of_dominated_convergence
    (fun z => |M.H s hs base target b u z| + |M.H M.sets M.ne base target b u z|)
  · intro n
    exact ((M.surcharge s n).H_int M.sets M.ne base target b u).1
  · exact (M.H_int s hs base target b u).abs.add (M.H_int M.sets M.ne base target b u).abs
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs]
    obtain ⟨hl,hu⟩ := M.charged_bounds hs hsub base target b u n z
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (M.H s hs base target b u z), abs_nonneg (M.H M.sets M.ne base target b u z)]
    · linarith [le_abs_self (M.H M.sets M.ne base target b u z), abs_nonneg (M.H s hs base target b u z)]
  · exact ae_of_all _ (M.charged_limit hs hsub base target b u)

/-- Equation (8). The submenu need only be nonempty. In particular, there
is no hypothesis on the number of labels still used after trimming. -/
theorem tilt_bound {s : Finset (Finset ι)} (hs : s.Nonempty) (hsub : s ⊆ M.sets)
    {base target b : ℝ}
    (hjoin : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets →
      target ≤ M.fixed base (A.biUnion id))
    (hbias : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets →
      ((A.biUnion id).card : ℝ) ≤ M.fixed base (A.biUnion id))
    (hb : 0 < b) (hb' : b ≤ 1/16) :
    (1-8*b^3)*target*b^3 ≤ (∫ z, M.H s hs base target b 0 z ∂law ι) -
      ∫ z, M.H s hs base target b (b^3) z ∂law ι := by
  have he := M.charged_mean hs hsub base target b
  apply ge_of_tendsto' ((he 0).sub (he (b^3)))
  exact fun n => (M.surcharge s n).tilt_full hjoin hbias hb hb'

end OracleCount.Knot.Menu
