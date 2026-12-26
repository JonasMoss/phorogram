module

public import PseudoRegular.ProgressionGrid
public import PseudoRegular.BrownianGrid
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem pair_after_zero
    (h : ∀ c : ℝ, ∀ a d : Fin 2 → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < d i) →
      (∀ i j, i < j → a i + d i < a j) →
      ∀ᵐ ω ∂P, ∀ u, (fun i => c + W (a i + d i * (twoGrid.q i u).val).toNNReal ω) ≠ 0)
    (g : ℝ) (hg : g ≤ 0) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < g + s →
      W (g+s).toNNReal ω ≠ c ∨ W (g+2*s).toNNReal ω ≠ c := by
  let a := fun (b : ℚ) (i : Fin 2) => g + (i.val+1:ℝ)*b
  let d := fun (r : ℚ) (i : Fin 2) => (i.val+1:ℝ)*r
  have hh : ∀ᵐ ω ∂P, ∀ b r : ℚ, 0 < g + b → 0 < (r:ℝ) → (r:ℝ) < b →
      ∀ u, (fun i => -c + W (a b i + d r i * (twoGrid.q i u).val).toNNReal ω) ≠ 0 := by
    refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun r => ?_
    by_cases hp : 0 < g + b ∧ 0 < (r:ℝ) ∧ (r:ℝ) < b
    · obtain ⟨hb,hr,hrb⟩ := hp
      have ha : ∀ i, 0 < a b i := by intro i; fin_cases i <;> norm_num [a] <;> linarith
      have hd : ∀ i, 0 < d r i := by intro i; unfold d; positivity
      have hs : ∀ i j, i < j → a b i + d r i < a b j := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> norm_num at hij
        norm_num [a,d]
        linarith
      filter_upwards [h (-c) (a b) (d r) ha hd hs] with ω hw _ _ _ using hw
    exact Eventually.of_forall fun _ hb hr hbr => (hp ⟨hb, hr, hbr⟩).elim
  filter_upwards [hh] with ω hw s hs
  obtain ⟨r,hr,hrg⟩ := exists_rat_btwn (half_pos hs)
  obtain ⟨b,_,u,hu⟩ := rational_window (show 0 < s by linarith) hr
  have hru := mul_le_mul_of_nonneg_left u.property.2 hr.le
  by_contra! hbad
  apply hw b r (by linarith) hr (by linarith) u
  funext i
  rw [twoGrid_q]
  have he : a b i + d r i * u.val = g + (i.val + 1:ℝ) * s := by
    unfold a d
    rw [← hu]
    ring
  rw [he]
  fin_cases i <;> norm_num [hbad.1,hbad.2]

/-- Two prescribed affine times after a deterministic cut cannot both
hit the same prescribed level of the future increment process. -/
theorem future_pair (h : IsBrownianReal W P) :
    ∀ t : ℝ, 0 < t → t < 1 → ∀ z : ℝ, 0 ≤ z → z ≤ t → ∀ c : ℝ,
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → t < z+s → z+2*s ≤ 1 →
      W (z+s).toNNReal ω - W t.toNNReal ω ≠ c ∨
      W (z+2*s).toNNReal ω - W t.toNNReal ω ≠ c := by
  intro t ht _ z _ hz c
  have hh := pair_after_zero (W := fun r ω => W (t.toNNReal+r) ω - W t.toNNReal ω)
    (P := P) (fun c _ _ ha hd hs => twoGrid.brownian_avoids (h.shift t.toNNReal) c ha hd hs)
    (z-t) (sub_nonpos.mpr hz) c
  filter_upwards [hh] with ω hw s hs hts _
  have he (x : ℝ) (hx : t < z+x) :
      t.toNNReal + (z-t+x).toNNReal = (z+x).toNNReal := by
    rw [← Real.toNNReal_add ht.le (by linarith), show t+(z-t+x) = z+x by ring]
  simpa only [he s hts, he (2*s) (by linarith)] using hw s (by linarith)

end OracleCount.PseudoRegular
