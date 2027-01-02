module

public import RegularSecond.Variance.Family
public import RegularSecond.Formula.Value

/-! # Least-loss variance and concentration on the unit interval -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open Influence

variable {f v : ℝ → ℝ} {G : ℕ → Set (ℝ × ℝ)}

namespace UnitH1

private theorem data (hf : UnitH1 f v) : WeakDensity f := by
  obtain ⟨B,_,hB⟩ := hf.bounded
  exact ⟨hf.nonneg,hf.integrable,hf.mass_one,hf.memLp,hf.measurable,
    fun _ _ => ⟨B,by rintro _ ⟨x,_,rfl⟩; exact hB x⟩⟩

theorem variance_search (hf : UnitH1 f v) (hg : Affordable f (bestCount v) G) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, Var[bestLoss (G n) f; sampleLaw f n] ≤
      C * bestCount v n / n^2 := by
  obtain ⟨F,hF,h⟩ := hf.bounded
  exact variance_family hf.data h (zero_lt_one.trans_le hF) hf.nonuniform
    (bestCount_cube hf.nonuniform) hg

theorem centered_search (hf : UnitH1 f v) (hg : Affordable f (bestCount v) G) :
    Tendsto (fun n : ℕ => ∫ X, ((bestRisk (G n) f n - bestLoss (G n) f X) / unitScale f v n -
      gain (G n) f n / unitScale f v n)^2 ∂sampleLaw f n) atTop (𝓝 0) := by
  have hQ : 0 < ∫ x in (0:ℝ)..1, f x ^ 2 := sqrt_pos.mp (Noise.l2_pos hf)
  refine centered_mse (L := fun n => bestLoss (G n) f) (R := fun n => bestRisk (G n) f n)
    (γ := unitScale f v) hQ (tendsto_bestCount hf.nonuniform) (fun _ => rfl) ?_
    (hf.variance_search hg)
  obtain ⟨_,_,h⟩ := hg
  filter_upwards [h,eventually_gt_atTop 0] with n ⟨hne,hp,hme,_⟩ hn
  exact best_memLp hf.data hn hne hp hme

private theorem integer_inf (H : ℝ → ℝ → ℝ) :
    (⨅ g : integerGrids, H g.1.1 g.1.2) = ⨅ m : {m : ℕ // 0 < m}, H (1/m) 0 := by
  unfold iInf
  congr 1
  ext y
  constructor
  · rintro ⟨⟨g,⟨m,hm,rfl⟩⟩,rfl⟩
    exact ⟨⟨m,hm⟩,rfl⟩
  · rintro ⟨⟨m,hm⟩,rfl⟩
    exact ⟨⟨_,⟨m,hm,rfl⟩⟩,rfl⟩

private theorem integer_risk (f : ℝ → ℝ) (n : ℕ) :
    bestRisk integerGrids f n = unitRisk f n := integer_inf (risk f n)

private theorem integer_loss (f : ℝ → ℝ) (n : ℕ) :
    bestLoss (n := n) integerGrids f = leastLoss f :=
  funext fun X => integer_inf fun h a => loss f h a X

private theorem integer_search (hf : UnitH1 f v) :
    Affordable f (bestCount v) (fun _ => integerGrids) := by
  have hp : ∀ g ∈ integerGrids, 0 < g.1 := by rintro g ⟨m,hm,rfl⟩; positivity
  have hc : integerGrids.Countable := by
    refine (countable_range fun m : ℕ => ((1/(m:ℝ), (0:ℝ)) : ℝ × ℝ)).mono ?_
    rintro g ⟨m,_,rfl⟩; exact ⟨m,rfl⟩
  refine ⟨2,two_pos,?_⟩
  filter_upwards [Formula.unitRisk_two hf] with n hn
  exact ⟨⟨_,⟨1,one_pos,rfl⟩⟩,hp,(measurable_bestLoss_weak hf.data hc hp n).aemeasurable,
    (integer_risk f n).le.trans hn⟩

end UnitH1

/-- Over all positive integer counts, including the single bin. -/
theorem variance_unit (hf : UnitH1 f v) :
    (∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, Var[leastLoss f; sampleLaw f n] ≤
      C * bestCount v n / n^2) ∧
    Tendsto (fun n : ℕ => ∫ X, ((unitRisk f n - leastLoss f X) / unitScale f v n -
      unitGain f n / unitScale f v n)^2 ∂sampleLaw f n) atTop (𝓝 0) := by
  constructor
  · simpa only [UnitH1.integer_loss] using hf.variance_search hf.integer_search
  · simpa only [gain,UnitH1.integer_risk,UnitH1.integer_loss,unitGain,leastLoss] using
      hf.centered_search hf.integer_search

end OracleCount.RegularSecond
