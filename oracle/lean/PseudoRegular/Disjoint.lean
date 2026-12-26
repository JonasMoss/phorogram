module

public import PseudoRegular.SquareSum
public import PseudoRegular.PoissonSquare
import Mathlib.Tactic

/-! Uniform exponential concentration on any fixed disjoint family of bins. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem squareCount_light {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
    {n : ℕ} {M b T : ℝ} (hs : MeasurableSet S) (hM : 0 < M) (hb : 0 < b)
    (hm : n * μ.real S ≤ M*b) (hv : 1 ≤ M*b) (ht : T ≤ M*b) :
    LightSquare (poissonSample μ n) (fun w => squareCount μ n S b w / (4*M)) T := by
  have hc := measurable_countIn hs
  let r : ℝ≥0 := n * (μ S).toNNReal
  have hr : (r:ℝ) = n * μ.real S := by simp only [r,NNReal.coe_mul,NNReal.coe_natCast]; rfl
  let g (k : ℕ) := ((k:ℝ)-r)^4
  have hi : Integrable g ((poissonSample μ n).map (countIn S)) := by
    rw [countIn_law μ n hs]; exact (poisson_centered_four r).1
  have he : (fun w => (squareCount μ n S b w / (4*M))^2) =
      fun w => g (countIn S w) / (b*(4*M))^2 := by
    ext w
    simp only [squareCount,g,hr,div_pow]
    ring
  refine ⟨by unfold squareCount; fun_prop, fun w => by unfold squareCount; positivity,
    (squareCount_mean hs n b).1.div_const _,?_,?_,?_⟩
  · rw [he]
    exact (hi.comp_measurable hc).div_const _
  · rw [he]
    rw [integral_div,← integral_map hc.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
      countIn_law μ n hs]
    change (∫ k, ((k:ℝ)-r)^4 ∂poissonMeasure r) / _ ≤ _
    rw [(poisson_centered_four r).2,div_le_one (by positivity)]
    have h := hr.trans_le hm
    linarith [pow_le_pow_left₀ r.coe_nonneg h 2,show M*b ≤ (M*b)^2 by nlinarith]
  · intro x hx hx'
    refine (measureReal_mono ?_).trans (squareCount_tail hs hb hm hx (hx'.trans ht))
    intro w hw
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity : 0 < 4*M)).mp hw)


/-- The family can depend on n. Constants depend only on B, M and ε. -/
theorem disjoint_square_exp {B M ε : ℝ} (hb : 0 < B) (hM : 0 < M) (he : 0 < ε) :
    ∃ c L : ℝ, 0 < c ∧ ∀ T : ℝ, L ≤ T →
      ∀ {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
        (n : ℕ) (S : ι → Set ℝ) (b : ι → ℝ),
        (Fintype.card ι : ℝ) ≤ B*T →
        (∀ i, MeasurableSet (S i)) → Pairwise (fun i j => Disjoint (S i) (S j)) →
        (∀ i, n * μ.real (S i) ≤ M*b i) → (∀ i, T ≤ M*b i) →
        (poissonSample μ n).real {w | ε*T ≤
          |∑ i, (squareCount μ n (S i) (b i) w - n * μ.real (S i) / b i)|} ≤
          (2+4*B) * exp (-(c*T)) := by
  obtain ⟨c,L,hc,h⟩ := square_sum_exp hb (show 0 < ε/(4*M) by positivity)
  refine ⟨c,max L 1,hc,?_⟩
  intro T ht ι _ μ _ n S b hn hs hd hm hv
  let U (i : ι) (w : Batch) := squareCount μ n (S i) (b i) w / (4*M)
  have hu (i) : LightSquare (poissonSample μ n) (U i) T := by
    have h1 := (le_max_right _ _).trans (ht.trans (hv i))
    have hbi : 0 < b i := pos_of_mul_pos_right (zero_lt_one.trans_le h1) hM.le
    exact squareCount_light (hs i) hM hbi (hm i) h1 (hv i)
  have hi : iIndepFun U (poissonSample μ n) :=
    (countIn_independent μ n hs hd).comp
      (fun i (k : ℕ) => ((k:ℝ) - n * μ.real (S i))^2 / b i / (4*M))
      (fun _ => measurable_of_countable _)
  refine (measureReal_mono ?_).trans (h T ((le_max_left _ _).trans ht) U hn hu hi)
  intro w hw
  simp only [mem_ofPred_eq,U,integral_div, (squareCount_mean (hs _) n _).2,
    ← Finset.sum_div,← sub_div,abs_div,abs_of_pos (show 0 < 4*M by positivity)]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rwa [← Finset.sum_sub_distrib]

end OracleCount.PseudoRegular
