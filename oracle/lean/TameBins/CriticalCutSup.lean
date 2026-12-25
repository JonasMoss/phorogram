module

public import TameBins.CriticalInterface
public import TameBins.ExampleSteps
public import CountClt.PoissonWindow
import Mathlib.Tactic

/-!
# The largest count error on one side of a point, for every density

`dev f X v s` is the error of the count between `v` and `s`, with a sign. `dev_sup` is a maximal
inequality for all `s` with a bounded expected count between `v` and `s`, on both sides of `v`. The
density is arbitrary: the distribution function takes the sample to a uniform one.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Cut
open OracleCount OracleCount.LineCount
open FreeCuts (below)

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {v s : ℝ}

/-- The distribution function. -/
def dist (f : ℝ → ℝ) (x : ℝ) : ℝ := cdf (tailLaw f) x

/-- The error of the count between `v` and `s`, with a sign. -/
def dev (f : ℝ → ℝ) (X : Fin n → ℝ) (v s : ℝ) : ℝ :=
  (below X s - n * dist f s) - (below X v - n * dist f v)

/-- The expected count between `v` and `s`. -/
def pop (f : ℝ → ℝ) (n : ℕ) (v s : ℝ) : ℝ := n * |dist f s - dist f v|

theorem dist_mono (f : ℝ → ℝ) : Monotone (dist f) := monotone_cdf _

theorem pop_nonneg : 0 ≤ pop f n v s := by unfold pop; positivity

theorem pop_comm (f : ℝ → ℝ) (n : ℕ) (v s : ℝ) : pop f n v s = pop f n s v := by
  rw [pop, pop, abs_sub_comm]

theorem dev_comm (f : ℝ → ℝ) (X : Fin n → ℝ) (v s : ℝ) : dev f X v s = -dev f X s v := by
  unfold dev; ring

theorem uniform_law : tailLaw uniform01 = uniformTime := by
  have h : (fun x => ENNReal.ofReal (uniform01 x)) = (Icc (0:ℝ) 1).indicator 1 := by
    ext x; by_cases hx : x ∈ Icc (0:ℝ) 1 <;> simp [uniform01, hx]
  rw [tailLaw, h, withDensity_indicator_one measurableSet_Icc, uniformTime]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

theorem uniform_win {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Win uniform01 a (b - a) (b - a) := by
  have h1 : ∀ x ∈ Icc a (a + (b - a)), uniform01 x = 1 := fun x hx =>
    indicator_of_mem (⟨ha.trans hx.1, hx.2.trans (by linarith)⟩ : x ∈ Icc (0:ℝ) 1) _
  have hle : a ≤ a + (b - a) := by linarith
  have h2 : (∫ x in a..a + (b - a), uniform01 x) = b - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => 1) (by rw [uIcc_of_le hle]; exact h1)]
    simp
  refine ⟨by linarith, by linarith, fun x _ => uniform_density.nonneg x, ?_, ?_, h2⟩
  · refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [uIcc_of_le hle]
    exact contDiffOn_const.congr h1
  · have h3 : (fun x => deriv uniform01 x ^ 2) =ᵐ[volume] fun _ => 0 := by
      have : ∀ᵐ x : ℝ, x ∉ (({0, 1} : Finset ℝ) : Set ℝ) := by
        have := (Finset.finite_toSet ({0, 1} : Finset ℝ)).measure_zero volume
        exact compl_mem_ae_iff.2 this
      filter_upwards [this] with x hx
      obtain ⟨c, hc⟩ := uniform_local (by simpa using hx)
      have : uniform01 =ᶠ[𝓝 x] fun _ => c := hc
      rw [this.deriv_eq]; simp
    refine IntervalIntegrable.congr_ae ?_ (ae_restrict_of_ae h3.symm)
    exact intervalIntegrable_const

theorem dist_law (hf : Density f) : (tailLaw f).map (dist f) = tailLaw uniform01 := by
  have := hf.tail
  have : NullSingletonClass (tailLaw f) := by
    unfold tailLaw; infer_instance
  rw [uniform_law]
  exact CLT.map_lawTime (tailLaw f)

/-- Almost surely no observation lies at the start of an interval without mass. -/
theorem below_dist (hf : Density f) (n : ℕ) :
    ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), ∀ s, below (fun i => dist f (X i)) (dist f s) =
      below X s := by
  have := hf.tail
  have hm : Measurable (dist f) := (dist_mono f).measurable
  have h1 : ∀ᵐ x ∂tailLaw f, ∀ q : ℚ, dist f x ≠ dist f q := by
    refine ae_all_iff.2 fun q => ?_
    have h2 : ∀ᵐ y ∂(tailLaw f).map (dist f), y ≠ dist f q := by
      rw [dist_law hf, uniform_law]
      exact ae_restrict_of_ae (Measure.ae_ne volume _)
    exact ae_of_ae_map hm.aemeasurable h2
  have h2 : ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), ∀ i, ∀ q : ℚ, dist f (X i) ≠ dist f q :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin n => tailLaw f)
      i).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with X hX s
  unfold FreeCuts.below
  congr 1
  refine Finset.filter_congr fun i _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact (dist_mono f).reflect_lt h
  · refine ((dist_mono f) h.le).lt_of_ne fun h3 => ?_
    obtain ⟨q, h4, h5⟩ := exists_rat_btwn h
    exact hX i q (le_antisymm (dist_mono f h4.le) (h3 ▸ dist_mono f h5.le))

/-- The event `P` fails with probability at most `δ`. -/
def Rare (f : ℝ → ℝ) (n : ℕ) (δ : ℝ) (P : (Fin n → ℝ) → Prop) : Prop :=
  samples f n {X | ¬P X} ≤ ENNReal.ofReal δ

/-- The maximal inequality with the constant `A`. -/
def MaxIneq (A : ℝ) : Prop := 0 < A ∧ ∀ f, Density f → ∀ (n : ℕ) (v m c : ℝ), 0 < m → 0 < c →
  Rare f n (A * m / c) fun X => ∀ s, pop f n v s ≤ m → dev f X v s ^ 2 ≤ c

/-- **The maximal inequality.** The constant does not depend on the density. -/
theorem dev_sup : ∃ A : ℝ, MaxIneq A := by
  obtain ⟨A, hA, hsup⟩ := win_sup
  refine ⟨2 * A, by positivity, fun f hf n v m c hm hc => ?_⟩
  unfold Rare
  have := hf.tail
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {X : Fin 0 → ℝ | ¬∀ s, pop f 0 v s ≤ m → dev f X v s ^ 2 ≤ c} = ∅ from
      eq_empty_of_forall_notMem fun X hX => hX fun s _ => by simp [dev, FreeCuts.below, hc.le]]
    simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF0 (x : ℝ) : 0 ≤ dist f x := cdf_nonneg _ _
  have hF1 (x : ℝ) : dist f x ≤ 1 := cdf_le_one _ _
  set a := max 0 (dist f v - m / n)
  set b := min 1 (dist f v + m / n)
  have hmn : 0 < m / n := by positivity
  have hav : a ≤ dist f v := max_le (hF0 v) (by linarith)
  have hvb : dist f v ≤ b := le_min (hF1 v) (by linarith)
  have hab : a < b := by
    refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_) <;> linarith [hF0 v, hF1 v]
  have hlen : b - a ≤ 2 * m / n := by
    have h1 : b ≤ dist f v + m / n := min_le_right _ _
    have h2 : dist f v - m / n ≤ a := le_max_right _ _
    rw [mul_div_assoc]; linarith
  obtain ⟨Z, z0, zi, ze, hz⟩ := hsup _ _ _ _ uniform_density
    (uniform_win (le_max_left _ _) hab (min_le_left _ _)) n hn
  have hmp : MeasurePreserving (fun (X : Fin n → ℝ) i => dist f (X i))
      (OracleCount.sampleLaw n (tailLaw f)) (OracleCount.sampleLaw n (tailLaw uniform01)) := by
    have := uniform_density.tail
    exact measurePreserving_pi _ _ fun _ => ⟨(dist_mono f).measurable, dist_law hf⟩
  have := uniform_density.tail
  -- Markov's inequality for the uniform sample
  have h1 : OracleCount.sampleLaw n (tailLaw uniform01) {Y | c / n ^ 2 ≤ Z Y} ≤
      ENNReal.ofReal (2 * A * m / c) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mul_meas_ge_le_integral_of_nonneg z0 zi (c / n ^ 2)
    rw [le_div_iff₀ hc]
    have h3 : c / n ^ 2 * (OracleCount.sampleLaw n (tailLaw uniform01)).real {Y | c / n ^ 2 ≤ Z Y} ≤
        A * (2 * m / n) / n := h2.trans (ze.trans (by gcongr))
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ n ^ 2)
    generalize (OracleCount.sampleLaw n (tailLaw uniform01)).real {Y | c / n ^ 2 ≤ Z Y} = P at h4 ⊢
    field_simp at h4
    linarith
  refine (measure_mono_ae (t := (fun (X : Fin n → ℝ) i => dist f (X i)) ⁻¹'
    {Y | c / n ^ 2 ≤ Z Y}) ?_).trans ?_
  · filter_upwards [below_dist hf n, hmp.quasiMeasurePreserving.ae hz] with X hX hzX hbad
    by_contra hlt
    have hlt : Z (fun i => dist f (X i)) < c / n ^ 2 := not_le.1 hlt
    refine hbad fun s hs => ?_
    have h3 : |dist f s - dist f v| ≤ m / n := by
      rw [le_div_iff₀ hn', mul_comm]; exact hs
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have has : a ≤ dist f s := max_le (hF0 s) (by linarith)
    have hsb : dist f s ≤ b := le_min (hF1 s) (by linarith)
    have key : ∀ x y, a ≤ dist f x → dist f x ≤ dist f y → dist f y ≤ b →
        dev f X x y ^ 2 ≤ c := by
      intro x y hx hxy hy
      have h6 := hzX (dist f x) (dist f y) hx hxy (by linarith)
      have h7 := massErr_below uniform_density hn (fun i => dist f (X i)) hxy
      rw [hX, hX] at h7
      have h8 : cdf (tailLaw uniform01) (dist f y) - cdf (tailLaw uniform01) (dist f x) =
          dist f y - dist f x := by
        rw [uniform_density.cdf_diff, intervalIntegral.integral_congr (g := fun _ => 1)]
        · simp
        · rw [uIcc_of_le hxy]
          exact fun z hz => indicator_of_mem
            (⟨(hF0 x).trans hz.1, hz.2.trans (hF1 y)⟩ : z ∈ Icc (0:ℝ) 1) _
      have h9 : dev f X x y = n * massErr uniform01 (fun i => dist f (X i)) (dist f x) (dist f y) := by
        rw [h7, dev]; linear_combination (n:ℝ) * h8
      rw [h9, mul_pow]
      have := h6.trans hlt.le
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rcases le_total (dist f v) (dist f s) with h6 | h6
    · exact key v s hav h6 hsb
    · rw [dev_comm, neg_sq]; exact key s v has h6 hvb
  · change OracleCount.sampleLaw n (tailLaw f) _ ≤ _
    exact (hmp.measure_preimage_le _).trans h1

end TameBins.Profile.Tails.Cut
