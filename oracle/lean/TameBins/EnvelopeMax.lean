module

public import TameBins.EnvelopeInterface
public import CountClt.WindowMoments
public import AlmostSure.FinalKind
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# The largest of many variables, and the number of observations in a short window

`moments_max`: if the scales sᵢ satisfy ∑ sᵢ⁴ ≤ D s⁴, then the largest of the variables has moments
of the order of s. `count_window`: the number of observations in a window bounds all counts, and its
moments are at most a constant times the expected number, if this number is bounded.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount OracleCount.CLT OracleCount.GeneralPilot OracleCount.AlmostSure

/-- **The largest of many variables.** -/
theorem moments_max {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Finset ι} (hI : I.Nonempty) {Z : ι → Ω → ℝ} {σ : ι → ℝ} {A : ℕ → ℝ} {s B D : ℝ}
    (hs : 0 < s) (hA : ∀ q, 0 ≤ A q) (h0 : ∀ i ∈ I, 0 ≤ σ i) (h1 : ∀ i ∈ I, σ i ≤ B*s)
    (h2 : ∑ i ∈ I, σ i ^ 4 ≤ D*s^4)
    (hZ : ∀ i ∈ I, Moments P (Z i) fun q => σ i ^ q * A q) :
    ∃ Y, Moments P Y (fun q => s^q * (1 + D*B^q*A (q+4))) ∧ ∀ w, ∀ i ∈ I, Z i w ≤ Y w := by
  have hle (w) (i) (hi : i ∈ I) : Z i w ≤ I.sup' hI (fun i => Z i w) :=
    Finset.le_sup' (fun i => Z i w) hi
  have hY0 (w) : 0 ≤ I.sup' hI (fun i => Z i w) := by
    obtain ⟨i, hi⟩ := hI
    exact ((hZ i hi).nonneg w).trans (hle w i hi)
  have hB : 0 ≤ B := by
    obtain ⟨i, hi⟩ := hI
    exact nonneg_of_mul_nonneg_left ((h0 i hi).trans (h1 i hi)) hs
  refine ⟨fun w => I.sup' hI (fun i => Z i w), .of_le ?_ hY0 fun q => ?_, hle⟩
  · convert Finset.measurable_sup' hI fun i hi => (hZ i hi).meas using 1
    exact funext fun w => (Finset.sup'_apply hI _ w).symm
  refine ⟨fun w => s^q + (s^4)⁻¹ * ∑ i ∈ I, Z i w ^ (q+4), (integrable_const _).add
    ((integrable_finsetSum _ fun i hi => (hZ i hi).int _).const_mul _), fun w => ?_, ?_⟩
  · obtain ⟨i, hi, h3⟩ := Finset.exists_mem_eq_sup' hI (fun i => Z i w)
    rw [h3]
    have h4 : Z i w ^ (q+4) ≤ ∑ i ∈ I, Z i w ^ (q+4) :=
      Finset.single_le_sum (f := fun i => Z i w ^ (q+4))
        (fun i hi => pow_nonneg ((hZ i hi).nonneg w) _) hi
    have h5 := (hZ i hi).nonneg w
    rcases le_total (Z i w) s with h6 | h6
    · have h7 : 0 ≤ (s^4)⁻¹ * ∑ i ∈ I, Z i w ^ (q+4) :=
        mul_nonneg (by positivity) ((pow_nonneg h5 _).trans h4)
      linarith [pow_le_pow_left₀ h5 h6 q]
    · have h7 : Z i w ^ q ≤ (s^4)⁻¹ * Z i w ^ (q+4) := by
        rw [le_inv_mul_iff₀ (by positivity), pow_add, mul_comm]
        gcongr
      have h8 : (s^4)⁻¹ * Z i w ^ (q+4) ≤ (s^4)⁻¹ * ∑ i ∈ I, Z i w ^ (q+4) := by gcongr
      linarith [pow_pos hs q]
  · rw [integral_add (integrable_const _)
      ((integrable_finsetSum _ fun i hi => (hZ i hi).int _).const_mul _), integral_const,
      integral_const_mul, integral_finsetSum _ fun i hi => (hZ i hi).int _, probReal_univ, one_smul]
    have h3 : ∑ i ∈ I, ∫ w, Z i w ^ (q+4) ∂P ≤ D*s^4 * ((B*s)^q * A (q+4)) := by
      refine le_trans (Finset.sum_le_sum fun i hi => (?_ : _ ≤ σ i ^ 4 * ((B*s)^q * A (q+4)))) ?_
      · refine ((hZ i hi).le _).trans ?_
        rw [pow_add, mul_comm (σ i ^ q), mul_assoc]
        have := h0 i hi
        have := hA (q+4)
        gcongr
        exact h1 i hi
      · rw [← Finset.sum_mul]
        have := hA (q+4)
        gcongr
    calc _ ≤ s^q + (s^4)⁻¹ * (D*s^4 * ((B*s)^q * A (q+4))) := by gcongr
      _ = _ := by rw [mul_pow]; field_simp

/-! ### The number of observations -/

/-- The moments of a Poisson variable with a bounded mean. -/
theorem poisson_pow {μ : ℝ} (hμ : 0 ≤ μ) : ∃ A : ℕ → ℝ, (∀ q, 0 ≤ A q) ∧ ∀ r : ℝ≥0, (r:ℝ) ≤ μ →
    ∀ q : ℕ, Integrable (fun k : ℕ => (k:ℝ)^(q+1)) (poissonMeasure r) ∧
      ∫ k : ℕ, (k:ℝ)^(q+1) ∂poissonMeasure r ≤ r * A q := by
  let A : ℕ → ℝ := fun q => Nat.rec 1 (fun q a => 2^q*(μ*a + 1)) q
  have hA (q) : 0 ≤ A q := by
    induction q with
    | zero => exact zero_le_one
    | succ q ih => change 0 ≤ 2^q*(μ*A q + 1); positivity
  refine ⟨A, hA, fun r hr => ?_⟩
  have key (q : ℕ) : Integrable (fun k : ℕ => ((k+1:ℕ):ℝ)^q) (poissonMeasure r) ∧
      ∫ k : ℕ, ((k+1:ℕ):ℝ)^q ∂poissonMeasure r ≤ A q := by
    induction q with
    | zero => simp [A]
    | succ q ih =>
      have h1 := poisson_shift (r := r) (f := fun k => (k:ℝ)^q) ih.1
      have h2 : Integrable (fun k : ℕ => 2^q*((k:ℝ)*(k:ℝ)^q + 1)) (poissonMeasure r) :=
        (h1.1.add (integrable_const _)).const_mul _
      have h3 (k : ℕ) : ((k+1:ℕ):ℝ)^(q+1) ≤ 2^q*((k:ℝ)*(k:ℝ)^q + 1) := by
        have := add_pow_le (Nat.cast_nonneg (α := ℝ) k) zero_le_one (q+1)
        rw [one_pow, pow_succ' (k:ℝ)] at this
        push_cast; exact this
      have h4 : Integrable (fun k : ℕ => ((k+1:ℕ):ℝ)^(q+1)) (poissonMeasure r) :=
        h2.mono' (measurable_of_countable _).aestronglyMeasurable
          (ae_of_all _ fun k => by rw [Real.norm_of_nonneg (by positivity)]; exact h3 k)
      refine ⟨h4, (integral_mono h4 h2 h3).trans ?_⟩
      rw [integral_const_mul, integral_add h1.1 (integrable_const _), h1.2]
      change _ ≤ 2^q*(μ*A q + 1)
      have := hA q
      have := ih.2
      simp only [integral_const, probReal_univ, one_smul]
      gcongr
  intro q
  have h1 := poisson_shift (r := r) (f := fun k => (k:ℝ)^q) (key q).1
  have h2 : (fun k : ℕ => (k:ℝ)^(q+1)) = fun k : ℕ => (k:ℝ)*(k:ℝ)^q := funext fun k => pow_succ' _ _
  rw [h2, h1.2]
  exact ⟨h1.1, mul_le_mul_of_nonneg_left (key q).2 r.coe_nonneg⟩

/-- The number of occupied bins is at most the number of observations. -/
theorem card_window {a c x z : ℝ} {P : Bins} {S : Set ℝ} (hP : PartOn a c P) (hxa : x ≤ a)
    (hcz : c ≤ z) (hS : Ico x z ⊆ S) (w : Batch) : (occ w P).card ≤ countIn S w := by
  classical
  rw [countIn_eq]
  refine Finset.card_le_card_of_forall_subsingleton (fun e i => w.2 i ∈ Ico e.1 e.2)
    (fun e he => ?_) fun i _ e he d hd => ?_
  · obtain ⟨he, h1⟩ := Finset.mem_filter.mp he
    obtain ⟨i, hi⟩ := countIn_pos.mp h1
    have h2 := hP.proper e he
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS ⟨hxa.trans (h2.1.trans hi.1),
      hi.2.trans_le (h2.2.2.trans hcz)⟩⟩, hi⟩
  · rcases hP.sep e (Finset.mem_filter.mp he.1).1 d (Finset.mem_filter.mp hd.1).1 with h | h | h
    · exact h
    · exact (he.2.2.not_ge (h.trans hd.2.1)).elim
    · exact (hd.2.2.not_ge (h.trans he.2.1)).elim

/-- **The number of observations in a set** with at most μ expected ones. -/
theorem count_moments {μ : ℝ} (hμ : 0 ≤ μ) : ∃ A : ℕ → ℝ, (∀ q, 0 ≤ A q) ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Set ℝ) (n : ℕ) (r : ℝ), MeasurableSet S →
      n * ν.real S ≤ r → r ≤ μ → Moments (poissonSample ν n) (fun w => (countIn S w : ℝ))
        fun q => if q = 0 then 1 else r * A (q-1) := by
  obtain ⟨A, hA, h⟩ := poisson_pow hμ
  refine ⟨A, hA, fun ν _ S n r hS hr hrμ => ?_⟩
  have hm := measurable_countIn hS
  have hlaw : (poissonSample ν n).map (countIn S) = poissonMeasure (rate ν n S) :=
    countIn_law _ n hS
  have hr' : (rate ν n S : ℝ) ≤ r := by rwa [rate_coe]
  refine .of_le ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hm)
    (fun w => Nat.cast_nonneg _) fun q => ?_
  rcases q with _ | q
  · exact ⟨fun _ => 1, integrable_const _, fun w => by simp, by simp⟩
  obtain ⟨h1, h2⟩ := h _ (hr'.trans hrμ) q
  rw [← hlaw] at h1
  have h3 := integral_map (φ := countIn S) (μ := poissonSample ν n)
    hm.aemeasurable h1.aestronglyMeasurable
  rw [hlaw] at h3
  refine ⟨_, h1.comp_measurable hm, fun w => le_rfl, ?_⟩
  simp only [Function.comp_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    add_tsub_cancel_right]
  rw [← h3]
  exact h2.trans (mul_le_mul_of_nonneg_right hr' (hA q))

/-- **The number of observations in a window** of the unit interval. -/
theorem count_window {hi μ : ℝ} (hμ : 0 ≤ μ) : ∃ A : ℕ → ℝ, (∀ q, 0 ≤ A q) ∧
    ∀ (f : ℝ → ℝ) (lo Λ : ℝ), Bounds f lo hi Λ → Continuous f → H1Density f → ∀ (n : ℕ) (x z : ℝ),
      0 ≤ x → x ≤ z → z ≤ 1 → n*(hi*(z-x)) ≤ μ →
      Moments (poissonSample (densLaw f) n) (fun w => (countIn (Icc x z) w : ℝ))
        fun q => if q = 0 then 1 else n*(hi*(z-x)) * A (q-1) := by
  obtain ⟨A, hA, h⟩ := count_moments hμ
  refine ⟨A, hA, fun f lo Λ hb hf hd n x z hx hxz hz hn => ?_⟩
  have := hd.prob
  refine h _ _ n _ measurableSet_Icc ?_ hn
  rw [measureReal_congr Ico_ae_eq_Icc.symm, densLaw_mass hd hx hxz hz]
  gcongr; exact (hb.mass hf hx hxz hz).2

end TameBins.Envelope
