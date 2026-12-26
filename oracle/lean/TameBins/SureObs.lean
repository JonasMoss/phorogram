module

public import TameBins.SureCut
public import TameBins.SureChain
public import CountClt.WindowMoments
import Mathlib.Tactic

/-!
# Blocks with a common knot near each end

The number of observations in a set is a local variable, with all moments at any scale (`count_loc`). It
bounds the numbers of bins. So a block with a common knot near each end (`Cut`) can be used in `chain`:
the error is at most the number of observations in the two end strips (`cut_link`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw poissonSample countIn countIn_law)
open OracleCount.CLT (countField countIn_field countIn_mono rate_coe)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ}

theorem poisson_mgf (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ => Real.exp (t * k)) (poissonMeasure r) ∧
      ∫ k : ℕ, Real.exp (t * k) ∂poissonMeasure r = Real.exp (r * (Real.exp t - 1)) := by
  have h1 (n : ℕ) : Real.exp (-r) * r ^ n / n.factorial * Real.exp (t * n) =
      Real.exp (-r) * ((r * Real.exp t) ^ n / n.factorial) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_comm t]; ring
  have h2 : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial * Real.exp (t * n))
      (Real.exp (-r) * Real.exp (r * Real.exp t)) := by
    simp only [h1]
    have := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp t)).mul_left (Real.exp (-r))
    rwa [← Real.exp_eq_exp_ℝ] at this
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using h2.summable
  · rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    rw [h2.tsum_eq, ← Real.exp_add]
    congr 1; ring

/-- **The number of observations in a set** is a local variable. -/
theorem count_loc (hf : Density f) {S : Set ℝ} {a b r : ℝ} (hS : MeasurableSet S) (hab : S ⊆ Ico a b)
    (hr : 1 ≤ r) (h : n * (law f).real S ≤ r) :
    Loc f n (fun k => k.factorial * Real.exp 3) a b r fun w => (countIn S w : ℝ) + 1 := by
  have := hf.prob
  have r0 : 0 < r := by linarith
  have hm : Measurable[countField (Ico a b)] fun w => (countIn S w : ℝ) + 1 :=
    (measurable_of_countable fun k : ℕ => (k : ℝ) + 1).comp (countIn_field hS hab)
  refine ⟨hm, fun w => by positivity, r0, fun k _ => ?_⟩
  have hlaw : (poissonSample (law f) n).map (countIn S) = poissonMeasure (OracleCount.CLT.rate (law f) n S) :=
    countIn_law _ n hS
  have hr' : (OracleCount.CLT.rate (law f) n S : ℝ) ≤ r := by rwa [rate_coe]
  obtain ⟨i1, e1⟩ := poisson_mgf (OracleCount.CLT.rate (law f) n S) (1 / r)
  rw [← hlaw] at i1 e1
  have hmS := OracleCount.measurable_countIn hS
  have i2 := i1.comp_measurable hmS
  rw [integral_map hmS.aemeasurable (measurable_of_countable _).aestronglyMeasurable] at e1
  have hle : ∫ w, Real.exp (1 / r * (countIn S w : ℝ)) ∂poissonSample (law f) n ≤ Real.exp 2 := by
    rw [e1]
    refine Real.exp_le_exp.2 ?_
    have t1 : 1 / r ≤ 1 := by rw [div_le_one r0]; exact hr
    have t0 : 0 ≤ 1 / r := by positivity
    have h3 : Real.exp (1 / r) - 1 ≤ 2 * (1 / r) := by
      have := Real.abs_exp_sub_one_sub_id_le (x := 1 / r) (by rwa [abs_of_nonneg t0])
      have := (abs_le.1 this).2
      nlinarith
    calc _ ≤ r * (2 * (1 / r)) := by
          refine mul_le_mul hr' h3 ?_ r0.le
          linarith [Real.add_one_le_exp (1 / r)]
      _ = 2 := by field_simp
  have key (w : Batch) : ((countIn S w : ℝ) + 1) ^ k ≤
      r ^ k * (k.factorial * Real.exp 1) * Real.exp (1 / r * (countIn S w : ℝ)) := by
    have h3 := Real.pow_div_factorial_le_exp (((countIn S w : ℝ) + 1) / r) (by positivity) k
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    have h4 : Real.exp (((countIn S w : ℝ) + 1) / r) ≤
        Real.exp 1 * Real.exp (1 / r * (countIn S w : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 1 / r ≤ 1 := by rw [div_le_one r0]; exact hr
      rw [add_div, one_div_mul_eq_div]; linarith
    calc _ ≤ Real.exp 1 * Real.exp (1 / r * (countIn S w : ℝ)) * k.factorial * r ^ k := by gcongr
      _ = _ := by ring
  have i3 := i2.const_mul (r ^ k * (k.factorial * Real.exp 1))
  have i4 : Integrable (fun w => ((countIn S w : ℝ) + 1) ^ k) (poissonSample (law f) n) :=
    i3.mono' ((field_meas hm).pow_const k).aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_of_nonneg (by positivity)]; exact key w)
  refine ⟨i4, (integral_mono i4 i3 key).trans ?_⟩
  have e3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have e4 : ∫ w, r ^ k * (k.factorial * Real.exp 1) * Real.exp (1 / r * (countIn S w : ℝ))
      ∂poissonSample (law f) n = r ^ k * (k.factorial * Real.exp 1) *
        ∫ w, Real.exp (1 / r * (countIn S w : ℝ)) ∂poissonSample (law f) n := integral_const_mul _ _
  refine e4.trans_le ?_
  rw [e3]
  calc _ ≤ r ^ k * (k.factorial * Real.exp 1) * Real.exp 2 := by gcongr
    _ = _ := by ring

/-- The bound for the moments in `cut_link`. -/
def cutMom (k : ℕ) : ℝ := 2 ^ k * (k.factorial * Real.exp 3)

/-- **A block with a common knot in each end strip.** -/
theorem cut_link (hf : Density f) (hn : 0 < n) {a hi lo b r r' : ℝ} (h1 : a < hi) (h2 : hi ≤ lo)
    (h3 : lo < b) (hD : Icc a b ⊆ D) (hc : ContinuousOn f (Icc a b)) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (m : n * (law f).real (Ico a b) ≤ r) (m₁ : n * (law f).real (Icc a hi) ≤ r')
    (m₂ : n * (law f).real (Ico lo b) ≤ r') : ∃ Z Y, Link f D n cutMom a b r Z ∧
      Loc f n cutMom a b (2 * r') Y ∧ ∀ᵐ X ∂samples f n,
        (∃ l h, a ≤ l ∧ h ≤ hi ∧ Cut f D X a b l h) → (∃ l h, lo ≤ l ∧ h ≤ b ∧ Cut f D X a b l h) →
          ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1) → Swap f D g X a b (6 * Y (draw n X)) := by
  have hab : a < b := by linarith
  have l0 := count_loc hf measurableSet_Ico (Subset.refl (Ico a b)) hr m
  have l1 := count_loc hf measurableSet_Icc
    (show Icc a hi ⊆ Ico a b from fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hr' m₁
  have l2 := count_loc hf measurableSet_Ico
    (show Ico lo b ⊆ Ico a b from Ico_subset_Ico_left (by linarith)) hr' m₂
  have hM (k : ℕ) : (0 : ℝ) ≤ k.factorial * Real.exp 3 := by positivity
  refine ⟨_, _, ⟨hab, hD, hc, l0.mono (fun k => ?_) (fun k => ?_) le_rfl le_rfl le_rfl,
    fun F _ _ w => ⟨by positivity, fun c hc => ?_⟩⟩, two_mul r' ▸ Loc.add hM l1 l2, ?_⟩
  · exact le_mul_of_one_le_left (hM k) (one_le_pow₀ one_le_two)
  · exact mul_nonneg (by positivity) (hM k)
  · obtain ⟨P, hP, rfl⟩ := hc 1 one_pos
    rw [sizes_card]
    have := Envelope.card_window hP.part le_rfl le_rfl Subset.rfl w
    have : ((OracleCount.AlmostSure.occ w P).card : ℝ) ≤ countIn (Ico a b) w := by exact_mod_cast this
    linarith
  · filter_upwards [Envelope.ae_ne hf n b] with X hX c1 c2 g hg
    obtain ⟨l₁, k₁, p1, p2, c1⟩ := c1
    obtain ⟨l₂, k₂, p3, p4, c2⟩ := c2
    have e : countIn (Icc l₂ b) (draw n X) ≤ countIn (Ico lo b) (draw n X) := by
      classical
      unfold countIn
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : (draw n X).2 i ∈ Icc l₂ b
      · have h' : (draw n X).2 i ∈ Ico lo b := ⟨p3.trans h.1, lt_of_le_of_ne h.2 (hX i)⟩
        rw [ite_eq_left h, ite_eq_left h']
      · rw [ite_eq_right h]; exact Nat.zero_le _
    refine (Cut.swap hg hf hn c1 c2 p1 (by linarith) p4
      (Nat.cast_le.2 (countIn_mono (Icc_subset_Icc_right p2) _)) (Nat.cast_le.2 e)).mono ?_
    have t1 : (0 : ℝ) ≤ countIn (Icc a hi) (draw n X) := Nat.cast_nonneg _
    have t2 : (0 : ℝ) ≤ countIn (Ico lo b) (draw n X) := Nat.cast_nonneg _
    linarith

end TameBins.Sure
