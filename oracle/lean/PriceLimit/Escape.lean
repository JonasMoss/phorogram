module

public import PriceLimit.Walk
import Mathlib.Tactic

/-! # Lemma E: the path reaches both sides

`glue_le` is the restart: an event given by an early event and an independent late event. In k
independent steps the path makes a jump of the size of its position with high probability. So it
exceeds a small height y at a multiple of j within w cells (`escape_one`), and also goes below -y
(`escape`). -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {d : ℝ} {j w : ℕ}

/-- Restart after n steps. -/
theorem glue_le (n : ℕ) {S A D : Set (ℕ → ℝ)} (hS : MeasurableSet S)
    (h : ∀ g g', glue n (g, g') ∈ S → g ∈ A ∧ g' ∈ D) :
    gaussLaw.real S ≤ gaussLaw.real A * gaussLaw.real D := by
  have h1 : gaussLaw S ≤ gaussLaw A * gaussLaw D := by
    rw [← (glue_law n).measure_preimage hS.nullMeasurableSet, ← Measure.prod_prod]
    exact measure_mono fun w hw => h w.1 w.2 hw
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rwa [ENNReal.toReal_mul] at h2

/-- Probability that a standard normal number is below 2. -/
def low : ℝ := (gaussianReal 0 1).real (Iio 2)

theorem low_nonneg : 0 ≤ low := measureReal_nonneg

theorem low_lt_one : low < 1 := by
  have h1 : (gaussianReal 0 1).real (Iio 2) + (gaussianReal 0 1).real (Iio 2)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl measurableSet_Iio, probReal_univ]
  have h2 : 0 < (gaussianReal 0 1).real (Iio 2)ᶜ := by
    refine ENNReal.toReal_pos (fun h => ?_) (by finiteness)
    have h3 := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h
    rw [compl_Iio, Real.volume_Ici] at h3
    exact ENNReal.top_ne_zero h3
  unfold low; linarith

/-- One step is not large with probability at most `low`. -/
theorem step_low (hd : 0 < d) {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ≤ 2*√(n*d)) :
    gaussLaw.real {g | path d g n < y} ≤ low := by
  have hw : 0 < √(n*d) := by positivity
  have h2 : gaussLaw.real {g | path d g n < y} =
      (gaussLaw.map fun g => path d g n).real (Iio y) :=
    (map_measureReal_apply (path_measurable d n) measurableSet_Iio).symm
  rw [h2, path_map hd.le n, map_measureReal_apply (by fun_prop) measurableSet_Iio]
  refine measureReal_mono fun z hz => ?_
  simp only [mem_preimage, mem_Iio] at hz ⊢
  by_contra h
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) hw.le]

/-- Tail of one position, with a power bound. -/
theorem path_tail_inv (hd : 0 < d) {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    gaussLaw.real {g | y < |path d g n|} ≤ 4*(n*d)/y^2 := by
  have h1 : gaussLaw.real {g | y < |path d g n|} ≤
      gaussLaw.real {g | ∃ k ≤ n, y < |path d g k|} :=
    measureReal_mono fun g hg => ⟨n, le_rfl, hg⟩
  refine (h1.trans (path_max hd hn hy.le)).trans ?_
  have hv : 0 < n*d := by positivity
  have h2 : 0 < y^2/(2*(n*d)) := by positivity
  have h3 := Real.add_one_le_exp (y^2/(2*(n*d)))
  have h4 : Real.exp (-y^2/(2*(n*d))) ≤ (y^2/(2*(n*d)))⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ h2 (by linarith)
  calc _ ≤ 2*(y^2/(2*(n*d)))⁻¹ := by gcongr
    _ = _ := by field_simp; ring

/-- All k steps are not large. -/
def Low (d : ℝ) (c q P k : ℕ) : Set (ℕ → ℝ) :=
  {g | ∀ i < k, path d g (c+q^(i+1)*P) - path d g (c+q^i*P) < √((q^(i+1)*P:ℕ)*d)}

theorem Low_meas (d : ℝ) (c q P k : ℕ) : MeasurableSet (Low d c q P k) := by
  have : Low d c q P k = ⋂ i ∈ Finset.range k,
      {g | path d g (c+q^(i+1)*P) - path d g (c+q^i*P) < √((q^(i+1)*P:ℕ)*d)} := by
    ext g; simp [Low]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_lt ((path_measurable d _).sub (path_measurable d _)) measurable_const

theorem Low_prob (hd : 0 < d) {c q P : ℕ} (hq : 2 ≤ q) (hP : 0 < P) (k : ℕ) :
    gaussLaw.real (Low d c q P k) ≤ low^k := by
  induction k with
  | zero => simp [Low]
  | succ k ih =>
    have hqk : 0 < q^k*P := by positivity
    obtain ⟨n, hn⟩ : ∃ n, q^(k+1)*P = q^k*P + n :=
      Nat.exists_eq_add_of_le (by rw [pow_succ]; nlinarith)
    have hn1 : q^k*P ≤ n := by
      have : q^k*P*2 ≤ q^k*P*q := Nat.mul_le_mul_left _ hq
      have h2 : q^(k+1)*P = q^k*P*q := by ring
      omega
    refine (glue_le (c+q^k*P) (A := Low d c q P k)
      (D := {g | path d g n < √((q^(k+1)*P:ℕ)*d)}) (Low_meas d c q P (k+1))
      fun g g' h => ⟨fun i hi => ?_, ?_⟩).trans ?_
    · have h2 := h i (by omega)
      have h3 : q^(i+1)*P ≤ q^k*P :=
        Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by omega) hi)
      have h4 : q^i*P ≤ q^k*P :=
        Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by omega) hi.le)
      rwa [path_glue_left (by omega), path_glue_left (by omega)] at h2
    · have h2 := h k (Nat.lt_succ_self k)
      have h3 : c + q^(k+1)*P = (c+q^k*P) + n := by rw [hn]; ring
      rw [h3, path_glue, path_glue_left le_rfl, add_sub_cancel_left] at h2
      exact h2
    · rw [pow_succ low k]
      refine mul_le_mul ih (step_low hd (by omega) ?_) measureReal_nonneg (pow_nonneg low_nonneg k)
      rw [show (2:ℝ)*√(n*d) = √(4*(n*d)) by
        rw [Real.sqrt_mul (by norm_num) ((n:ℝ)*d), show (4:ℝ) = 2^2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      have h2 : ((q^(k+1)*P:ℕ):ℝ) ≤ 4*n := by exact_mod_cast (by omega)
      nlinarith

/-- The paths that do not exceed y at l ≤ w with j ∣ a+l. -/
def Stay (d y : ℝ) (j w a : ℕ) : Set (ℕ → ℝ) :=
  {g | ¬ ∃ l, (l ≤ w ∧ j ∣ a+l) ∧ y < path d g l}

theorem Stay_meas (d y : ℝ) (j w a : ℕ) : MeasurableSet (Stay d y j w a) :=
  measurableSet_setOfPred.2 (Measurable.exists fun l => measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (path_measurable d l)))).not

/-- **The path exceeds y soon.** -/
theorem escape_one (hd : 0 < d) (hj : 0 < j) {q P k : ℕ} (hq : 2 ≤ q) (hP : 0 < P) (hjP : j ∣ P)
    {y : ℝ} (hy : 2*y < √(P*d)) (hw : 2*(q^k*P) ≤ w) (a : ℕ) :
    gaussLaw.real (Stay d y j w a) ≤ low^k + k*(32/q) := by
  -- the first c with j ∣ a+c
  obtain ⟨c, hc, hca⟩ : ∃ c < j, j ∣ a+c := by
    refine ⟨a*(j-1) % j, Nat.mod_lt _ hj, Nat.dvd_of_mod_eq_zero ?_⟩
    rw [Nat.add_mod_mod]
    have : a + a*(j-1) = a*j := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [Nat.add_sub_cancel]; ring
    rw [this, Nat.mul_mod_left]
  have hjP' := Nat.le_of_dvd hP hjP
  have hq0 : (0:ℝ) < q := by positivity
  let V (i : ℕ) : Set (ℕ → ℝ) := {g | √((q^(i+1)*P:ℕ)*d)/2 < |path d g (c+q^i*P)|}
  have hsub : Stay d y j w a ⊆ Low d c q P k ∪ ⋃ i ∈ Finset.range k, V i := by
    intro g hg
    by_contra h
    simp only [mem_union, mem_iUnion, not_or, not_exists] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Low, mem_ofPred_eq, not_forall, not_lt] at h1
    obtain ⟨i, hi, h1⟩ := h1
    have h3 := h2 i (Finset.mem_range.2 hi)
    simp only [V, mem_ofPred_eq, not_lt] at h3
    refine hg ⟨c+q^(i+1)*P, ⟨?_, ?_⟩, ?_⟩
    · have h4 : q^(i+1)*P ≤ q^k*P := Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by omega) hi)
      have h5 : P ≤ q^k*P := Nat.le_mul_of_pos_left P (by positivity)
      omega
    · rw [← add_assoc]
      exact (Nat.dvd_add_right hca).2 (hjP.mul_left _)
    · have h4 : √(P*d) ≤ √((q^(i+1)*P:ℕ)*d) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hd.le)
        exact_mod_cast Nat.le_mul_of_pos_left P (by positivity)
      linarith [(abs_le.1 h3).1]
  have hV (i : ℕ) : gaussLaw.real (V i) ≤ 32/q := by
    have h1 : 0 < q^i*P := by positivity
    have h2 : (0:ℝ) < (q^(i+1)*P:ℕ)*d := by positivity
    refine (path_tail_inv hd (by omega) (by positivity)).trans ?_
    rw [div_pow, Real.sq_sqrt h2.le, div_le_div_iff₀ (by positivity) hq0]
    have h3 : ((c+q^i*P:ℕ):ℝ) ≤ 2*(q^i*P:ℕ) := by
      have : P ≤ q^i*P := Nat.le_mul_of_pos_left P (by positivity)
      exact_mod_cast (by omega : c+q^i*P ≤ 2*(q^i*P))
    have h4 : ((q^(i+1)*P:ℕ):ℝ) = q*(q^i*P:ℕ) := by push_cast; ring
    rw [h4]
    have h5 : 4*(((c+q^i*P:ℕ):ℝ)*d)*q ≤ 4*(2*(q^i*P:ℕ)*d)*q := by gcongr
    linarith
  calc _ ≤ gaussLaw.real (Low d c q P k ∪ ⋃ i ∈ Finset.range k, V i) := measureReal_mono hsub
    _ ≤ gaussLaw.real (Low d c q P k) + gaussLaw.real (⋃ i ∈ Finset.range k, V i) :=
      measureReal_union_le _ _
    _ ≤ low^k + ∑ i ∈ Finset.range k, 32/(q:ℝ) := add_le_add (Low_prob hd hq hP k)
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => hV i))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The paths that do not reach both sides of [-y,y]. -/
def Stuck (d y : ℝ) (j w a : ℕ) : Set (ℕ → ℝ) :=
  Stay d y j w a ∪ (fun g l => -g l) ⁻¹' Stay d y j w a

theorem escape (hd : 0 < d) (hj : 0 < j) {q P k : ℕ} (hq : 2 ≤ q) (hP : 0 < P) (hjP : j ∣ P)
    {y : ℝ} (hy : 2*y < √(P*d)) (hw : 2*(q^k*P) ≤ w) (a : ℕ) :
    gaussLaw.real (Stuck d y j w a) ≤ 2*(low^k + k*(32/q)) := by
  refine (measureReal_union_le _ _).trans ?_
  rw [neg_law.measureReal_preimage (Stay_meas d y j w a).nullMeasurableSet, ← two_mul]
  exact mul_le_mul_of_nonneg_left (escape_one hd hj hq hP hjP hy hw a) zero_le_two

end OracleCount.PriceLimit
