module

public import SharpRisk.Model
import Mathlib.Tactic

@[expose] public section

/-! # Two shifted grids have different noise

`alt j` is the alternating sum of the products of neighbours in a sequence of
independent standard normal variables. It is the difference of the noise of a
grid and the same grid shifted by half a bin, up to the two end bins. Its
second moment is j and its fourth moment is of order j², so its mean absolute
value is at least a constant times √j. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace OracleCount.Information
open SharpRisk

def alt : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | j+1, g => alt j g + (-1)^j * (g j * g (j+1))

/-- All moments are finite. -/
def Nice (F : (ℕ → ℝ) → ℝ) : Prop := ∀ p : ℕ, p ≠ 0 → MemLp F (p : ℝ≥0∞) gaussLaw

theorem Nice.add {F G : (ℕ → ℝ) → ℝ} (hF : Nice F) (hG : Nice G) :
    Nice (fun g => F g + G g) := fun p hp => (hF p hp).add (hG p hp)

theorem Nice.mul {F G : (ℕ → ℝ) → ℝ} (hF : Nice F) (hG : Nice G) :
    Nice (fun g => F g * G g) := by
  intro p hp
  have h2 : 2*p ≠ 0 := by omega
  have : ENNReal.HolderTriple ((2*p:ℕ):ℝ≥0∞) ((2*p:ℕ):ℝ≥0∞) (p:ℝ≥0∞) := by
    constructor
    have hp' : (p:ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
    push_cast
    rw [ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  exact (hF _ h2).fun_mul (hG _ h2)

theorem Nice.const (c : ℝ) : Nice (fun _ => c) := fun _ _ => memLp_const c

theorem Nice.pow {F : (ℕ → ℝ) → ℝ} (hF : Nice F) (k : ℕ) : Nice (fun g => F g ^ k) := by
  induction k with
  | zero => simpa using Nice.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hF

theorem Nice.int {F : (ℕ → ℝ) → ℝ} (hF : Nice F) : Integrable F gaussLaw :=
  memLp_one_iff_integrable.mp (by simpa using hF 1 one_ne_zero)

theorem nice_coord (j : ℕ) : Nice (fun g => g j) := by
  intro p _
  have h : HasLaw (fun g : ℕ → ℝ => g j) (gaussianReal 0 1) gaussLaw :=
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  have h1 : MemLp (id : ℝ → ℝ) (p:ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  rw [← h.map_eq] at h1
  exact h1.comp_of_map h.aemeasurable

theorem nice_alt (j : ℕ) : Nice (alt j) := by
  induction j with
  | zero => exact Nice.const 0
  | succ j ih => exact ih.add ((Nice.const _).mul ((nice_coord j).mul (nice_coord (j+1))))

theorem coord_moment (j k : ℕ) : ∫ g, g j ^ k ∂gaussLaw = ∫ x, x^k ∂gaussianReal 0 1 := by
  have h : HasLaw (fun g : ℕ → ℝ => g j) (gaussianReal 0 1) gaussLaw :=
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  rw [← h.map_eq, integral_map h.aemeasurable (by fun_prop)]

theorem alt_congr {j : ℕ} {g h : ℕ → ℝ} (e : ∀ i ≤ j, g i = h i) : alt j g = alt j h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [alt, alt, ih fun i hi => e i (by omega), e j (by omega), e (j+1) le_rfl]

theorem alt_measurable (j : ℕ) : Measurable (alt j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have h : Measurable fun g : ℕ → ℝ => alt j g + (-1)^j * (g j * g (j+1)) := by fun_prop
    exact h

/-- The next variable is independent of the past. -/
theorem past_split {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (j k : ℕ) :
    ∫ g, F (alt j g) (g j) * g (j+1) ^ k ∂gaussLaw =
      (∫ g, F (alt j g) (g j) ∂gaussLaw) * ∫ x, x^k ∂gaussianReal 0 1 := by
  have hI : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => g l) gaussLaw :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := hI.indepFun_finset (range (j+1)) {j+1} (by simp) fun l => measurable_pi_apply l
  let ex : (range (j+1) → ℝ) → ℕ → ℝ := fun v i => if h : i ∈ range (j+1) then v ⟨i,h⟩ else 0
  have hex : Measurable ex := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i ∈ range (j+1)
    · simp only [ex, dite_eq_left hi]; exact measurable_pi_apply _
    · simp only [ex, dite_eq_right hi]; exact measurable_const
  have h1 := h.comp (φ := fun v => F (alt j (ex v)) (ex v j))
    (ψ := fun v : (({j+1} : Finset ℕ) → ℝ) => v ⟨j+1, by simp⟩ ^ k)
    (hF.comp (((alt_measurable j).comp hex).prodMk ((measurable_pi_apply j).comp hex)))
    (by fun_prop)
  have e (g : ℕ → ℝ) : F (alt j (ex fun i => g i)) (ex (fun i => g i) j) = F (alt j g) (g j) := by
    have hh : ∀ i ≤ j, ex (fun i => g i) i = g i := fun i hi => by
      exact dite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [alt_congr hh, hh j le_rfl]
  have h2 := h1.integral_fun_mul_eq_mul_integral
    ((hF.comp (((alt_measurable j).comp hex).prodMk ((measurable_pi_apply j).comp hex))).comp
      (by fun_prop)).aestronglyMeasurable
    (Measurable.aestronglyMeasurable (by unfold Function.comp; fun_prop))
  simp only [Function.comp_apply] at h2
  rw [← coord_moment (j+1) k]
  simpa only [e] using h2

theorem nice_mix (j a b : ℕ) : Nice (fun g => alt j g ^ a * g j ^ b) :=
  ((nice_alt j).pow a).mul ((nice_coord j).pow b)

theorem mom_one : ∫ x, x^1 ∂gaussianReal 0 1 = 0 := by simp

theorem mom_two : ∫ x, x^2 ∂gaussianReal 0 1 = 1 := by
  have h := gaussLaw_sum_sq {0}
  rw [← coord_moment 0 2]; simpa using h

theorem mom_three : ∫ x, x^3 ∂gaussianReal 0 1 = 0 := by
  have h : ∫ x, x^3 ∂((gaussianReal 0 1).map fun x => -x) = ∫ x, (-x)^3 ∂gaussianReal 0 1 :=
    integral_map (by fun_prop) (by fun_prop)
  rw [gaussianReal_map_neg, neg_zero] at h
  have h1 (x : ℝ) : (-x)^3 = -(x^3) := by ring
  simp only [h1, integral_neg] at h
  linarith

/-- The fourth moment of a standard normal variable. Its value 3 is not needed. -/
def mom4 : ℝ := ∫ x, x^4 ∂gaussianReal 0 1

theorem mom4_nonneg : 0 ≤ mom4 := integral_nonneg fun x => by positivity

theorem mixed (j a b k : ℕ) : ∫ g, alt j g ^ a * g j ^ b * g (j+1) ^ k ∂gaussLaw =
    (∫ g, alt j g ^ a * g j ^ b ∂gaussLaw) * ∫ x, x^k ∂gaussianReal 0 1 :=
  past_split (F := fun x y => x^a * y^b) (by unfold Function.uncurry; fun_prop) j k

theorem sign_sq (j : ℕ) : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp

theorem nice_term (j a b k : ℕ) (c : ℝ) :
    Integrable (fun g => c * (alt j g ^ a * g j ^ b * g (j+1) ^ k)) gaussLaw :=
  ((nice_mix j a b).mul ((nice_coord (j+1)).pow k)).int.const_mul c

theorem alt_sq (j : ℕ) : ∫ g, alt j g ^ 2 ∂gaussLaw = j := by
  induction j with
  | zero => simp [alt]
  | succ j ih =>
    have e (g : ℕ → ℝ) : alt (j+1) g ^ 2 = 1 * (alt j g ^ 2 * g j ^ 0 * g (j+1) ^ 0) +
        2*(-1)^j * (alt j g ^ 1 * g j ^ 1 * g (j+1) ^ 1) +
        1 * (alt j g ^ 0 * g j ^ 2 * g (j+1) ^ 2) := by
      rw [alt]; linear_combination (g j * g (j+1))^2 * sign_sq j
    simp only [e]
    rw [integral_add ((nice_term _ _ _ _ _).fun_add (nice_term _ _ _ _ _)) (nice_term _ _ _ _ _),
      integral_add (nice_term _ _ _ _ _) (nice_term _ _ _ _ _)]
    simp only [integral_const_mul, mixed, mom_one, mom_two]
    simp [ih, coord_moment, mom_two]

theorem alt_joint (j : ℕ) :
    ∫ g, alt j g ^ 2 * g j ^ 2 ∂gaussLaw ≤ j + mom4 := by
  cases j with
  | zero => simpa [alt] using mom4_nonneg
  | succ j =>
    have e (g : ℕ → ℝ) : alt (j+1) g ^ 2 * g (j+1) ^ 2 =
        1 * (alt j g ^ 2 * g j ^ 0 * g (j+1) ^ 2) +
        2*(-1)^j * (alt j g ^ 1 * g j ^ 1 * g (j+1) ^ 3) +
        1 * (alt j g ^ 0 * g j ^ 2 * g (j+1) ^ 4) := by
      rw [alt]; linear_combination (g j * g (j+1))^2 * g (j+1)^2 * sign_sq j
    simp only [e]
    rw [integral_add ((nice_term _ _ _ _ _).fun_add (nice_term _ _ _ _ _)) (nice_term _ _ _ _ _),
      integral_add (nice_term _ _ _ _ _) (nice_term _ _ _ _ _)]
    simp only [integral_const_mul, mixed, mom_three, mom_two]
    simp [alt_sq, coord_moment, mom_two, mom4]

def altQ : ℝ := 3 + 6*mom4 + mom4^2

theorem altQ_pos : 0 < altQ := by unfold altQ; have := mom4_nonneg; positivity

theorem alt_four (j : ℕ) :
    ∫ g, alt j g ^ 4 ∂gaussLaw ≤ 3*(j:ℝ)^2 + (6*mom4 + mom4^2) * j := by
  induction j with
  | zero => simp [alt]
  | succ j ih =>
    have h3 : ((-1:ℝ)^j)^3 = (-1)^j := by rw [pow_succ, sign_sq, one_mul]
    have h4 : ((-1:ℝ)^j)^4 = 1 := by
      rw [show ((-1:ℝ)^j)^4 = (((-1:ℝ)^j)^2)^2 by ring, sign_sq, one_pow]
    have e (g : ℕ → ℝ) : alt (j+1) g ^ 4 = 1 * (alt j g ^ 4 * g j ^ 0 * g (j+1) ^ 0) +
        4*(-1)^j * (alt j g ^ 3 * g j ^ 1 * g (j+1) ^ 1) +
        6 * (alt j g ^ 2 * g j ^ 2 * g (j+1) ^ 2) +
        4*(-1)^j * (alt j g ^ 1 * g j ^ 3 * g (j+1) ^ 3) +
        1 * (alt j g ^ 0 * g j ^ 4 * g (j+1) ^ 4) := by
      rw [alt]
      linear_combination 6*(alt j g)^2*(g j * g (j+1))^2 * sign_sq j +
        4*(alt j g)*(g j * g (j+1))^3 * h3 + (g j * g (j+1))^4 * h4
    simp only [e]
    have n := @nice_term j
    rw [integral_add ((((n _ _ _ _).fun_add (n _ _ _ _)).fun_add (n _ _ _ _)).fun_add (n _ _ _ _)) (n _ _ _ _),
      integral_add (((n _ _ _ _).fun_add (n _ _ _ _)).fun_add (n _ _ _ _)) (n _ _ _ _),
      integral_add ((n _ _ _ _).fun_add (n _ _ _ _)) (n _ _ _ _),
      integral_add (n _ _ _ _) (n _ _ _ _)]
    simp only [integral_const_mul, mixed, mom_one, mom_two, mom_three]
    have hj := alt_joint j
    simp only [pow_zero, mul_one, one_mul, mul_zero, add_zero, integral_const, probReal_univ,
      smul_eq_mul, coord_moment, Nat.cast_add, Nat.cast_one]
    change _ + 6 * _ + mom4 * mom4 ≤ _
    nlinarith

/-- The mean absolute difference of the noise is at least of order √j. -/
def duoC : ℝ := 3 / (4*√altQ)

theorem duoC_pos : 0 < duoC := by have := altQ_pos; unfold duoC; positivity

theorem alt_abs (j : ℕ) : duoC * √j ≤ ∫ g, |alt j g| ∂gaussLaw := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [alt]
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hQ := altQ_pos
  let l := √altQ * √j
  have hl : 0 < l := by unfold l; positivity
  have hl2 : l^2 = altQ * j := by
    unfold l; rw [mul_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt (by positivity)]
  have hp (g : ℕ → ℝ) : (1/l) * alt j g ^ 2 - 1/(4*l^3) * alt j g ^ 4 ≤ |alt j g| := by
    set u := |alt j g|
    have hu : 0 ≤ u := abs_nonneg _
    rw [← sq_abs (alt j g), show alt j g ^ 4 = u^4 by
      rw [show u^4 = (u^2)^2 by ring, sq_abs]; ring]
    change 1/l * u^2 - _ ≤ u
    rw [show 1/l * u^2 - 1/(4*l^3) * u^4 = (4*l^2*u^2 - u^4)/(4*l^3) by field_simp,
      div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hu (mul_nonneg (add_nonneg hu (mul_nonneg zero_le_two hl.le))
      (sq_nonneg (u-l))), mul_nonneg hu (pow_nonneg hl.le 3),
      mul_nonneg hu (mul_nonneg hl.le (sq_nonneg (u-l)))]
  have h := integral_mono (f := fun g => 1/l * alt j g ^ 2 - 1/(4*l^3) * alt j g ^ 4) ((((nice_alt j).pow 2).int.const_mul (1/l)).sub
    (((nice_alt j).pow 4).int.const_mul (1/(4*l^3)))) (nice_alt j).int.abs hp
  rw [integral_sub (((nice_alt j).pow 2).int.const_mul _)
    (((nice_alt j).pow 4).int.const_mul _), integral_const_mul, integral_const_mul, alt_sq] at h
  refine le_trans ?_ h
  have h4 : ∫ g, alt j g ^ 4 ∂gaussLaw ≤ altQ * (j:ℝ)^2 := by
    refine (alt_four j).trans ?_
    have := mom4_nonneg
    unfold altQ
    nlinarith [mul_le_mul_of_nonneg_left hj1 (show 0 ≤ (6*mom4+mom4^2)*j by positivity)]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1/(4*l^3) by positivity)
  have h6 : 1/(4*l^3) * (altQ * (j:ℝ)^2) = 1/4 * (j/l) := by
    rw [show altQ * (j:ℝ)^2 = l^2 * j by rw [hl2]; ring]; field_simp
  have h7 : duoC * √j = 3/4 * (j/l) := by
    have : (j:ℝ) = √j * √j := (Real.mul_self_sqrt (by positivity)).symm
    unfold duoC l
    nth_rw 2 [this]
    field_simp
  rw [h7]; linarith [show 1/l*(j:ℝ) = j/l by ring]

end OracleCount.Information
