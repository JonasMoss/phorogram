module
public import RegularSecond.Split.Packet
public import RegularSecond.LineValues.Low

/-! # Demodulation of a wave sampled near its resonant width

On grid edges the cosine at frequency πN equals the cosine at the
difference frequency times an alternating sign. The parallelogram
identity reduces the projection to a Riemann sum with a remainder
controlled by the squared derivative of this slower wave. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split.Wave
open LineValues
variable {ψ ψ' : ℝ → ℝ} {N : ℕ} {R h a ω b β I V W D ε κ T : ℝ}

def env (ψ : ℝ → ℝ) (ω b x : ℝ) := ψ x * cos (ω*x + b)
def env' (ψ ψ' : ℝ → ℝ) (ω b x : ℝ) :=
  ψ' x * cos (ω*x + b) - ω * (ψ x * sin (ω*x + b))

def J (ψ : ℝ → ℝ) (ω b : ℝ) := ∫ x, env ψ ω b x ^ 2

theorem bdd (H : Bdd ψ ψ' R) (ω b : ℝ) :
    Bdd (env ψ ω b) (env' ψ ψ' ω b) R := by
  refine ⟨fun x => ?_,?_,fun x hx => ?_,fun x hx => ?_⟩
  · have hh : HasDerivAt (fun t : ℝ => ω*t + b) ω x := by
      simpa using ((hasDerivAt_id x).const_mul ω).add_const b
    exact ((H.deriv x).mul hh.cos).congr_deriv (by rw [env']; ring)
  · have := H.contF; have := H.cont; unfold env'; fun_prop
  · simp [env,H.z x hx]
  · simp [env',H.z x hx,H.z1 x hx]

theorem env_le (x : ℝ) : |env ψ ω b x| ≤ |ψ x| := by
  rw [env,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem deriv_le (x : ℝ) : |env' ψ ψ' ω b x| ≤ |ψ' x| + |ω| * |ψ x| := by
  refine (abs_sub _ _).trans (add_le_add (env_le (ψ := ψ') x) ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    (abs_nonneg _)

theorem J_le (H : Bdd ψ ψ' R) (ω b : ℝ) : J ψ ω b ≤ ∫ x, ψ x ^ 2 :=
  integral_mono (bdd H ω b).square.i H.square.i fun x => sq_le_sq.mpr (env_le x)

theorem variation (H : Bdd ψ ψ' R) (ω b : ℝ) :
    (∫ x, |2 * env ψ ω b x * env' ψ ψ' ω b x|) ≤
      (∫ x, |2 * ψ x * ψ' x|) + 2 * |ω| * ∫ x, ψ x ^ 2 := by
  rw [← integral_const_mul, ← integral_add H.square.i1 (H.square.i.const_mul _)]
  refine integral_mono (bdd H ω b).square.i1 (H.square.i1.add (H.square.i.const_mul _)) fun x => ?_
  simp only [abs_mul]
  calc
    _ ≤ |(2:ℝ)| * |ψ x| * (|ψ' x| + |ω| * |ψ x|) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (env_le _) (abs_nonneg _))
        (deriv_le _) (abs_nonneg _) (by positivity)
    _ = _ := by rw [abs_of_pos (by norm_num : (0:ℝ) < 2),← sq_abs (ψ x)]; ring

theorem energy (H : Bdd ψ ψ' R) (ω b : ℝ) :
    (∫ x, env' ψ ψ' ω b x ^ 2) ≤
      2 * (∫ x, ψ' x ^ 2) + 2 * |ω|^2 * ∫ x, ψ x ^ 2 := by
  have hi := (memLp_of_supp H.cont H.z1).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _)
    (H.square.i.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.const_mul _).add (H.square.i.const_mul _)) (.of_forall fun x => ?_)
  dsimp
  rw [← sq_abs (env' _ _ _ _ _),← sq_abs (ψ' x),← sq_abs (ψ x)]
  calc
    _ ≤ (|ψ' x| + |ω| * |ψ x|)^2 := by gcongr; exact deriv_le _
    _ ≤ _ := by nlinarith [sq_nonneg (|ψ' x| - |ω| * |ψ x|)]

def S (β : ℝ) (ψ : ℝ → ℝ) (N : ℕ) (h a : ℝ) :=
  (∑' k : ℤ, (wave β ψ N (a + (k + 1 : ℤ) * h) - wave β ψ N (a + k * h)) ^ 2) / h

def freq (N : ℕ) (h : ℝ) := π*((N:ℝ) - 1/h)
def arg (h a : ℝ) := π*(1/h)*a

theorem alternating (H : Bdd ψ ψ' R) (hh : 0 < h) (β : ℝ) (N : ℕ) (a : ℝ) :
    let F := env ψ (freq N h) (arg h a)
    S β ψ N h a = β ^ 2 / h * (4 * (∑' k : ℤ, F (a + k*h)^2)
      - ∑' k : ℤ, (F (a + (k+1:ℤ)*h) - F (a + k*h))^2) := by
  intro F
  let t : ℤ → ℝ := fun k => F (a + k*h)
  have Q := bdd H (freq N h) (arg h a)
  have m0 : Summable fun k => t k ^ 2 := Q.square.sum hh a
  have m1 : Summable fun k => t (k + 1) ^ 2 := (Equiv.addRight (1:ℤ)).summable_iff.mpr m0
  have m2 : ∑' k, t (k + 1) ^ 2 = ∑' k, t k ^ 2 := (Equiv.addRight (1:ℤ)).tsum_eq fun k => t k ^ 2
  have n1 : Summable fun k => (t (k+1) - t k)^2 := (Q.incr hh a).1
  have ew (k : ℤ) : wave β ψ N (a + k*h) = β * t k * (-1)^k := by
    rw [wave,show π * N * (a + k*h) = freq N h * (a + k*h) + arg h a + k*π
      by unfold freq arg; field_simp; ring,cos_add_int_mul_pi]
    unfold t F env; ring
  have e (k : ℤ) : (wave β ψ N (a + (k+1:ℤ)*h) - wave β ψ N (a + k*h))^2 =
      β^2 * ((2*t (k+1)^2 + 2*t k^2) - (t (k+1) - t k)^2) := by
    rw [ew,ew,zpow_add_one₀ (by norm_num)]
    have : ((-1:ℝ)^k)^2 = 1 := by rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul]; norm_num
    linear_combination (β^2 * (t (k+1) + t k)^2) * this
  unfold S
  simp_rw [e]
  rw [tsum_mul_left,((m1.mul_left 2).add (m0.mul_left 2)).tsum_sub n1,
    (m1.mul_left 2).tsum_add (m0.mul_left 2),tsum_mul_left,tsum_mul_left,m2]
  unfold t; ring

end OracleCount.RegularSecond.Split.Wave
