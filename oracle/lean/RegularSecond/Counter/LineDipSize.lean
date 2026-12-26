module

public import RegularSecond.Counter.LineDipEdge

/-! # The quadratic wave contribution is negligible compared with the interaction -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter.LineDip
open LineValues

variable {ψ : ℝ → ℝ} {N : ℕ}

def packet (ψ : ℝ → ℝ) (N : ℕ) := wave (coeff N) ψ (2*N)

theorem packet_facts (B : Bdd ψ (deriv ψ) (1/2)) (N : ℕ) :
    Continuous (inc ψ N) ∧ (∀ x, HasDerivAt (packet ψ N) (inc ψ N x) x) ∧
    (∀ x, 1/2 < |x| → packet ψ N x = 0) ∧ (∀ x, 1/2 < |x| → inc ψ N x = 0) := by
  have := B.cont
  have := B.contF
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold inc waveR
    exact continuous_const.mul (((B.cont).mul (by fun_prop)).sub
      (continuous_const.mul (B.contF.mul (by fun_prop))))
  · intro x
    have hx : HasDerivAt (fun y => π * ((2*N:ℕ):ℝ) * y) (π * ((2*N:ℕ):ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (π * ((2*N:ℕ):ℝ))
    refine (((B.deriv x).const_mul (coeff N)).mul hx.cos).congr_deriv ?_
    simp only [inc, waveR]; ring
  · intro x hx; rw [packet, wave, B.z _ hx]; ring
  · intro x hx; rw [inc, waveR, B.z _ hx, B.z1 _ hx]; ring

theorem wave_energy (B : Bdd ψ (deriv ψ) (1/2)) : ∃ D > (0:ℝ),
    ∀ N : ℕ, 2 ≤ N → ∫ x, inc ψ N x ^ 2 ≤ D * amp N ^ 2 := by
  have h1 := (memLp_of_supp B.contF B.z).integrable_sq
  have h2 := (memLp_of_supp B.cont B.z1).integrable_sq
  let U := ∫ x, ψ x ^ 2
  let V := ∫ x, deriv ψ x ^ 2
  have hu : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2 * (V + U) + 1, by positivity, fun N hN => ?_⟩
  obtain ⟨hc, _, _, hz⟩ := packet_facts B N
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have ha : 0 ≤ amp N := div_nonneg (log_nonneg (by linarith)) (by positivity)
  have hc0 : 0 ≤ coeff N := by unfold coeff; positivity
  have hca : coeff N ≤ amp N := div_le_self ha (by nlinarith [pi_gt_three])
  have he (x : ℝ) : |inc ψ N x| ≤ amp N * (|deriv ψ x| + |ψ x|) := by
    let w := π * ((2*N:ℕ):ℝ)
    have hp : 0 < w := by unfold w; positivity
    have hq : coeff N * w = amp N := by unfold coeff w; push_cast; field_simp
    rw [inc, waveR, abs_mul, abs_of_nonneg hc0]
    calc
      _ ≤ coeff N * (|deriv ψ x * cos (w*x)| + |w * (ψ x * sin (w*x))|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hc0
      _ ≤ coeff N * (|deriv ψ x| * 1 + w * (|ψ x| * 1)) := by
        rw [abs_mul, abs_mul, abs_of_pos hp, abs_mul]
        gcongr
        · exact abs_cos_le_one _
        · exact abs_sin_le_one _
      _ ≤ _ := by
        rw [mul_one, mul_one, mul_add, ← mul_assoc, hq, mul_add]
        gcongr
  have h3 : Integrable fun x => deriv ψ x ^ 2 + ψ x ^ 2 := h2.add h1
  calc
    _ ≤ ∫ x, 2 * amp N ^ 2 * (deriv ψ x ^ 2 + ψ x ^ 2) := by
      refine integral_mono (memLp_of_supp hc hz).integrable_sq (h3.const_mul _) fun x => ?_
      calc
        _ ≤ (amp N * (|deriv ψ x| + |ψ x|)) ^ 2 := by rw [← sq_abs]; gcongr; exact he x
        _ ≤ _ := by
          rw [mul_pow, mul_assoc, mul_left_comm 2]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          nlinarith [sq_nonneg (|deriv ψ x| - |ψ x|), sq_abs (deriv ψ x), sq_abs (ψ x)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add h2 h1]
      unfold V U
      nlinarith [sq_nonneg (amp N)]

end OracleCount.RegularSecond.Counter.LineDip
