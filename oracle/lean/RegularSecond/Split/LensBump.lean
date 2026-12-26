module

public import RegularSecond.Split.LensDef

/-! # A smooth derivative concentrated just to the right of 1

Use the constant polynomial in the smooth profile construction. Its
value 8 is included in the normalization of the amplitude b. Shrinking
at speed N gives derivative energy of order √(log N / N).
-/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split.Focus
open LineValues

variable {θ θ₁ θ₂ : ℝ → ℝ} {ρ τ C D L b x : ℝ} {N : ℕ}

theorem profile : ∃ C > (0 : ℝ), ∃ θ θ₁ θ₂, Prof C (fun _ => 8) θ θ₁ θ₂ := by
  obtain ⟨C,hC,h⟩ := exists_prof 0 (fun _ => 0) contDiff_const (by intros; norm_num)
  obtain ⟨θ,θ₁,θ₂,hθ⟩ := h 0 (by norm_num)
  exact ⟨C,hC,θ,θ₁,θ₂,by simpa using hθ⟩

def coord (L : ℝ) (N : ℕ) (x : ℝ) := L * (N * (x - 1) - 1 / 2)

theorem coord_deriv (L : ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (coord L N) (L*N) x := by
  have h := ((((hasDerivAt_id' x).sub_const 1).const_mul (N:ℝ)).sub_const (1/2)).const_mul L
  rw [mul_one] at h
  exact h

theorem inner (hL : 4 ≤ L) (hx : |coord L N x| ≤ 1) :
    |(N:ℝ)*(x-1)-1/2| ≤ 1/L := by
  rw [coord,abs_mul,abs_of_pos (show 0 < L by linarith)] at hx
  rw [le_div_iff₀ (by linarith : 0 < L)]
  rwa [mul_comm]

theorem loc (hL : 4 ≤ L) (hN : (0:ℝ) < N) (hx : |coord L N x| ≤ 1) :
    x ∈ Icc (1+1/(4*(N:ℝ))) (1+1/(N:ℝ)) := by
  have hu := abs_le.mp ((inner hL hx).trans (one_div_le_one_div_of_le (by norm_num) hL))
  constructor
  · rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith [hu.1]
  · rw [← sub_le_iff_le_add',le_div_iff₀ hN]
    linarith [hu.2]

/-- A common budget for the sup norm of the derivative and its energy. -/
theorem amplitude (hτ : 0 < τ) (hD : 0 < D) (L C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ b ≥ (0 : ℝ), b^2 = D*LineValues.scale N/(16*N) ∧
      (b*(L*N)*(L*N)*C)^2/N ≤ τ^2 := by
  have k : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht : Tendsto (fun N : ℕ => D * L^4 * C^2 / 16 * √(log N / N)) atTop (𝓝 0) := by
    simpa using ((k.comp tendsto_natCast_atTop_atTop).sqrt.const_mul (D*L^4*C^2/16))
  filter_upwards [eventually_ge_atTop 2,ht.eventually (gt_mem_nhds (by positivity : 0 < τ^2))]
    with N hn h
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs := LineValues.scale_nonneg N
  have hb := Real.sq_sqrt (by positivity : 0 ≤ D*LineValues.scale N/(16*N))
  refine ⟨_,sqrt_nonneg _,hb,le_trans (le_of_eq ?_) h.le⟩
  have hl : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hid : √(log (N:ℝ)/N) = √(N*log (N:ℝ))/N := by
    conv_rhs =>
      rhs
      rw [← sqrt_sq hN.le]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  simp only [mul_pow,hb]
  rw [hid,LineValues.scale]
  field_simp

def packet (b L : ℝ) (N : ℕ) (θ : ℝ → ℝ) (x : ℝ) := b * θ (coord L N x)

theorem packet_deriv (hd : ∀ w, HasDerivAt θ (θ₁ w) w) (b L : ℝ) (N : ℕ)
    (x : ℝ) : HasDerivAt (packet b L N θ) (packet (b*(L*N)) L N θ₁ x) x := by
  refine (((hd _).comp x (coord_deriv L N x)).const_mul b).congr_deriv ?_
  rw [packet]; ring

theorem packet_zero (hL : 4 ≤ L) (hN : (0:ℝ) < N)
    (hz : ∀ w, 1 < |w| → θ w = 0) (b : ℝ)
    (hx : x ∉ Icc (1+1/(4*(N:ℝ))) (1+1/(N:ℝ))) : packet b L N θ x = 0 := by
  rw [packet,hz,mul_zero]
  exact not_le.mp fun hc => hx (loc hL hN hc)

theorem far (hN : (0:ℝ) < N) (x : ℝ) (hx : 1+1/(N:ℝ) < |x|) :
    x ∉ Icc (1+1/(4*(N:ℝ))) (1+1/(N:ℝ)) := by
  intro hc
  rw [abs_of_nonneg (le_trans (by positivity) hc.1)] at hx
  exact hx.not_ge hc.2

theorem piece (P : Prof C (fun _ => 8) θ θ₁ θ₂) (hC : 0 < C)
    (hτ : 0 < τ) (hL : 4 ≤ L) (hN : (1:ℝ) ≤ N) (hρ : 1/(N:ℝ) ≤ ρ/2)
    (hb : 0 ≤ b) (he : (b*(L*N)*(L*N)*C)^2/N ≤ τ^2) :
    Piece 1 ρ τ (packet (b*(L*N)) L N θ₁) (packet (b*(L*N)*(L*N)) L N θ₂) := by
  have h0 : (0:ℝ) < N := by linarith
  have hl : 0 < L := by linarith
  have z1 := fun x => packet_zero (x := x) hL h0 (fun w h => (P.z1 w h).1) (b*(L*N))
  have z2 := fun x => packet_zero (x := x) hL h0 (fun w h => (P.z1 w h).2) (b*(L*N)*(L*N))
  let r := packet (b*(L*N)) L N θ₁
  let r' := packet (b*(L*N)*(L*N)) L N θ₂
  have hs : Smooth r r' := by
    refine ⟨packet_deriv P.d2 _ _ _,⟨b*(L*N)*(L*N)*(C*(L*N)), by positivity,fun x y => ?_⟩,
      1+1/(N:ℝ),by positivity,fun x hx => z2 x (far h0 x hx)⟩
    change |packet _ _ _ _ x - packet _ _ _ _ y| ≤ _
    rw [packet,packet,← mul_sub,abs_mul,abs_of_nonneg (by positivity),mul_assoc (b * _ * _)]
    refine mul_le_mul_of_nonneg_left ((P.lip _ _).trans (le_of_eq ?_)) (by positivity)
    have e : coord L N x - coord L N y = L*N*(x-y) := by unfold coord; ring
    rw [e,abs_mul,abs_of_pos (show 0 < L*N by positivity)]
    ring
  refine ⟨hs,mean_zero (packet_deriv P.d1 _ _ _) hs.cont (R := 1+1/(N:ℝ))
    (fun x hx => packet_zero hL h0 (fun w h => P.z w h.le) b (far h0 x hx))
    (fun x hx => z1 x (far h0 x hx)),
    ⟨1/(4*(N:ℝ)),by positivity,fun x hx => z1 x fun hy =>
      hx ⟨hy.1,hy.2.trans (by gcongr)⟩⟩,fun x => ?_,?_⟩
  · rw [packet,abs_mul,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (P.b1 _) (by positivity)).trans
      (le_of_sq_le_sq (le_trans ?_ he) hτ.le)
    rw [le_div_iff₀ h0]
    calc _ ≤ (b*(L*N)*C)^2 * (L*N)^2 := by
            have hg : (N:ℝ) ≤ (L*N)^2 := by nlinarith [show (N:ℝ) ≤ L*N by nlinarith]
            gcongr
      _ = _ := by ring
  · let I := Icc 1 (1+1/(N:ℝ))
    have hi : Integrable (I.indicator fun _ => (b*(L*N)*(L*N)*C)^2) :=
      (integrableOn_const (by simp [I])).integrable_indicator measurableSet_Icc
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
      (.of_forall fun x => ?_)) ((le_of_eq ?_).trans he)
    · by_cases hx : x ∈ I
      · rw [indicator_of_mem hx]
        refine sq_le_sq.mpr ?_
        refine le_trans ?_ (le_abs_self _)
        rw [packet,abs_mul,abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (P.b2 _) (by positivity)
      · dsimp only
        rw [indicator_of_notMem hx,z2 x fun h =>
          hx ⟨le_trans (le_add_of_nonneg_right (by positivity)) h.1,h.2⟩]
        norm_num
    · rw [integral_indicator measurableSet_Icc,setIntegral_const,
        Real.volume_real_Icc_of_le (by simp),smul_eq_mul]
      ring

end OracleCount.RegularSecond.Split.Focus
