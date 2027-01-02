module
public import Penalised.FastSlopeSumGlue
import Mathlib.Tactic

/-! Polynomial height bounds that also hold on sample paths discarded by the coupling. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumCrude
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}

/-- No lower bound on the observed occupancy. -/
theorem generator (ha : 0 ≤ α) (hk : α ≤ (k:ℝ)) (hk' : 1 ≤ k) :
    ∀ᶠ u : ℝ in atTop, ∀ x ∈ Icc 0 u, |Bias.phi α x| ≤ 2*u^(k+2) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Bias.phi_cont ha).continuousOn
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop M,
    eventually_ge_atTop (2/(α*(1+α)))] with u hu hm hu' x hx
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hq := le_self_pow₀ hu (by omega : k+2 ≠ 0)
  by_cases h : x ≤ 1
  · rw [← Real.norm_eq_abs]
    exact (hM _ ⟨hx.1,h⟩).trans (by linarith)
  have hh : 1 ≤ x := (not_le.mp h).le
  have hh' := zero_lt_one.trans_le hh
  rcases ha.eq_or_lt with rfl|ha
  · simp only [Bias.phi,↓reduceIte,abs_of_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hh'.le (log_nonneg hh)))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ u*u := mul_le_mul hx.2 ((log_le_sub_one_of_pos hh').trans (by linarith [hx.2]))
        (log_nonneg hh) hp.le
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ hu (by omega)
  have h₁ : 0 ≤ x^(1+α)-x := sub_nonneg.mpr (by
    simpa using rpow_le_rpow_of_exponent_le hh (by linarith : (1:ℝ) ≤ 1+α))
  have h₂ : x^(1+α) ≤ u^(k+1) := by
    rw [← rpow_natCast]
    exact (rpow_le_rpow hh'.le hx.2 (by positivity : 0 ≤ 1+α)).trans
      (rpow_le_rpow_of_exponent_le hu (by push_cast;linarith))
  rw [Bias.phi,ite_eq_right ha.ne',abs_of_nonneg (by positivity),mul_div_right_comm]
  exact (mul_le_mul hu' ((sub_le_self _ hh'.le).trans h₂) h₁ hp.le).trans
    (by rw [show k+2 = (k+1)+1 by omega,pow_succ' _ (k+1)];exact le_mul_of_one_le_left (by positivity) (by norm_num))

theorem divergence (hg : 0 ≤ γ) (hk : γ ≤ (k:ℝ)) (hk' : 1 ≤ k)
    (hn : 2 ≤ n) (hu : 2/(γ*(1+γ))*(1+γ) ≤ (n:ℝ))
    (hx : 0 < x) (hx' : x ≤ n) (hy : y ∈ Icc (0:ℝ) n) :
    powerDev γ x (mixHeight (MarkedBase.mix γ n) y) ≤ 2*(n:ℝ)^(k+2) := by
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := zero_lt_one.trans_le h₁
  rcases hg.eq_or_lt with rfl|hg
  · simp only [MarkedBase.mix,↓reduceIte]
    change dev x (blend n y) ≤ _
    have hf := blend_floor hn hy.1
    have hb : blend n y ≤ n := by
      rw [blend]
      calc
        _ ≤ (1-1/(n:ℝ))*n + 1/n :=
          add_le_add_left (mul_le_mul_of_nonneg_left hy.2
            (sub_nonneg.mpr ((div_le_one hp).mpr h₁))) _
        _ ≤ _ := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']; linarith [(div_le_one hp).mpr h₁]
    have hy' := (by positivity : 0 < 1/(n:ℝ)).trans_le hf
    have hs : (x-blend n y)^2 ≤ (n:ℝ)^2 := by
      rw [← sq_abs (x-_)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    refine (dev_le hx hy').trans ?_
    calc
      _ ≤ 2*(n:ℝ)^2 / (1/n) := by gcongr
      _ = 2*(n:ℝ)^3 := by field_simp
      _ ≤ _ := by gcongr; omega
  simp only [MarkedBase.mix,ite_eq_right hg.ne',mixHeight,sub_zero,one_mul,add_zero]
  refine (power_crude hg h₁ hk ⟨hx.le,hx'⟩ hy).trans ?_
  exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ (n:ℝ)^(k+1))).trans
    (by rw [pow_succ' _ (k+1)];exact le_mul_of_one_le_left (by positivity) (by norm_num))

end OracleCount.Penalised.Extreme.Fast.SlopeSumCrude
