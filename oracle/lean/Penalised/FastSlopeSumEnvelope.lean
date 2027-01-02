module
public import Penalised.FastSlopeSumCrude
import Mathlib.Tactic

/-! An absolute score bound proportional to length for arbitrary partial partitions, even when both exterior gaps are tiny. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumEnvelope
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}

structure Safe (n k : ℕ) (f : ℝ → ℝ) (α γ w h L : ℝ) : Prop where
  sample : 2 ≤ n
  level : 4 ≤ L
  cap : L ≤ (n:ℝ)^2
  width : 0 < w
  dense : 1 ≤ n*w
  small : h ∈ Ioc (0:ℝ) 1
  inverse : h⁻¹ ≤ n
  fit : 0 ≤ α
  loss : 0 ≤ γ
  degree : 1 ≤ k
  fit_le : α ≤ k
  loss_le : γ ≤ k
  dom : 2/(γ*(1+γ))*(1+γ) ≤ (n:ℝ)
  cont : Continuous (ext f)
  values : ∀ x ∈ Icc (0:ℝ) 1, ext f x ∈ Ioc (0:ℝ) n
  gen : ∀ x ∈ Icc (0:ℝ) n, |Bias.phi α x| ≤ 2*(n:ℝ)^(k+2)

def ceiling (n k : ℕ) := 6*(n:ℝ)^(k+4)

theorem height (R : Safe n k f α γ w h L) (he : w ≤ e.2-e.1) (Y : Fin n → ℝ) :
    sampleHeight Y e.1 e.2 ∈ Icc (0:ℝ) n := by
  have hm := mass_bounds Y e.1 e.2
  exact ⟨div_nonneg hm.1 (R.width.le.trans he),(div_le_iff₀ (R.width.trans_le he)).mpr
    (hm.2.trans (R.dense.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))))⟩

theorem expense (R : Safe n k f α γ w h L) (he : w ≤ e.2-e.1)
    (hi : Bias.Inside e) (Y : Fin n → ℝ) :
    |MarkedBase.cell γ (ext f) Y e| ≤ (e.2-e.1)*(2*(n:ℝ)^(k+2)) := by
  rw [abs_of_nonneg (MarkedCrude.nonneg (fun x hx => (R.values x hx).1) R.loss R.sample hi)]
  let t := mixHeight (MarkedBase.mix γ n) (sampleHeight Y e.1 e.2)
  have hc : Continuous (fun x => powerDev γ (ext f x) t) :=
    (((Bias.phi_cont R.loss).comp R.cont).sub continuous_const).sub
      (continuous_const.mul (R.cont.sub continuous_const))
  have hb := intervalIntegral.integral_mono_on hi.2.1.le (hc.intervalIntegrable _ _ (μ := volume))
    (intervalIntegrable_const (c := 2*(n:ℝ)^(k+2))) (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := R.values x (Icc_subset_Icc hi.1 hi.2.2 hx)
      exact divergence R.loss R.loss_le R.degree R.sample R.dom h₁ h₂ (height R he Y))
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hb

theorem penalty_bound (R : Safe n k f α γ w h L) (he : w ≤ e.2-e.1)
    (Y : Fin n → ℝ) : |penalty α Y {e}| ≤ (e.2-e.1)*(n:ℝ)^(k+1) := by
  obtain ⟨ha,hb⟩ := height R he Y
  obtain ⟨hm,hm'⟩ := mass_bounds Y e.1 e.2
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) R.sample
  rw [penalty,Finset.sum_singleton,abs_of_nonneg
    (mul_nonneg (rpow_nonneg ha _) (sub_nonneg.mpr hm'))]
  have hu : sampleHeight Y e.1 e.2 ^ α ≤ (n:ℝ)^k := by
    rw [← rpow_natCast]
    exact (rpow_le_rpow ha hb R.fit).trans (rpow_le_rpow_of_exponent_le hn R.fit_le)
  refine (mul_le_of_le_one_right (rpow_nonneg ha _) (sub_le_self _ hm)).trans (hu.trans ?_)
  rw [pow_succ,mul_comm _ ((n:ℝ)^k*n),mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (R.dense.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))


theorem point (R : Safe n k f α γ w h L) (he : w ≤ e.2-e.1)
    (hi : Bias.Inside e) (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1) (Y : Fin n → ℝ) :
    |scoreAt α γ f h L p v Y {e}| ≤ (e.2-e.1)*ceiling n k := by
  have hd := sub_pos.mpr hi.2.1
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) R.sample
  have hp' : |p| ≤ 2*(n:ℝ)^2 := by
    rw [abs_of_nonneg (by linarith [hp.1,R.level] : 0 ≤ p)]
    linarith [hp.2,R.cap]
  have hpen := mul_le_mul hp' (penalty_bound R he Y) (abs_nonneg _) (by positivity)
  have hfit : |criterion α p Y {e}| ≤ (e.2-e.1)*(4*(n:ℝ)^(k+4)) := by
    rw [criterion,Finset.sum_singleton]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hd,abs_of_nonneg (Nat.cast_nonneg n)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (R.gen _ (height R he Y)) hd.le) (Nat.cast_nonneg n)) hpen).trans ?_
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega : k+3 ≤ k+4)) hd.le
    simp only [pow_add] at hs ⊢
    linarith only [hs]
  have hj : |powerLoss γ (MarkedBase.mix γ n) (ext f) Y (longs {e} (h/L^6))| ≤
      (e.2-e.1)*(2*(n:ℝ)^(k+2)) := by
    rw [longs,powerLoss,Finset.sum_filter,Finset.sum_singleton]
    split
    · exact expense R he hi Y
    rw [abs_zero];positivity
  rw [scoreAt]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos R.small.1,PressureValue.charge,abs_mul (h⁻¹^2),
    abs_of_nonneg (sq_nonneg (h⁻¹))]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) R.small.2).trans hfit)
    ((mul_le_of_le_one_left (by positivity) hv).trans
      (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr R.small.1.le) R.inverse 2)
        hj (abs_nonneg _) (sq_nonneg _)))).trans_eq ?_
  unfold ceiling
  simp only [pow_add]
  ring

theorem patch (R : Safe n k f α γ w h L) (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) (hD : Feasible w x y D) (Y : Fin n → ℝ) :
    |scoreAt α γ f h L p v Y D| ≤ (y-x)*ceiling n k := by
  rw [score_sum,← ShapePatch.sum_length hD.1 hxy,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨hl,hm,hr⟩ := hD.1.proper e he
  exact point R (hD.2 _ he) ⟨hx.trans hl,hm,hr.trans hy⟩ hp hv Y

end OracleCount.Penalised.Extreme.Fast.SlopeSumEnvelope
