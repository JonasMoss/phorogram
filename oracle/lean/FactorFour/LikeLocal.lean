module
public import FactorFour.LikeDefs
public import FactorFour.Positive
public import FactorFour.Sample
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Likelihood: the population loss of a cut vector is smooth, and bin averages and empirical
heights are the best heights. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w η : ℝ} {s t : Fin (k+1) → ℝ} {f : ℝ → ℝ}

/-- Likelihood: the jump of the log heights of the best histogram at each cut. -/
def likelihood (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) : Problem k where
  f := f
  s := s
  D t := kl f (average f t)
  coef j := jump (fun i => Real.log (height f s i)) j

theorem width_le (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (i : Fin k) : width t i ≤ 1 := by
  unfold width; linarith [(mem01 hw ht i.succ).2,(mem01 hw ht i.castSucc).1]

theorem width_sum (ht : t ∈ Cuts k w) : ∑ i, width t i = 1 := by
  have := sum_steps t
  rw [ht.1,ht.2.1,sub_zero] at this
  exact this

theorem mass_sum (hf : Density f) (hw : 0 ≤ w) (ht : t ∈ Cuts k w) : ∑ i, mass f t i = 1 := by
  simp only [mass_eq hf hw ht]
  rw [sum_steps fun j => F f (t j),ht.1,ht.2.1]
  have h0 : F f 0 = 0 := prim_zero
  have h1 : F f 1 = 1 := hf.h1.dens.prim_one
  rw [h0,h1,sub_zero]

/-- A positive lower bound for f bounds every bin average. -/
theorem height_ge (hf : Density f) : ∃ b > 0, ∀ {w : ℝ}, 0 < w → ∀ {t : Fin (k+1) → ℝ},
    t ∈ Cuts k w → ∀ i, b ≤ height f t i ∧ height f t i ≤ 1/w ∧ 0 < mass f t i := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hf.smooth.continuousOn
  refine ⟨f x,hf.pos x hx,fun {w} hw {t} ht i => ?_⟩
  have h1 := width_pos hw ht i
  have hl : t i.castSucc ≤ t i.succ := mono hw.le ht (Fin.castSucc_le_succ i)
  have h2 : f x * width t i ≤ mass f t i := by
    have hs : Icc (t i.castSucc) (t i.succ) ⊆ Icc 0 1 :=
      Icc_subset_Icc (mem01 hw.le ht _).1 (mem01 hw.le ht _).2
    have hu : uIcc (t i.castSucc) (t i.succ) = Icc (t i.castSucc) (t i.succ) := uIcc_of_le hl
    have := intervalIntegral.integral_mono_on hl (intervalIntegrable_const (μ := volume) (c := f x))
      ((hf.smooth.continuousOn.mono (hu ▸ hs)).intervalIntegrable) fun y hy => hm (hs hy)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at this
    exact this
  refine ⟨(le_div_iff₀ h1).mpr h2,?_,(mul_pos (hf.pos x hx) h1).trans_le h2⟩
  exact div_le_div₀ zero_le_one ((le_abs_self _).trans (mass_abs hf hw.le ht i)) hw (ht.2.2 i)

theorem height_pos (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) (i : Fin k) :
    0 < height f t i := by
  obtain ⟨b,hb,h⟩ := height_ge (k := k) hf
  exact hb.trans_le (h hw ht i).1

theorem logTest_average (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) :
    logTest f (average f t) = -∑ i, Real.log (height f t i) * mass f t i :=
  logTest_step hf hw.le ht fun _ _ => rfl

theorem kl_average (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) :
    kl f (average f t) = -∑ i, Real.log (height f t i) * mass f t i +
      ∫ x in (0:ℝ)..1, f x * Real.log (f x) := by
  rw [← logTest_average hf hw ht]
  exact kl_step hf hw.le ht (height_pos hf hw ht) fun _ _ => rfl

/-- Gibbs' inequality for heights: q/l is the best choice. -/
theorem gibbs {q l g : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hl : ∀ i, 0 < l i) (hg : ∀ i, 0 < g i)
    (h : ∑ i, g i * l i ≤ ∑ i, q i) :
    ∑ i, Real.log (g i) * q i ≤ ∑ i, Real.log (q i/l i) * q i := by
  have hi (i : Fin k) : Real.log (g i) * q i - Real.log (q i/l i) * q i ≤ g i * l i - q i := by
    rcases (hq i).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using (mul_pos (hg i) (hl i)).le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (hg i) (div_pos h0 (hl i)))
      rw [Real.log_div (hg i).ne' (div_pos h0 (hl i)).ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 h0.le
      have h3 : (g i/(q i/l i) - 1) * q i = g i * l i - q i := by
        have := h0.ne'; have := (hl i).ne'; field_simp
      linarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at this
  linarith

/-- Among all histogram densities with cuts t, the bin averages have the smallest loss. -/
theorem average_best_log (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (h : ∑ i, c i * width t i = 1) :
    kl f (average f t) ≤ kl f (step t c) := by
  rw [kl_average hf hw ht,kl_step hf hw.le ht hc fun _ _ => rfl,
    logTest_step hf hw.le ht fun _ _ => rfl]
  have hp (i) : 0 < mass f t i := by
    obtain ⟨b,_,h⟩ := height_ge (k := k) hf
    exact (h hw ht i).2.2
  exact add_le_add_left (neg_le_neg (gibbs (fun i => (hp i).le) (width_pos hw ht) hc
    (by rw [h,mass_sum hf hw.le ht]))) _

theorem freq_nonneg (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) (i : Fin k) : 0 ≤ freq X t i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) n.cast_nonneg

theorem freq_sum (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) : ∑ i, freq X t i = 1 := by
  simp only [freq_cdf hw ht]
  rw [sum_steps fun j => leftCDF X (t j),ht.1,ht.2.1]
  have h1 : leftCDF X 1 = 1 := by
    simp [leftCDF,(hX _).2,(Nat.cast_pos.mpr hn).ne']
  have h0 : leftCDF X 0 = 0 := by simp [leftCDF,not_lt.mpr (hX _).1]
  rw [h1,h0,sub_zero]

/-- Among all histogram densities with cuts t, the empirical heights have the best likelihood. -/
theorem fitted_best_log (hw : 0 < w) (ht : t ∈ Cuts k w) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (h : ∑ i, c i * width t i = 1) : logScore X (fitted X t) ≤ logScore X (step t c) := by
  rw [fitted,logScore_step hw.le ht fun _ => rfl,logScore_step hw.le ht fun _ => rfl]
  exact neg_le_neg (gibbs (fun i => freq_nonneg X t i) (width_pos hw ht) hc
    (by rw [h,freq_sum hw.le ht hn hX]))

/-- The loss as an explicit function of the cuts, up to a constant. -/
def logEnergy (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  -∑ i : Fin k, Real.log ((F f (t i.succ) - F f (t i.castSucc)) / (t i.succ - t i.castSucc)) *
    (F f (t i.succ) - F f (t i.castSucc))

theorem logEnergy_eq (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) :
    logEnergy f t = -∑ i, Real.log (height f t i) * mass f t i := by
  unfold logEnergy height
  simp only [mass_eq hf hw.le ht,width]

theorem log_regular (hf : Density f) (hw : 0 < w) (hb : BestLogCuts f k w s) :
    Regular (likelihood f s).D w s := by
  have hq (t : Fin (k+1) → ℝ) (ht : t ∈ Cuts k w) (i : Fin k) :
      0 < (F f (t i.succ) - F f (t i.castSucc)) / (t i.succ - t i.castSucc) := by
    have := height_pos hf hw ht i
    rwa [height,mass_eq hf hw.le ht] at this
  refine Regular.congr (E := logEnergy f) ⟨?_,?_⟩ hb.left hb.right hb.wide
    fun t ht => (kl_average hf hw ht).trans (by rw [logEnergy_eq hf hw ht])
  · have hz : pin (0 : Fin (k+1) → ℝ) = 0 := pin_eq ⟨rfl,rfl⟩
    have hp := fun j => (cut_smooth hf hw hb.mem j).1
    have hF := fun j => (cut_smooth hf hw hb.mem j).2
    unfold logEnergy
    refine (ContDiffAt.sum fun i _ => ?_).neg
    refine ((((hF _).sub (hF _)).div ((hp _).sub (hp _)) ?_).log ?_).mul ((hF _).sub (hF _))
    · rw [hz,add_zero]
      exact (width_pos hw hb.mem i).ne'
    · simp only [Pi.div_apply,hz,add_zero]
      exact (hq s hb.mem i).ne'
  · have hF : Continuous (F f) := prim_cont hf.h1.dens.cont
    refine ContinuousOn.neg (continuousOn_finsetSum _ fun i _ => ?_)
    refine ContinuousOn.mul (ContinuousOn.log (ContinuousOn.div (Continuous.continuousOn
      (by fun_prop)) (Continuous.continuousOn (by fun_prop)) fun t ht => (width_pos hw ht i).ne')
      fun t ht => (hq t ht i).ne') (Continuous.continuousOn (by fun_prop))

/-- Uniqueness of the best cuts forces a jump of the log heights at every interior cut. -/
theorem log_coef_ne (hf : Density f) (hw : 0 < w) (hb : BestLogCuts f k w s)
    (hη : Room k w s η) {j : Fin (k+1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) :
    (likelihood f s).coef j ≠ 0 := by
  have hh := height_pos hf hw hb.mem
  have h := jump_ne (L := kl f) hw hb (fun t ht he => average_best_log hf hw ht hh (by
    have h2 := integral_step_mul hw.le ht (height f s) (g := fun _ => 1) intervalIntegrable_const
    have h3 := integral_step_mul hw.le hb.mem (height f s) (g := fun _ => 1)
      intervalIntegrable_const
    rw [he,h3] at h2
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h2
    refine Eq.trans h2.symm ((Finset.sum_congr rfl fun i _ => ?_).trans (mass_sum hf hw.le hb.mem))
    exact div_mul_cancel₀ _ (width_pos hw hb.mem i).ne')) hη h0 h1
  intro hc
  apply h
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr h0
  obtain ⟨i',hi'⟩ := Fin.exists_castSucc_eq.mpr h1
  have a (c : Fin k → ℝ) : jump c i.succ = c i - c i' := by
    unfold jump
    rw [Fin.cons_succ,← hi',Fin.snoc_castSucc]
  change jump _ _ = 0 at hc
  rw [a] at hc ⊢
  rw [Real.log_injOn_pos (hh i) (hh i') (sub_eq_zero.mp hc),sub_self]

end OracleCount.FactorFour
