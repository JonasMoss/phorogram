module
public import Penalised.BlockBridge
import Mathlib.Tactic

/-! The probability time change normalised by the block average preserves
both endpoints and converges uniformly to the identity on positive patches. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {f : ℝ → ℝ} {J : ℕ} {x w a t ε : ℝ}

def clockTime (f : ℝ → ℝ) (x w F t : ℝ) : ℝ :=
  (prim (ext f) (x+w*t) - prim (ext f) x)/(w*F)

theorem clockTime_zero (f : ℝ → ℝ) (x w F : ℝ) : clockTime f x w F 0 = 0 := by
  simp [clockTime]

theorem block_mass_eq_average (hf : H1Density f) (hJ : 0 < J) (hw : 0 < w)
    (hx : 0 ≤ x) (hr : x+w*J ≤ 1) :
    prim (ext f) (x+w*J) - prim (ext f) x = w*J*cellAverage f x (x+w*J) := by
  rw [prim_sub hf.dens.cont,cellAverage,add_sub_cancel_left,mul_div_cancel₀ _ (by positivity)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (le_add_of_nonneg_right (by positivity))] at hy
  exact ext_eq (Icc_subset_Icc hx hr hy)

theorem clockTime_end (hf : H1Density f) (hJ : 0 < J) (hw : 0 < w)
    (hx : 0 ≤ x) (hr : x+w*J ≤ 1) (hF : 0 < cellAverage f x (x+w*J)) :
    clockTime f x w (cellAverage f x (x+w*J)) J = J := by
  rw [clockTime,block_mass_eq_average hf hJ hw hx hr]
  field_simp

theorem clockTime_mem (hf : H1Density f) (hJ : 0 < J) (hw : 0 < w)
    (hx : 0 ≤ x) (hr : x+w*J ≤ 1) (hF : 0 < cellAverage f x (x+w*J))
    (ht : t ∈ Icc (0:ℝ) J) :
    clockTime f x w (cellAverage f x (x+w*J)) t ∈ Icc (0:ℝ) J := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (hf.dens.mono
      (le_add_of_nonneg_right (mul_nonneg hw.le ht.1)))) (by positivity)
  · refine le_trans ?_ (clockTime_end hf hJ hw hx hr hF).le
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (hf.dens.mono (by have := ht.2; gcongr)) _) (by positivity)

theorem cellAverage_uniform (hf : H1Density f) (hJ : 0 < J) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ x : ℝ, 0 ≤ x → x+w*J ≤ 1 →
      ∀ z ∈ Icc x (x+w*J), |ext f z - cellAverage f x (x+w*J)| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : 0 < δ/(J:ℝ)))] with w hw hw'
  change 0 < w at hw
  have hδ' := (lt_div_iff₀ (by positivity : 0 < (J:ℝ))).mp hw'
  intro x hx hr z hz
  have hs := Icc_subset_Icc hx hr
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := x+w*J) (f := fun y => ext f z - ext f y) (C := ε) (by
      intro y hy
      rw [uIoc_of_le (le_add_of_nonneg_right (by positivity))] at hy
      rw [← dist_eq_norm]
      exact (h _ (hs hz) _ (hs (Ioc_subset_Icc_self hy)) (by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [hz.1,hz.2,hy.1,hy.2])).le)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.dens.cont.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,← prim_sub hf.dens.cont,
    block_mass_eq_average hf hJ hw hx hr,add_sub_cancel_left,← mul_sub,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : 0 < w*(J:ℝ)),mul_comm ε] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

theorem clockTime_uniform (hf : H1Density f) (hJ : 0 < J) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ x : ℝ, 0 ≤ x → x+w*J ≤ 1 → a ≤ cellAverage f x (x+w*J) →
      ∀ t ∈ Icc (0:ℝ) J, |clockTime f x w (cellAverage f x (x+w*J)) t - t| ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,cellAverage_uniform hf hJ
    (by positivity : 0 < ε*a/J)] with w hw hu
  change 0 < w at hw
  intro x hx hr hF t ht
  let F := cellAverage f x (x+w*J)
  have ht₀ := ht.1
  have ht₁ : x+w*t ≤ x+w*J := by have := ht.2; gcongr
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := x+w*t) (f := fun y => ext f y - F) (C := ε*a/J) (by
      intro y hy
      rw [uIoc_of_le (le_add_of_nonneg_right (by positivity))] at hy
      rw [Real.norm_eq_abs]
      exact hu _ hx hr _ ⟨hy.1.le,hy.2.trans ht₁⟩)
  rw [intervalIntegral.integral_sub (hf.dens.cont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,← prim_sub hf.dens.cont,add_sub_cancel_left,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ w*t)] at hb
  have hp : 0 < w*F := mul_pos hw (ha.trans_le hF)
  rw [clockTime,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine le_trans (le_trans (le_of_eq ?_) hb) ?_
  · unfold F; congr 2; ring
  calc
    _ ≤ ε*a/J * (w*J) := by have := ht.2; gcongr
    _ = ε*(w*a) := by field_simp
    _ ≤ _ := by gcongr

theorem clockAverage_uniform (hf : H1Density f) (hJ : 0 < J) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ x : ℝ, 0 ≤ x → x+w*J ≤ 1 → a ≤ f x →
      a/2 ≤ cellAverage f x (x+w*J) ∧ |√(cellAverage f x (x+w*J) / f x) - 1| ≤ ε := by
  filter_upwards [self_mem_nhdsWithin, cellAverage_uniform hf hJ
    (by positivity : 0 < min (a/2) (ε*a))] with w hw hu
  change 0 < w at hw
  intro x hx hr hx'
  have hl : x ≤ x+w*J := le_add_of_nonneg_right (by positivity)
  have h := hu x hx hr x ⟨le_rfl,hl⟩
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hx,hl.trans hr⟩),abs_sub_comm] at h
  let F := cellAverage f x (x+w*J)
  have hF : a/2 ≤ F := by
    have := (abs_le.mp (le_trans h (min_le_left _ _))).1
    unfold F
    linarith
  refine ⟨hF,?_⟩
  have hpos := ha.trans_le hx'
  have hp : 0 ≤ F/f x := div_nonneg (le_trans (by positivity) hF) hpos.le
  calc
    _ ≤ |√(F/f x) - 1| * |√(F/f x) + 1| := by
      exact le_mul_of_one_le_right (abs_nonneg _) ((by simp [Real.sqrt_nonneg] :
        1 ≤ √(F/f x) + 1).trans (le_abs_self _))
    _ = |F/f x - 1| := by rw [← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt hp,one_pow]
    _ ≤ ε := by
      rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
      exact (h.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hx' hε.le)

end OracleCount.Penalised
