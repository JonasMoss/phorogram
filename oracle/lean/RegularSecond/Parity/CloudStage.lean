module

public import RegularSecond.Parity.CloudSequence

/-! # One stage of the parity example

A stage puts its mass into n⁸ identical bumps of width 1/n. Their left
endpoints are half-integers two units apart, so a unit translation
can see at most one bump. The same envelope bounds the density, its
derivative and the derivative's difference quotients. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity.Plan

variable (P : Plan)

def R (i : ℕ) := (P.n i : ℝ)^8
def width (i : ℕ) := 1 / (P.n i : ℝ)
def amp (i : ℕ) := P.p i * (P.n i : ℝ) / P.R i
def z (i j : ℕ) := P.R i + 2 * j + 1/2
def count (i : ℕ) := Finset.range (P.n i ^ 8)
def zone (i : ℕ) := Icc (P.R i - 1) (3 * P.R i)
def constant (i : ℕ) := 240 * (P.n i : ℝ)^3 / P.R i
def envelope (i : ℕ) := (P.zone i).indicator fun _ => P.constant i

def bump (i j : ℕ) (x : ℝ) := P.amp i * psi ((x - P.z i j) / P.width i)
def slope (i j : ℕ) (x : ℝ) :=
  P.amp i * (P.n i : ℝ) * psi' ((x - P.z i j) / P.width i)

def stage (i : ℕ) (x : ℝ) := ∑ j ∈ P.count i, P.bump i j x
def speed (i : ℕ) (x : ℝ) := ∑ j ∈ P.count i, P.slope i j x

theorem big_R (i : ℕ) : 1 ≤ P.R i := one_le_pow₀ (P.big i)
theorem R_pos (i : ℕ) : 0 < P.R i := zero_lt_one.trans_le (P.big_R i)
theorem width_pos (i : ℕ) : 0 < P.width i := one_div_pos.mpr (P.pos i)
theorem width_le (i : ℕ) : P.width i ≤ 1 := (div_le_one (P.pos i)).mpr (P.big i)
theorem amp_nonneg (i : ℕ) : 0 ≤ P.amp i :=
  div_nonneg (mul_nonneg (P.p_bounds i).1 (P.pos i).le) (P.R_pos i).le
theorem constant_nonneg (i : ℕ) : 0 ≤ P.constant i := div_nonneg (by positivity) (P.R_pos i).le
theorem env_nonneg (i : ℕ) (x : ℝ) : 0 ≤ P.envelope i x :=
  indicator_nonneg (fun _ _ => P.constant_nonneg i) x

theorem stage_nonneg (i : ℕ) (x : ℝ) : 0 ≤ P.stage i x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (P.amp_nonneg i) (psi_nonneg _)

theorem stage_deriv (i : ℕ) (x : ℝ) : HasDerivAt (P.stage i) (P.speed i x) x := by
  apply HasDerivAt.fun_sum
  intro j _
  have h : HasDerivAt (fun y => (y - P.z i j) / P.width i) (1 / P.width i) x :=
    ((hasDerivAt_id x).sub_const _).div_const _
  refine (((hasDerivAt_psi _).comp x h).const_mul (P.amp i)).congr_deriv ?_
  simp only [slope,width,one_div,inv_inv]
  ring

theorem stage_cont (i : ℕ) : Continuous (P.stage i) :=
  continuous_iff_continuousAt.mpr fun x => (P.stage_deriv i x).continuousAt

theorem speed_cont (i : ℕ) : Continuous (P.speed i) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_psi'.comp (by fun_prop))

theorem bump_int (i j : ℕ) : Integrable (P.bump i j) :=
  (Layout.integrable_rescale integrable_psi _ (P.width_pos i)).const_mul _

theorem stage_int (i : ℕ) : Integrable (P.stage i) :=
  integrable_finsetSum _ fun _ _ => P.bump_int _ _

theorem stage_mass (i : ℕ) : ∫ x, P.stage i x = P.p i := by
  have h (j : ℕ) : ∫ x, P.bump i j x = P.amp i * P.width i := by
    unfold bump
    rw [integral_const_mul,Layout.integral_rescale _ _ (P.width_pos i),integral_psi,mul_one]
  have hn := P.pos i
  unfold stage
  rw [integral_finsetSum _ (fun _ _ => P.bump_int _ _)]
  simp only [h,Finset.sum_const,count,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,amp,width,R]
  field_simp

theorem stage_support {x : ℝ} {i : ℕ} (hx : P.stage i x ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ |x - ((k:ℝ)+1/2)| ≤ P.width i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have ha : (x-P.z i j) / P.width i ∈ Ioo (0:ℝ) 1 := by
    by_contra h
    exact hj (by rw [bump,psi_eq_zero h,mul_zero])
  have h1 := (div_pos_iff_of_pos_right (P.width_pos i)).mp ha.1
  have h2 := (div_lt_one (P.width_pos i)).mp ha.2
  have hn : 1 ≤ P.n i := by exact_mod_cast P.big i
  refine ⟨P.n i ^ 8 + 2*j, by have := Nat.le_self_pow (by norm_num : (8:ℕ) ≠ 0) (P.n i); omega, ?_⟩
  push_cast
  change |x - P.z i j| ≤ _
  rw [abs_of_pos h1]
  exact h2.le

/-- A window that covers the bump and all its translates by up to one. -/
def region (i j : ℕ) := Ioo (P.z i j - 1) (P.z i j + 1)

theorem in_zone {x : ℝ} {i j : ℕ} (hj : j ∈ P.count i) (hx : x ∈ P.region i j) :
    x ∈ P.zone i := by
  have h : (j:ℝ) + 1 ≤ P.R i := by
    unfold R
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have h1 := hx.1
  have h2 := hx.2
  unfold z at h1 h2
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) j],by linarith⟩

theorem outside {x t : ℝ} {i j : ℕ} (h : x ∉ P.region i j) (ht : t ∈ Icc (0:ℝ) 1) :
    P.bump i j (x+t) = 0 ∧ P.slope i j (x+t) = 0 := by
  have h0 : (x+t-P.z i j) / P.width i ∉ Ioo (0:ℝ) 1 := by
    intro ha
    have h1 := (div_pos_iff_of_pos_right (P.width_pos i)).mp ha.1
    have h2 := (div_lt_one (P.width_pos i)).mp ha.2
    exact h ⟨by linarith [ht.2],by linarith [ht.1,P.width_le i]⟩
  rw [bump,slope,psi_eq_zero h0,psi'_eq_zero h0]
  simp

theorem single {x : ℝ} {i : ℕ} :
    ∃ j ∈ P.count i, ∀ t ∈ Icc (0:ℝ) 1,
      P.stage i (x+t) = P.bump i j (x+t) ∧ P.speed i (x+t) = P.slope i j (x+t) := by
  have h : ∃ j ∈ P.count i, ∀ k ∈ P.count i, k ≠ j → x ∉ P.region i k := by
    by_cases h0 : ∃ j ∈ P.count i, x ∈ P.region i j
    · obtain ⟨j,hj,hx⟩ := h0
      refine ⟨j,hj,fun k _ hk hy => ?_⟩
      simp only [region,mem_Ioo,z] at hx hy
      rcases lt_or_gt_of_ne hk with hlt | hlt
      · have : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have : (j:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
    · push Not at h0
      have hn : 0 < P.n i := by exact_mod_cast P.pos i
      exact ⟨0,Finset.mem_range.mpr (by positivity),fun k hk _ => h0 k hk⟩
  obtain ⟨j,hj,hn⟩ := h
  refine ⟨j,hj,fun t ht => ⟨?_,?_⟩⟩
  · exact Finset.sum_eq_single_of_mem j hj fun k hk hne => (P.outside (hn k hk hne) ht).1
  · exact Finset.sum_eq_single_of_mem j hj fun k hk hne => (P.outside (hn k hk hne) ht).2

theorem bounds (i : ℕ) (x t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |P.stage i x| ≤ P.envelope i x ∧ |P.speed i x| ≤ P.envelope i x ∧
      |P.speed i (x+t) - P.speed i x| ≤ P.envelope i x * t := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨j,hj,he⟩ := P.single (x := x) (i := i)
  have h0 := he 0 hz
  rw [add_zero] at h0
  rw [h0.1,h0.2,(he t ht).2]
  by_cases hx : x ∈ P.zone i
  · rw [envelope,indicator_of_mem hx]
    have hn := P.pos i
    have ha := P.amp_nonneg i
    have h1 : P.amp i * (P.n i : ℝ)^2 * 240 ≤ P.constant i := by
      rw [amp,constant]
      have hr := P.R_pos i
      field_simp
      nlinarith [(P.p_bounds i).2]
    have h2 : 1 ≤ (P.n i : ℝ)^2 := one_le_pow₀ (P.big _)
    have h3 : (P.n i:ℝ) ≤ (P.n i : ℝ)^2 := by nlinarith [P.big i]
    rw [bump,slope,slope,← mul_sub]
    simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hn.le,abs_of_nonneg (psi_nonneg _)]
    refine ⟨?_,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left (psi_le _) ha).trans (by nlinarith [mul_le_mul_of_nonneg_left h2 ha])
    · exact (mul_le_mul_of_nonneg_left (abs_psi'_le _) (mul_nonneg ha hn.le)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left h3 ha])
    · refine (mul_le_mul_of_nonneg_left (psi'_lip _ _) (mul_nonneg ha hn.le)).trans ?_
      rw [← sub_div,show x+t-P.z i j-(x-P.z i j) = t by ring,abs_of_nonneg
        (div_nonneg ht.1 (P.width_pos i).le), width,one_div,div_inv_eq_mul]
      have h4 := mul_le_mul_of_nonneg_right h1 ht.1
      nlinarith [mul_nonneg ha (mul_nonneg (sq_nonneg (P.n i:ℝ)) ht.1)]
  · have h : x ∉ P.region i j := fun h => hx (P.in_zone hj h)
    have h1 := P.outside h hz
    rw [add_zero] at h1
    simp [h1.1,h1.2,(P.outside h ht).2,envelope,hx]

theorem env_int (i : ℕ) : Integrable (P.envelope i) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)

theorem vol_le (i : ℕ) : volume.real (P.zone i) ≤ 3 * P.R i := by
  rw [zone,volume_real_Icc]
  have h := P.big_R i
  exact max_le (by linarith) (by linarith)

theorem env_L1 (i : ℕ) : ∫ x, P.envelope i x ≤ 720 * (P.n i:ℝ)^3 := by
  rw [envelope,integral_indicator (show MeasurableSet (P.zone i) from measurableSet_Icc),
    setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (P.vol_le i) (P.constant_nonneg i)).trans_eq ?_
  have h := P.R_pos i
  rw [constant]
  field_simp
  ring

theorem env_sq (i : ℕ) : (fun x => P.envelope i x ^ 2) =
    (P.zone i).indicator (fun _ => P.constant i ^ 2) := by
  ext x
  by_cases h : x ∈ P.zone i <;> simp [envelope,h]

theorem env_sq_int (i : ℕ) : Integrable fun x => P.envelope i x ^ 2 := by
  rw [P.env_sq i]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

theorem env_L2 : Summable fun i => ∫ x, P.envelope i x ^ 2 := by
  refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_)
    (((summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective P.mono.injective).mul_left
      (3 * (240:ℝ)^2))
  rw [P.env_sq i,integral_indicator (show MeasurableSet (P.zone i) from measurableSet_Icc),
    setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (P.vol_le i) (sq_nonneg _)).trans_eq ?_
  have h := P.pos i
  simp only [Function.comp,constant,R]
  field_simp

end OracleCount.RegularSecond.Parity.Plan
