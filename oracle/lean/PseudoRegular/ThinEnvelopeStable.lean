module

public import PseudoRegular.ThinEnvelope
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}

theorem StableZeros.thinLocal_lower (h : StableZeros X) (hN : 0 < N)
    {b : ℝ} (hb : b < thinLocal r N X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Path, ‖v‖ ≤ δ → b < thinLocal r N (X-v) := by
  let c := (√N)⁻¹ * N^3
  have hp : 0 < c := by unfold c; positivity
  have h1 : b/c < thinCost r (1/N^3) (pathZerosK X) := by
    rw [div_lt_iff₀ hp, mul_comm]
    simpa only [c,mul_assoc,thinLocal,coe_pathZerosK] using hb
  have ht : Tendsto (fun v : Path => pathZerosK (X-v)) (𝓝 0) (𝓝 (pathZerosK X)) :=
    h.cont.tendsto.comp (f := fun v => X-v)
      (by simpa using (tendsto_const_nhds (x := X)).sub (show Tendsto id (𝓝 (0:Path)) (𝓝 0) from tendsto_id))
  have he := ht.eventually (thinCost_lowerSemicontinuous r (by positivity) _ (b/c) h1)
  obtain ⟨δ,hδ,hm⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨δ,hδ,fun v hv => ?_⟩
  have hu := (div_lt_iff₀ hp).mp (hm (show v ∈ Metric.closedBall (0:Path) δ by
    simpa using hv))
  rw [mul_comm] at hu
  simpa only [c,mul_assoc,thinLocal,coe_pathZerosK] using hu

theorem StableZeros.thinLocal_bin_upper (h : StableZeros X) (hN : 0 < N)
    {b : ℝ} (hb : thinLocal false N X < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Path, ‖v‖ ≤ δ → thinLocal false N (X-v) < b := by
  have hc := thinCost_bin_continuousAt (K := pathZerosK X)
    (show 0 ≤ 1/N^3 by positivity) (Or.inr h.many)
  have hl : ContinuousAt (thinLocal false N) X :=
    continuousAt_const.mul (continuousAt_const.mul (hc.comp h.cont))
  have hm : Tendsto (fun v : Path => X-v) (𝓝 0) (𝓝 X) := by
    simpa using (tendsto_const_nhds (x := X)).sub
      (show Tendsto id (𝓝 (0:Path)) (𝓝 0) from tendsto_id)
  obtain ⟨δ,hδ,hm⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hl.tendsto.comp hm).eventually_lt_const hb)
  exact ⟨δ,hδ,fun v hv => hm (show v ∈ Metric.closedBall (0:Path) δ by simpa using hv)⟩

theorem StableZeros.thinLocal_run_upper (h : StableZeros X) (hN : 0 < N)
    {b : ℝ} (hb : thinLocal true N X < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Path, smallShift δ v → thinLocal true N (X-v) < b := by
  by_contra! hn
  choose v hv he using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have ht : TendsSmall v atTop := by
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with n hn
    exact ⟨fun t => ((hv n).1 t).trans hn.le,fun a b =>
      ((hv n).2 a b).trans (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _))⟩
  have hu := ((h.cost_limit true ht (show 0 < 1/N^3 by positivity)).const_mul
    (N^3)).const_mul ((√N)⁻¹)
  exact hb.not_ge (ge_of_tendsto' hu he)

theorem StableZeros.thinLocal_upper (h : StableZeros X) (hN : 0 < N)
    {b : ℝ} (hb : thinLocal r N X < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Path, thinAdmit r true δ v → thinLocal r N (X-v) < b := by
  cases r
  · exact h.thinLocal_bin_upper hN hb
  exact h.thinLocal_run_upper hN hb

theorem thinAdmit.add_const (hv : thinAdmit r upper η v) (hy : η+|x| ≤ δ) :
    thinAdmit r upper δ (v + ContinuousMap.const I x) := by
  have hn : ‖v + ContinuousMap.const I x‖ ≤ δ := by
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add hv.norm_le ((ContinuousMap.norm_le _ (abs_nonneg x)).mpr
      (fun _ => (Real.norm_eq_abs x).le))).trans hy
  unfold thinAdmit at hv ⊢
  split at hv <;> rename_i hs <;> simp only [hs,ite_true]
  · refine ⟨fun t => ?_,fun a b => ?_⟩
    · rw [← Real.norm_eq_abs]
      exact ((v + ContinuousMap.const I x).norm_coe_le_norm t).trans hn
    simp only [add_apply, ContinuousMap.const_apply, add_sub_add_right_eq_sub]
    exact (hv.2 a b).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hy) (abs_nonneg _))
  exact hn

theorem thinEnv_balance (hN : 0 < N) (hη : 0 ≤ η) {y : ℝ} (hy : η+|x-y| ≤ δ)
    {δ' : ℝ} (hy' : η+|x-y| ≤ δ') {a b : ℝ} (hl : ∀ v : Path, ‖v‖ ≤ δ → a < thinLocal r N (ContinuousMap.const I x + X - v))
    (hu : ∀ v : Path, thinAdmit r true δ' v →
      thinLocal r N (ContinuousMap.const I x + X - v) < b) :
    a ≤ thinEnv r upper N η (ContinuousMap.const I y + X) ∧
    thinEnv r upper N η (ContinuousMap.const I y + X) ≤ b := by
  have he (v : Path) : ContinuousMap.const I y + X - v =
      ContinuousMap.const I x + X - (v + ContinuousMap.const I (x-y)) := by
    ext t
    simp only [sub_apply,add_apply,ContinuousMap.const_apply]
    ring
  have hz := (thinAdmit_zero r true hη).add_const hy
  have he0 := he 0
  rw [sub_zero] at he0
  have hz' := (thinAdmit_zero r true hη).add_const hy'
  constructor
  · refine le_thinEnv hN hη ?_ (fun _ v hv => ?_)
    · rw [he0]
      exact (hl _ hz.norm_le).le
    rw [he]
    exact (hl _ (hv.add_const hy).norm_le).le
  refine thinEnv_le hN hη ?_ (fun he' v hv => ?_)
  · rw [he0]
    exact (hu _ hz').le
  rw [he]
  subst upper
  exact (hu _ (hv.add_const hy')).le

variable {α : Type*} {l : Filter α} {u y : α → ℝ}

theorem StableZeros.thinEnv_limit (r upper : Bool)
    (h : StableZeros (ContinuousMap.const I x + X)) (hN : 0 < N)
    (hu : Tendsto u l (𝓝 0)) (hp : ∀ᶠ i in l, 0 ≤ u i) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => thinEnv r upper N (u i) (ContinuousMap.const I (y i) + X)) l
      (𝓝 (thinLocal r N (ContinuousMap.const I x + X))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let w := thinLocal r N (ContinuousMap.const I x + X)
  obtain ⟨δ,hδ,hl⟩ := h.thinLocal_lower hN (show w-ε/2 < w from sub_lt_self _ (half_pos he))
  obtain ⟨δ',hδ',hr⟩ := h.thinLocal_upper hN
    (show w < w+ε/2 from lt_add_of_pos_right _ (half_pos he))
  have ht : Tendsto (fun i => u i + |x-y i|) l (𝓝 0) := by
    simpa using hu.add (hy.const_sub x).abs
  filter_upwards [hp,ht.eventually_lt_const hδ,ht.eventually_lt_const hδ'] with i hi h1 h2
  obtain ⟨ha,hb⟩ := thinEnv_balance (upper := upper) hN hi h1.le h2.le hl hr
  rw [Real.dist_eq, abs_lt]
  unfold w at *
  constructor <;> linarith

@[simp] theorem thinEnv_zero (r upper : Bool) (hN : 0 < N) (X : Path) :
    thinEnv r upper N 0 X = thinLocal r N X := by
  have hz (v : Path) (hv : thinAdmit r upper 0 v) : v = 0 := norm_le_zero_iff.mp hv.norm_le
  exact le_antisymm (thinEnv_le hN le_rfl le_rfl (fun _ v hv => by rw [hz v hv, sub_zero]))
    (le_thinEnv hN le_rfl le_rfl (fun _ v hv => by rw [hz v hv, sub_zero]))

end OracleCount.PseudoRegular
