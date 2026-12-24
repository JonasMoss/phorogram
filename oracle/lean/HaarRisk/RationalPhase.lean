module
public import HaarRisk.RecursiveModel
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic

/-! A single asymmetric rational cut makes the log group dense.
This includes a fixed Kakutani orientation and adaptive alternatives. -/
open Set Real Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
variable {S : Finset ℝ}

private theorem cyclic_power {a b t : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (hb' : b < 1) (h₁ : -log a ∈ AddSubgroup.zmultiples t)
    (h₂ : -log b ∈ AddSubgroup.zmultiples t) :
    ∃ k l : ℕ, k ≠ 0 ∧ l ≠ 0 ∧ a^k = b^l := by
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h₁
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h₂
  rw [zsmul_eq_mul] at hm hn
  have hla := log_neg ha ha'
  have hlb := log_neg hb hb'
  have hma : m ≠ 0 := by intro h; rw [h,Int.cast_zero,zero_mul] at hm; linarith
  have hnb : n ≠ 0 := by intro h; rw [h,Int.cast_zero,zero_mul] at hn; linarith
  refine ⟨n.natAbs,m.natAbs,by omega,by omega,log_injOn_pos (by exact pow_pos ha _)
    (by exact pow_pos hb _) ?_⟩
  have hm' := congrArg abs hm
  have hn' := congrArg abs hn
  rw [abs_mul,abs_of_pos (neg_pos.mpr hla)] at hm'
  rw [abs_mul,abs_of_pos (neg_pos.mpr hlb)] at hn'
  rw [log_pow,log_pow,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
  linarith only [congrArg (fun x : ℝ => |(n:ℝ)| * x) hm',
    congrArg (fun x : ℝ => |(m:ℝ)| * x) hn']

theorem rational_dense {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hc : Nat.Coprime i j) (hne : i ≠ j) (h : (i:ℝ)/(i+j:ℝ) ∈ S) :
    Dense (AddSubgroup.closure (logSteps S) : Set ℝ) := by
  let H := AddSubgroup.closure (logSteps S)
  rcases H.dense_or_isCyclic with hd|hd
  · exact hd
  obtain ⟨t,ht⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp hd
  have e : 1-(i:ℝ)/(i+j:ℝ) = (j:ℝ)/(i+j:ℝ) := by field_simp; ring
  have ha : -log ((i:ℝ)/(i+j:ℝ)) ∈ AddSubgroup.zmultiples t := by
    rw [ht]; exact AddSubgroup.subset_closure ⟨_,h,Or.inl rfl⟩
  have hb : -log ((j:ℝ)/(i+j:ℝ)) ∈ AddSubgroup.zmultiples t := by
    rw [ht,← e]; exact AddSubgroup.subset_closure ⟨_,h,Or.inr rfl⟩
  obtain ⟨k,l,hk,hl,hkl⟩ := cyclic_power (by positivity)
    ((div_lt_one (by positivity)).mpr (by simp [hj])) (by positivity)
    ((div_lt_one (by positivity)).mpr (by simp [hi])) ha hb
  rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity)] at hkl
  have he : i^k*(i+j)^l = j^l*(i+j)^k := by exact_mod_cast hkl
  have hi' : i = 1 := by
    apply ((hc.pow_right l).mul_right ((Nat.coprime_self_add_right.mpr hc).pow_right k)).eq_one_of_dvd
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hk) _
  have hj' : j = 1 := by
    apply ((hc.symm.pow_right k).mul_right ((Nat.coprime_add_self_right.mpr hc.symm).pow_right l)).eq_one_of_dvd
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hl) _
  exact (hne (hi'.trans hj'.symm)).elim

theorem SplitField.pair_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : SplitField μ S) (h : (2/5:ℝ) ∈ S) :
    ∃ L : ℝ, Tendsto F.risk atTop (𝓝 L) := by
  apply F.dense_limit ⟨_,h⟩
  apply rational_dense (i := 2) (j := 3) (by decide) (by decide) (by decide) (by decide)
  norm_num
  exact h

end OracleCount.HaarRisk
