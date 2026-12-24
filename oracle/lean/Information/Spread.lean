module

public import Information.Grid
public import Information.Classical
public import GridGeneral.BestStrict

@[expose] public section

/-! Spread local adaptation over a small fraction of blocks. -/
open Filter MeasureTheory
open scoped Topology
namespace OracleCount.Information
open SharpRisk GridGeneral GeneralPilot
noncomputable section

theorem constant_gap : sharpC < classicalK := by
  let t := (6:ℝ) ^ (1/3:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t^3 = 6 := by
    unfold t; rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  refine (sharpC_lt_phi (one_div_pos.mpr ht)).trans_le ((phi_le (one_div_pos.mpr ht)).trans ?_)
  change 1/t+1/(12*(1/t)^2) ≤ 3/(2*t)
  field_simp
  nlinarith

/-- Some residue class of blocks realizes at least the average saving. -/
theorem spread {N d : ℕ} (hd : 0 < d) (A B : ℕ → ℝ) :
    ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)/d+1 ∧
      (∑ j ∈ Finset.range N, if j ∈ S then A j else B j) ≤
        ((∑ j ∈ Finset.range N, A j) - ∑ j ∈ Finset.range N, B j)/d +
        ∑ j ∈ Finset.range N, B j := by
  let C := fun i => ∑ j ∈ Finset.range N, if j%d=i then A j - B j else (0:ℝ)
  have hsum : ∑ i ∈ Finset.range d, C i =
      (∑ j ∈ Finset.range N, A j) - ∑ j ∈ Finset.range N, B j := by
    unfold C
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [Nat.mod_lt j hd]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.range d) C
    (Finset.nonempty_range_iff.mpr hd.ne')
  have hmin : C i ≤ (∑ i ∈ Finset.range d, C i)/(d:ℝ) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    simpa using (Finset.sum_le_sum hi)
  let S := (Finset.range N).filter fun j => j%d=i
  refine ⟨S,?_,?_⟩
  · have hcard : S.card ≤ (Finset.range (N/d+1)).card := by
      apply Finset.card_le_card_of_injOn (fun j => j/d)
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le))
      · intro j hj k hk hjk
        have hj' := (Finset.mem_filter.mp hj).2
        have hk' := (Finset.mem_filter.mp hk).2
        change j/d=k/d at hjk
        have := Nat.mod_add_div j d
        rw [hj',hjk,← hk',Nat.mod_add_div] at this
        exact this.symm
    rw [Finset.card_range] at hcard
    have hz : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ (by positivity)).mpr
      (by exact_mod_cast Nat.div_mul_le_self N d)
    exact (Nat.cast_le (α := ℝ) |>.mpr hcard).trans (by push_cast; linarith)
  · rw [hsum] at hmin
    refine le_trans (le_of_eq ?_) (add_le_add_left hmin _)
    unfold C
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [S, Finset.mem_filter, hj, true_and]
    split <;> ring

/-- For fixed adaptive resolution k choose the thinning factor d independently of T. -/
theorem spread_budget {k d T : ℕ} {r : ℝ} (hT : 0 < T) (hd : 0 < d)
    (h : ((k:ℝ)+1)/d < r) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ (blocks T n:ℝ)/d+1 →
      ∀ z : ℕ, 0 < z → z ≤ (2^(T*k+1))^s →
        Real.log z ≤ (n:ℝ)^(1/3:ℝ)*r := by
  have hT' : 0 < (T:ℝ) := by positivity
  have ht := (((blocks_ratio T).div_const (d:ℝ)).add (cbrt_tendsto.const_div_atTop 1)).mul_const
    ((T:ℝ)*k+1)
  have hl : (1/(T:ℝ)/d+0)*(T*k+1:ℝ) < r := by
    refine lt_of_le_of_lt ?_ h
    have h1 : 1 ≤ (T:ℝ) := by exact_mod_cast hT
    field_simp
    linarith
  filter_upwards [ht.eventually_lt_const hl, eventually_gt_atTop 0] with n hn hn0
  intro s hs z hz hzs
  have he := Real.log_le_log (show 0 < (z:ℝ) by positivity)
    (show (z:ℝ) ≤ ((2:ℝ)^(T*k+1))^s by exact_mod_cast hzs)
  rw [Real.log_pow, Real.log_pow] at he
  push_cast at he
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine he.trans (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) hlog) (Nat.cast_nonneg s)) ?_)
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [mul_comm _ r, ← div_le_iff₀ (by positivity)]
  convert hn.le using 1
  field_simp
end
end OracleCount.Information
