module

public import Information.Grid

@[expose] public section

/-! Attainability at a fixed menu rate and the large-rate limit of the critical
grid profile. The diagonal argument needs no monotonicity in grid resolution. -/
open MeasureTheory Filter
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk GridGeneral
noncomputable section

def criticalRisk (f : ℝ → ℝ) (l : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1/l)

/-- Round the number of cells down so even the conservative code length
(G+1) log 2 meets the exact rate constraint eventually. -/
private theorem critical_layout {l : ℝ} (hl : 0 < l) :
    ∃ G : ℕ → ℕ, (∀ n, 0 < G n) ∧
      (∀ᶠ n in atTop, (G n:ℝ)+1 ≤ l * (n:ℝ)^(1/3:ℝ)) ∧
      Tendsto (fun n => (G n : ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) := by
  let m := fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)
  have hm : Tendsto m atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  let G := fun n => ⌈l*m n - 3⌉₊ + 1
  have hb : ∀ᶠ n in atTop, (G n:ℝ)+1 ≤ l*m n := by
    filter_upwards [(hm.const_mul_atTop hl).eventually_ge_atTop 3] with n hn
    simp only [G,Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (sub_nonneg.mpr hn)]
  refine ⟨G, fun n => Nat.succ_pos _, hb, ?_⟩
  have hlim := tendsto_const_nhds (x := l) |>.sub (hm.const_div_atTop 2)
  rw [sub_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    refine (le_div_iff₀ hn).mpr ?_
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    simp only [G, Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil (l*m n - 3)]
  · filter_upwards [hm.eventually_gt_atTop 0,hb] with n hn hb'
    exact (div_le_iff₀ hn).mpr (by linarith)

/-- At fixed resolution ratio l the exact rate l log 2 nats suffices. -/
theorem critical_budget_exact {f : ℝ → ℝ} (hf : H1Density f) {l : ℝ}
    (hl : 0 < l) :
    ∃ G : ℕ → ℕ, (∀ n, 0 < G n) ∧
      (∀ᶠ n in atTop, Real.log (gridPartitions (G n)).card ≤ (n:ℝ)^(1/3:ℝ) * (l * Real.log 2)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n)
        atTop (𝓝 (criticalRisk f l)) := by
  obtain ⟨G,hG,hb,hlim⟩ := critical_layout hl
  refine ⟨G,hG,?_,grid_critical_risk hf hl hlim⟩
  filter_upwards [hb] with n hn
  rw [← mul_assoc,mul_comm _ l]
  exact (grid_log _ (hG n)).trans (mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by norm_num)))

/-- The fixed grid ratio l fits eventually into any menu budget greater than
l log 2 nats per rescaled unit, achieving the exact critical risk. -/
theorem critical_budget {f : ℝ → ℝ} (hf : H1Density f) {l r : ℝ}
    (hl : 0 < l) (hr : l * Real.log 2 < r) :
    ∃ G : ℕ → ℕ, (∀ n, 0 < G n) ∧
      (∀ᶠ n in atTop, Real.log (gridPartitions (G n)).card ≤ (n:ℝ)^(1/3:ℝ) * r) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n)
        atTop (𝓝 (criticalRisk f l)) := by
  obtain ⟨G,hG,hb,hlim⟩ := critical_budget_exact hf hl
  refine ⟨G,hG,?_,hlim⟩
  filter_upwards [hb] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_left hr.le (by positivity))

/-- Uniformity in the fine-grid limit follows by choosing a bad resolution
at every n if arbitrarily large critical ratios still miss the limiting cost. -/
theorem critical_tendsto {f : ℝ → ℝ} (hf : H1Density f) :
    Tendsto (criticalRisk f) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  classical
  let C := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  let risk := fun (n k : ℕ) => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X k ∂sampleLaw f n
  let ratio := fun (n k : ℕ) => (k:ℝ) / (n:ℝ)^(1/3:ℝ)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  let bad := fun (n j : ℕ) => ∃ k : ℕ, (j:ℝ) ≤ ratio n k ∧ ε/2 ≤ dist (risk n k) C
  have hb (j : ℕ) : ∀ᶠ n in atTop, bad n j := by
    obtain ⟨l,hl,hd⟩ := h ((j:ℝ)+1)
    have hj : (j:ℝ) < l := by linarith
    have hl' : 0 < l := lt_of_le_of_lt (Nat.cast_nonneg j) hj
    obtain ⟨G,-,-,hG⟩ := critical_layout hl'
    have hR : Tendsto (fun n => risk n (G n)) atTop (𝓝 (criticalRisk f l)) :=
      grid_critical_risk hf hl' hG
    filter_upwards [hG.eventually_const_lt hj,
      (Metric.tendsto_nhds.mp hR (ε/2) (half_pos hε))] with n h1 h2
    refine ⟨G n,h1.le,?_⟩
    change ε ≤ dist (criticalRisk f l) C at hd
    linarith [dist_triangle_left (criticalRisk f l) C (risk n (G n))]
  let j := fun n => Nat.findGreatest (bad n) n
  have hdiag (k : ℕ) : ∀ᶠ n in atTop, (k ≤ j n ∧ bad n (j n)) := by
    filter_upwards [eventually_ge_atTop k,hb k] with n hn hnk
    exact ⟨Nat.le_findGreatest hn hnk,Nat.findGreatest_spec hn hnk⟩
  let G := fun n => if h : bad n (j n) then Classical.choose h else 0
  have hG (k : ℕ) : ∀ᶠ n in atTop,
      (k:ℝ) ≤ ratio n (G n) ∧ ε/2 ≤ dist (risk n (G n)) C := by
    filter_upwards [hdiag k] with n hn
    unfold G
    rw [dite_eq_left hn.2]
    obtain ⟨h1,h2⟩ := Classical.choose_spec hn.2
    exact ⟨(Nat.cast_le.mpr hn.1).trans h1,h2⟩
  have ht : Tendsto (fun n => ratio n (G n)) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt a
    filter_upwards [hG k] with n hn
    exact hk.le.trans hn.1
  have hC : Tendsto (fun n => risk n (G n)) atTop (𝓝 C) := grid_sharp_risk hf ht
  obtain ⟨n,hn,hlt⟩ := ((hG 0).and (Metric.tendsto_nhds.mp hC (ε/2) (half_pos hε))).exists
  exact hn.2.not_gt hlt

end
end OracleCount.Information
