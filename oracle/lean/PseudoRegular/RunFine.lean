module

public import PseudoRegular.RunLimit
public import PseudoRegular.RunBoundary
import Mathlib.Tactic

/-! The fine-grid estimate also holds on both coordinate axes. -/
open Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk
variable {s a b : ℝ}

theorem runRisk_upper (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 0 < L ∧ ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      runRisk s a b δ m ≤ ((b*a)^(2/3:ℝ) * priceU (s/b) + ε) * (m*δ) := by
  rw [mul_comm b a]
  by_cases h : a*b = 0
  · rw [h,Real.zero_rpow (by norm_num),zero_mul,zero_add]
    exact runRisk_boundary hs hb h hε
  have hb' := hb.lt_of_ne' (right_ne_zero_of_mul h)
  obtain ⟨u,hu,h1,h2⟩ := exists_scale (ha.lt_of_ne' (left_ne_zero_of_mul h)) hb'
  obtain ⟨D,L,hD,hL,hN⟩ := runRisk_near (div_nonneg hs hb)
    (show 0 < ε/(b*u) by positivity)
  refine ⟨D/u,L/u,by positivity,by positivity,fun δ m hδ hD' hL' => ?_⟩
  have h3 : u*δ ≤ D := by rw [mul_comm]; exact (le_div_iff₀ hu).mp hD'
  have h4 : L ≤ m*(u*δ) := by rw [mul_comm u,← mul_assoc]; exact (div_le_iff₀ hu).mp hL'
  rw [runRisk_scale hb' h1,← h2]
  refine (mul_le_mul_of_nonneg_left (hN _ m (mul_pos hu hδ) h3 h4) hb).trans_eq ?_
  field_simp

theorem runRisk_tendsto {ι : Type*} {l : Filter ι} {δ : ι → ℝ} {m : ι → ℕ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : ∀ᶠ i in l, 0 < δ i)
    (hf : Tendsto δ l (𝓝 0)) (hl : Tendsto (fun i => (m i : ℝ)*δ i) l atTop) :
    Tendsto (fun i => runRisk s a b (δ i) (m i) / (m i * δ i)) l
      (𝓝 ((b*a)^(2/3:ℝ) * priceU (s/b))) := by
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [hp,hl.eventually (eventually_gt_atTop 0)] with i hi h
    have hm : 0 < m i := Nat.pos_of_ne_zero fun e => by simp [e] at h
    exact hy.trans_le ((le_div_iff₀ h).mpr (runRisk_ge hs ha hb hi hm))
  · obtain ⟨z,hz,hzy⟩ := exists_between hy
    obtain ⟨D,L,hD,_,hN⟩ := runRisk_upper hs ha hb (sub_pos.mpr hz)
    filter_upwards [hp,hf.eventually_le_const hD,hl.eventually_ge_atTop L,
      hl.eventually (eventually_gt_atTop 0)] with i hi hd hl' h
    refine lt_of_le_of_lt ((div_le_iff₀ h).mpr ?_) hzy
    simpa only [add_sub_cancel] using hN _ _ hi hd hl'

end OracleCount.PseudoRegular
