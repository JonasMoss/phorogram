module
public import GridCounts.JumpWindowMean
import Mathlib.Tactic

/-! # No jump as a finite-window probability estimate

For oracle/notes/ratio-one-general.md §1, hypothesis (J). Fix a large
natural length R before shrinking the signed price and then the mesh.
The event involves only a finite Gaussian lattice and its two optimal
counts. Both counts use the same realization of the path.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


def WindowNoJump : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ in 𝓝[>] 0,
    lineLaw.real {p | ε*R*(1/u)^((1:ℝ)/5) < lineBinsGap ⌈R/u⌉₊ u h p} ≤ ε

theorem jump_window_length {R u : ℝ} (hR : 1 ≤ R) (hu : 0 < u) (hu' : u ≤ 1) :
    0 < ⌈R/u⌉₊ ∧ R ≤ (⌈R/u⌉₊:ℝ)*u ∧ (⌈R/u⌉₊:ℝ)*u ≤ 2*R := by
  have ht := div_pos (zero_lt_one.trans_le hR) hu
  refine ⟨Nat.ceil_pos.mpr ht,(div_le_iff₀ hu).mp (Nat.le_ceil _),?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one ht.le) hu
  rw [add_mul,div_mul_cancel₀ _ hu.ne',one_mul] at h
  exact h.le.trans (by linarith only [hu',hR])

theorem NoJump.window (hj : NoJump) : WindowNoJump := by
  obtain ⟨D,_,hm⟩ := lineBinsGap_mean
  intro ε hε
  have hcube : Tendsto (fun u : ℝ => u^3) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from tendsto_id).pow 3).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos hu _
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (D/(ε^2/2))]
    with R hR hD
  have hd := (div_le_iff₀' (by positivity : (0:ℝ) < ε^2/2)).mp hD
  filter_upwards [hj (ε^2/4) (by positivity),Ioo_mem_nhdsGT one_pos] with h hj hh
  have habs : |h| ≤ 1 := (abs_of_pos hh.1).le.trans hh.2.le
  filter_upwards [hcube.eventually hj,hm,Ioo_mem_nhdsGT one_pos] with u hj hm hu
  obtain ⟨hk,_,hku⟩ := jump_window_length hR hu.1 hu.2.le
  refine lineBinsGap_markov hk hu.1 hh.1 (zero_lt_one.trans_le hR) hε ?_
  have hmain := (abs_le.mp (hm h habs _ hk)).2
  have hs := (rpow_pos_of_pos (one_div_pos.mpr hu.1) ((1:ℝ)/5)).le
  have hbulk := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hj
    (mul_nonneg (Nat.cast_nonneg _) hu.1.le)).trans
      (mul_le_mul_of_nonneg_right hku (by positivity))) hs
  linarith only [hmain,hbulk,mul_le_mul_of_nonneg_right hd hs]

/-- To deduce (J), control on arbitrarily large windows suffices. -/
theorem noJump_of_window (hw : ∀ ε : ℝ, 0 < ε → ∃ᶠ R : ℝ in atTop,
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ in 𝓝[>] 0,
      lineLaw.real {p | ε*R*(1/u)^((1:ℝ)/5) < lineBinsGap ⌈R/u⌉₊ u h p} ≤ ε) : NoJump := by
  obtain ⟨D,_,hm⟩ := lineBinsGap_mean
  obtain ⟨C,_,hc⟩ := lineBinsGap_control
  intro ε hε
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ + √δ*C < ε/2 := by
    have ht : Continuous (fun δ : ℝ => δ + √δ*C) := by fun_prop
    exact (ht.continuousWithinAt.eventually (gt_mem_nhds (by simpa using half_pos hε)))
  obtain ⟨δ,hδ,hδ'⟩ := (hsmall.and self_mem_nhdsWithin).exists
  obtain ⟨R,hp,hR,hD⟩ := ((hw δ hδ').and_eventually ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (D/(ε/2))))).exists
  have hd := (div_le_iff₀' (half_pos hε)).mp hD
  have hr : Tendsto (fun θ : ℝ => θ^((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact rpow_pos_of_pos hθ _
  filter_upwards [hp,Ioo_mem_nhdsGT one_pos] with h hp hh
  have habs : |h| ≤ 1 := (abs_of_pos hh.1).le.trans hh.2.le
  filter_upwards [hr.eventually hp,hr.eventually hm,hr.eventually hc,
    hr.eventually (Ioo_mem_nhdsGT one_pos),self_mem_nhdsWithin] with θ hp hm hc hu hθ
  let u := θ^((1:ℝ)/3)
  have heq : u^3 = θ := by
    rw [show u = θ^((1:ℝ)/3) from rfl,← rpow_mul_natCast (show 0 < θ from hθ).le]
    norm_num
  obtain ⟨hk,hku,hku'⟩ := jump_window_length hR hu.1 hu.2.le
  have hmain := (abs_le.mp (hm h habs _ hk)).1
  simp only [show (θ^((1:ℝ)/3))^3 = θ from heq] at hmain
  have hb := hc h habs _ hR _ hk hku' δ hδ' hp
  have hs := rpow_pos_of_pos (one_div_pos.mpr hu.1) ((1:ℝ)/5)
  have hR' := zero_lt_one.trans_le hR
  have hden := hR'.trans_le hku
  apply le_of_mul_le_mul_left _ hden
  apply le_of_mul_le_mul_right _ hs
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ.le hR'.le) hs.le
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hku hε.le) hs.le
  linarith only [hmain,hb,ha,hl,mul_le_mul_of_nonneg_right hd hs.le]

theorem WindowNoJump.noJump (hw : WindowNoJump) : NoJump :=
  noJump_of_window fun ε hε => (hw ε hε).frequently

theorem noJump_iff_window : NoJump ↔ WindowNoJump :=
  ⟨NoJump.window,WindowNoJump.noJump⟩

end OracleCount.GridCone
