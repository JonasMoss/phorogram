module
public import Penalised.FastAttainedCanonical
import Mathlib.Tactic

/-! Fill unused sample sizes without changing any scale along the specified rows. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedPadding
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}


theorem merge (hN : StrictMono N) {P : ℕ → Prop}
    (hi : ∀ᶠ i in atTop, P (N i)) (ho : ∀ᶠ n in atTop, n ∉ range N → P n) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨i,hi⟩ := eventually_atTop.1 hi
  filter_upwards [ho,eventually_ge_atTop (N i)] with n ho hn
  by_cases a : n ∈ range N
  · obtain ⟨j,rfl⟩ := a
    exact hi j (hN.le_iff_le.mp hn)
  exact ho a

theorem scale_eq (reg : Regime atTop N L h W) {w : ℕ → ℝ} (hw : ∀ i, w (N i) = W i) :
    ∀ᶠ i in atTop, Fast.gap w (N i) = L i ∧ (countScale (Fast.gap w) (N i))⁻¹ = h i := by
  filter_upwards [reg.log_mass,reg.pos_n,reg.pos_w,reg.cube,
    reg.level.eventually (eventually_gt_atTop 0)] with i hm hn hv hc hl
  have he : Fast.gap w (N i) = L i := by
    rw [log_mul hn.ne' hv.ne'] at hm
    rw [Fast.gap,hw,log_div (by positivity) hv.ne',log_rpow hn]
    linarith
  refine ⟨he,(show Odd 3 by decide).pow_inj.mp ?_⟩
  have hδ := scale_identity (w := w) (N i) (he.symm ▸ hl)
  rw [he] at hδ
  rw [inv_pow,inv_eq_of_mul_eq_one_right]
  apply mul_right_cancel₀ hl.ne'
  linear_combination hc - (h i)^3*hδ

private def filler (n : ℕ) := (log (n:ℝ))^4 / n

private theorem base : Regime atTop id (Fast.gap filler)
    (fun i => (countScale (Fast.gap filler) i)⁻¹) filler := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 0)
  have hp := ht.eventually (eventually_gt_atTop 0)
  refine Regime.of_gap (v := filler) tendsto_id ?_ ?_ ?_ <;> simp only [id_eq]
  · have hz : Tendsto (fun n : ℕ => log (log (n:ℝ))/log (n:ℝ)) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [hn,hp,hz.eventually (gt_mem_nhds (show (0:ℝ) < 1/24 by norm_num))]
      with n h₁ h₂ h₃
    rw [div_lt_iff₀ h₂] at h₃
    rw [Fast.gap,filler,log_div (by positivity) (by positivity),log_rpow h₁,
      log_div (by positivity) h₁.ne',log_pow]
    push_cast
    linarith
  · filter_upwards [hn,hp] with n h₁ h₂
    unfold filler
    positivity
  refine ht.congr' ?_
  filter_upwards [hn,hp] with n h₁ h₂
  unfold filler
  field_simp


theorem padded (reg : Regime atTop N L h W) (hN : StrictMono N) :
    ∃ w, (∀ i, w (N i) = W i) ∧
      Regime atTop id (Fast.gap w) (fun n => (countScale (Fast.gap w) n)⁻¹) w := by
  let w := Function.extend N W filler
  have hw : ∀ i, w (N i) = W i := hN.injective.extend_apply _ _
  have ho (n) (hn : n ∉ range N) : w n = filler n := Function.extend_apply' _ _ _ hn
  refine ⟨w,hw,Regime.of_gap (v := w) tendsto_id ?_ ?_ ?_⟩ <;> simp only [id_eq]
  · refine tendsto_atTop.2 fun x => merge hN ?_ ?_
    · filter_upwards [scale_eq reg hw,reg.level.eventually (eventually_ge_atTop x)]
        with i he hi
      exact he.1.symm ▸ hi
    filter_upwards [base.level.eventually (eventually_ge_atTop x)] with n hn
    intro hu
    simpa only [Fast.gap,ho n hu] using hn
  · refine merge hN ?_ ?_
    · simpa only [hw] using reg.pos_w
    filter_upwards [base.pos_w] with n hn
    intro hu
    rw [ho n hu]
    exact hn
  refine tendsto_atTop.2 fun x => merge hN ?_ ?_
  · simpa only [hw] using reg.dense.eventually (eventually_ge_atTop x)
  filter_upwards [base.dense.eventually (eventually_ge_atTop x)] with n hn
  intro hu
  rw [ho n hu]
  exact hn

end OracleCount.Penalised.Extreme.Fast.AttainedPadding
