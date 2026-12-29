module
public import GridCounts.PriceUnitLattice
import Mathlib.Tactic

/-! # Removing the auxiliary sample size

For oracle/notes/ratio-one-general.md §3, (3.2). A bad sequence of
meshes could be slowed down until the auxiliary grid is no finer
than n^(1/2). The sample comparison then rules it out. No rounding
of the original Gaussian mesh is needed.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


theorem UnitMoment.mono {B B' Λ : ℝ} (h : UnitMoment B Λ) (he : B ≤ B') : UnitMoment B' Λ :=
  fun hk hsize hβ => (h hk hsize hβ).trans he

private theorem slow_mesh (Λ : ℕ → ℝ) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, Λ (m n) ≤ (n:ℝ)^((1:ℝ)/6) := by
  let P := fun (n k : ℕ) => Λ k ≤ (n:ℝ)^((1:ℝ)/6)
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.mpr fun k => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop k,hr.eventually_ge_atTop (Λ k)] with n hk h
    exact Nat.le_findGreatest (P := P n) hk h
  filter_upwards [hr.eventually_ge_atTop (Λ 0)] with n h
  exact Nat.findGreatest_spec (P := P n) (Nat.zero_le n) h

private theorem unit_auxiliary (Λ : ℕ → ℝ) (hΛ : Tendsto Λ atTop atTop)
    (h : ∀ᶠ n : ℕ in atTop, Λ n ≤ (n:ℝ)^((1:ℝ)/6)) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, UnitMoment B (Λ n) := by
  let G := fun n => cubeTime n * Λ n
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := integer_sample_regime.root
  have he : ∀ᶠ n in atTop, G n/cubeTime n = Λ n :=
    ht.mono fun _ ht => mul_div_cancel_left₀ _ ht.ne'
  have hg : ∀ᶠ n in atTop, 0 < G n :=
    (ht.and (hΛ.eventually_gt_atTop 0)).mono fun _ h => mul_pos h.1 h.2
  have hu : ∀ᶠ n in atTop, G n ≤ (n:ℝ)^((1:ℝ)/2) := by
    filter_upwards [h,hn.eventually_gt_atTop 0] with n h h₀
    exact (mul_le_mul_of_nonneg_left h (by unfold cubeTime; positivity : 0 ≤ cubeTime n)).trans_eq
      (by rw [cubeTime,← rpow_add h₀]; norm_num)
  have hr : SampleRegime cubeTime G := by
    refine ⟨integer_sample_regime.cube,ht,hg,hΛ.congr' (he.mono fun _ he => he.symm),?_⟩
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hn)
    filter_upwards [hg,hu,hn.eventually_gt_atTop 0] with n hg hu h₀
    rw [Function.comp_apply,le_div_iff₀ hg]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)^((1:ℝ)/2))).trans_eq
      (by rw [← rpow_add h₀]; norm_num)
  obtain ⟨B,hB,hm⟩ := unit_lattice_second hr (by norm_num : (1:ℝ)/2 < 7/11) hu
  refine ⟨B,hB,?_⟩
  filter_upwards [he,hm] with n he hm
  rwa [← he]

theorem unit_limit :
    ∃ B > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, UnitMoment B Λ := by
  by_contra! h
  have hbad (m : ℕ) : ∃ Λ : ℝ, (m:ℝ) ≤ Λ ∧ ¬UnitMoment ((m:ℝ)+1) Λ := by
    obtain ⟨Λ,hΛ,hn⟩ := (h ((m:ℝ)+1) (by positivity)).and_eventually
      (eventually_ge_atTop (m:ℝ)) |>.exists
    exact ⟨Λ,hn,hΛ⟩
  choose Λ hΛ hbad using hbad
  have ht : Tendsto Λ atTop atTop :=
    tendsto_atTop_mono (fun n => hΛ n) tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hs⟩ := slow_mesh Λ
  obtain ⟨B,_,hB⟩ := unit_auxiliary (Λ ∘ m) (ht.comp hm) hs
  have hm' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  obtain ⟨n,h,h'⟩ := (hB.and (hm'.eventually_ge_atTop B)).exists
  exact hbad (m n) (UnitMoment.mono h (h'.trans (le_add_of_nonneg_right zero_le_one)))

end OracleCount.GridCone
