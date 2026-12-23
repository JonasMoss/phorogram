module

public import SharpCount.DeficitSetup
public import SharpCount.DeficitCount
public import SharpCount.FewWindows
import Mathlib.Tactic

/-! # Few bad up-crossings on an interval

On an interval where f is positive few up-crossings are not robust, few lie in a small set and few
have their times in a small number of windows. This holds for all fits with loss of order n^{1/3}
at once. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-- A common positive lower bound, less than one, for finitely many positive numbers. -/
theorem exists_common {ι : Type*} (s : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ i ∈ s, m ≤ b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | insert i s _ ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih fun j hj => hb j (Finset.mem_insert_of_mem hj)
    refine ⟨min m (b i), lt_min h1 (hb i (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans_lt h2, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h3 j hj)

theorem exists_lower (h : H1Density f) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hf : ∀ x ∈ Icc l r, 0 < f x) : ∃ lo : ℝ, 0 < lo ∧ ∀ x ∈ Icc l r, lo ≤ f x := by
  have hc := h.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hc
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr)
    (hc.mono (Icc_subset_Icc hl hr))
  exact ⟨f x, hf x hx, fun y hy => hm hy⟩

/-- **The three sources of bad up-crossings on one interval.** -/
theorem interval_events (h : H1Density f) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hf : ∀ x ∈ Icc l r, 0 < f x) {Λ ε δ : ℝ} (hΛ : 1 ≤ Λ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ β δ₀ ς : ℝ, 0 < β ∧ 0 < δ₀ ∧ 0 < ς ∧ ∀ D : ℕ → Finset (ℝ × ℝ),
      (∀ᶠ n in atTop, volume.real (⋃ p ∈ D n, Icc p.1 p.2) ≤ δ₀) →
      Mostly f δ fun n X => ∀ B, FreePartition B →
        n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ β' ≤ β, ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
        (badUps f X B β' ((n:ℝ)^(1/3:ℝ)) (D n) S (l,r) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨lo, hlo, hlo'⟩ := exists_lower h hl hlr.le hr hf
  obtain ⟨hi, hhi⟩ := upper_bound h hl hr
  have hhi0 : 0 < hi := hlo.trans_le ((hlo' l ⟨le_rfl, hlr.le⟩).trans (hhi l ⟨le_rfl, hlr.le⟩))
  have hΛ0 : 0 ≤ Λ := by linarith
  let η := ε/4*(δ/3)
  have hη : 0 < η := by positivity
  obtain ⟨β, hβ, h1⟩ := sample_robust hΛ0 hη hlo
  obtain ⟨δ₀, hδ₀, h2⟩ := sample_small hΛ0 hη hlo hhi0
  obtain ⟨C, hC, h3⟩ := few_windows_loss h hl hlr hr hlo hlo' hΛ
  -- the number of windows
  let ς := min 1 ((η/C)^(16:ℝ))
  have hς : 0 < ς := by positivity
  have hςC : C*ς^(1/16:ℝ) ≤ η := by
    have h4 : ς^(1/16:ℝ) ≤ η/C := by
      refine (Real.rpow_le_rpow hς.le (min_le_right _ _) (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [le_div_iff₀ hC] at h4; linarith
  refine ⟨β, δ₀, ς, hβ, hδ₀, hς, fun D hD => ?_⟩
  have m1 : Mostly f (δ/3) fun n X => ∀ B, FreePartition B →
      n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      ∀ β' ≤ β, (weakUps β' X B (Icc l r) : ℝ) ≤ ε/4*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B, FreePartition B →
      n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      ∀ β' ≤ β, (weakUps β' X B (Icc l r) : ℝ) ≤ v) (by positivity)
      (fun n X a b hab hP B hB hL β' hβ' => (hP B hB hL β' hβ').trans hab) h
      (h1 f h l r hl hlr hr hlo')
  have m2 : Mostly f (δ/3) fun n X => ∀ B, FreePartition B →
      n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      (ups X B ((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc l r) : ℝ) ≤ ε/4*(n:ℝ)^(2/3:ℝ) := by
    refine Mostly.of_mean (P := fun n X v => ∀ B, FreePartition B →
      n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      (ups X B ((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc l r) : ℝ) ≤ v) (by positivity)
      (fun n X a b hab hP B hB hL => (hP B hB hL).trans hab) h ?_
    filter_upwards [h2 f h l r hl hlr hr hlo' hhi, hD] with n h4 h5
    refine h4 (D n) ((measureReal_mono inter_subset_left ?_).trans h5)
    exact ((measure_biUnion_lt_top (Finset.finite_toSet _) fun p _ => measure_Icc_lt_top)).ne
  have m3 : Mostly f (δ/3) fun n X => ∀ B, FreePartition B →
      n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
      (ups X B {x ∈ Icc l r | ∃ s ∈ S, (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)} : ℝ) ≤
        ε/4*(n:ℝ)^(2/3:ℝ) := by
    refine Mostly.of_mean (P := fun n X v => ∀ B, FreePartition B →
      n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
      (ups X B {x ∈ Icc l r | ∃ s ∈ S, (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)} : ℝ) ≤ v)
      (by positivity) (fun n X a b hab hP B hB hL S hS => (hP B hB hL S hS).trans hab) h ?_
    filter_upwards [h3 ς hς (min_le_left _ _)] with n ⟨V, v1, v2, v3, v4⟩
    exact ⟨V, v1, v2, v3.trans (mul_le_mul_of_nonneg_right hςC (by positivity)), v4⟩
  refine (m1.and (m2.and m3)).transfer (by linarith) (Eventually.of_forall
    fun n X ⟨h4, h5, h6⟩ B hB hL β' hβ' S hS => ?_)
  have a1 := h4 B hB hL β' hβ'
  have a2 := h5 B hB hL
  have a3 := h6 B hB hL S hS
  unfold badUps
  push_cast
  linarith

end OracleCount.SharpCount
