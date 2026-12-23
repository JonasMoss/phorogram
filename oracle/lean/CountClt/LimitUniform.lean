module

public import CountClt.LimitDefs
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Sequences

/-! # From sequences of windows to all windows

A limit along every sequence of windows with L units, for all L between A and B, is a limit that is
uniform over all windows with about A to B units (`uniform_win`). The proof takes a bad window for
each n and a subsequence on which the length converges. -/

open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {f g : ℝ → ℝ}

/-- Windows along a subsequence are part of a sequence of windows. -/
theorem extend_win {L : ℝ} (hL : 0 < L) (h0 : ∀ᶠ n in atTop, 0 < unitLen f g n 0)
    (h1 : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, unitLen f g n 0 ≤ e) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {u v : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j < v j) (hv : ∀ j, v j ≤ 1)
    (hl : Tendsto (fun j => (v j - u j)/unitLen f g (θ j) (u j)) atTop (𝓝 L)) :
    ∃ U V, WinSeq f g L U V ∧ ∀ j, U (θ j) = u j ∧ V (θ j) = v j := by
  classical
  let F (n : ℕ) : ℝ := if 0 < unitLen f g n 0 then min 1 (L*unitLen f g n 0) else 1
  let U := extend θ u 0
  let V := extend θ v F
  have hU (j) : U (θ j) = u j := hθ.injective.extend_apply _ _ _
  have hV (j) : V (θ j) = v j := hθ.injective.extend_apply _ _ _
  have hU' (n) (hn : ¬∃ j, θ j = n) : U n = 0 := extend_apply' _ _ _ hn
  have hV' (n) (hn : ¬∃ j, θ j = n) : V n = F n := extend_apply' _ _ _ hn
  have hF (n) : 0 < F n ∧ F n ≤ 1 := by
    simp only [F]
    split_ifs with h
    · exact ⟨lt_min one_pos (mul_pos hL h), min_le_left _ _⟩
    · exact ⟨one_pos, le_rfl⟩
  refine ⟨U, V, ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩, fun j => ⟨hU j, hV j⟩⟩
  · by_cases hn : ∃ j, θ j = n
    · obtain ⟨j, rfl⟩ := hn; rw [hU]; exact hu j
    · rw [hU' n hn]
  · by_cases hn : ∃ j, θ j = n
    · obtain ⟨j, rfl⟩ := hn; rw [hU, hV]; exact huv j
    · rw [hU' n hn, hV' n hn]; exact (hF n).1
  · by_cases hn : ∃ j, θ j = n
    · obtain ⟨j, rfl⟩ := hn; rw [hV]; exact hv j
    · rw [hV' n hn]; exact (hF n).2
  · rw [Metric.tendsto_atTop] at hl ⊢
    intro e he
    obtain ⟨J, hJ⟩ := hl e he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.and (h1 (1/L) (by positivity)))
    refine ⟨max N (θ J), fun n hn => ?_⟩
    by_cases hj : ∃ j, θ j = n
    · obtain ⟨j, rfl⟩ := hj
      rw [hU, hV]
      exact hJ j (hθ.le_iff_le.mp ((le_max_right _ _).trans hn))
    · obtain ⟨a1, a2⟩ := hN n ((le_max_left _ _).trans hn)
      have a3 : L*unitLen f g n 0 ≤ 1 := by
        rw [le_div_iff₀ hL] at a2; linarith
      have a4 : (F n - 0)/unitLen f g n 0 = L := by
        simp only [F, ite_eq_left a1, min_eq_right a3, sub_zero]
        exact mul_div_cancel_right₀ _ a1.ne'
      rw [hU' n hj, hV' n hj, a4, dist_self]
      exact he

/-- **From sequences to all windows.** -/
theorem uniform_win (h0 : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, 0 < unitLen f g n x)
    (h1 : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, unitLen f g n x ≤ e)
    {Φ : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ} {A B : ℝ} {α β : ℕ → ℝ} (hA : 0 < A)
    (hα : Tendsto α atTop (𝓝 A)) (hβ : Tendsto β atTop (𝓝 B))
    (hG : ∀ L, A ≤ L → L ≤ B → ∀ u v, WinSeq f g L u v →
      Tendsto (fun n => Φ n (u n) (v n)) atTop (𝓝 (G L))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u v, 0 ≤ u → u < v → v ≤ 1 → α n ≤ (v-u)/unitLen f g n u →
      (v-u)/unitLen f g n u ≤ β n →
      ∃ L, A ≤ L ∧ L ≤ B ∧ |(v-u)/unitLen f g n u - L| ≤ ε ∧ |Φ n u v - G L| ≤ ε := by
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop hc
  push Not at h2
  choose u v hu huv hv a1 a2 a3 using h2
  have b1 := hα.comp hφ.tendsto_atTop
  have b2 := hβ.comp hφ.tendsto_atTop
  obtain ⟨m, hm⟩ := b1.bddBelow_range
  obtain ⟨M, hM⟩ := b2.bddAbove_range
  obtain ⟨L, -, ψ, hψ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc m M)
    (x := fun j => (v j - u j)/unitLen f g (φ j) (u j))
    fun j => ⟨(hm ⟨j, rfl⟩).trans (a1 j), (a2 j).trans (hM ⟨j, rfl⟩)⟩
  have hAL : A ≤ L := le_of_tendsto_of_tendsto' (b1.comp hψ.tendsto_atTop) hL fun j => a1 (ψ j)
  have hLB : L ≤ B := le_of_tendsto_of_tendsto' hL (b2.comp hψ.tendsto_atTop) fun j => a2 (ψ j)
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨U, V, hs, e⟩ := extend_win (hA.trans_le hAL) (h0.mono fun n h => h 0 h00)
    (fun e he => (h1 e he).mono fun n h => h 0 h00) (hφ.comp hψ) (fun j => hu (ψ j))
    (fun j => huv (ψ j)) (fun j => hv (ψ j)) hL
  have h3 := (hG L hAL hLB U V hs).comp (hφ.comp hψ).tendsto_atTop
  have h4 := (h3.sub_const (G L)).abs.eventually_le_const
    (show |G L - G L| < ε by simpa using hε)
  have h5 := (hL.sub_const L).abs.eventually_le_const (show |L - L| < ε by simpa using hε)
  obtain ⟨j, c1, c2⟩ := (h4.and h5).exists
  refine absurd ?_ (a3 (ψ j) L hAL hLB c2).not_ge
  have c3 : |Φ ((φ ∘ ψ) j) (U ((φ ∘ ψ) j)) (V ((φ ∘ ψ) j)) - G L| ≤ ε := c1
  rwa [(e j).1, (e j).2] at c3

end OracleCount.CLT
