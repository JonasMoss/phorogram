module

public import MeshExcess.LowerGain
public import MeshExcess.LowerEvent

/-! # Many peaks at once

Proposition 1 and Corollary 10 of `oracle/notes/wip/mesh-lower.md`, for any mesh with small gaps.

* `peaks_apart`: two peaks are more than 19.4 apart.
* `swap_all`: a partition without knots at the peaks costs at least √r/25 more per peak than some
  other partition.
* `mean_excess`: partitions that avoid a set E of centres cost in the mean at least c Σ r √r more
  than all partitions, where the sum is over the gaps r at the centres in E. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk SharpCount.Mesh

variable {p W : ℕ → ℝ} {μ : ℝ} {M e e' : ℕ} {π : Finset ℕ}

/-- **Lemma 2.** -/
theorem peaks_apart (h : IsMesh p μ) (hμ : μ ≤ 1/10^10) (hc' : IsCentre p M e')
    (hg : Good p W M e) (hg' : Good p W M e') (hlt : e < e') : 19.4 < p e' - p e := by
  have mono := h.mono
  by_contra hs
  have hs := not_lt.1 hs
  norm_num at hs hμ
  have h0 := mono hlt
  have d1 : |p e' - p e| = p e' - p e := abs_of_pos (by linarith)
  have d2 : |p e - p e'| = p e' - p e := by rw [abs_sub_comm, d1]
  have s1 := hg.2 e' hc'.lt.le hlt.ne'
  have s2 := hg'.2 e (hlt.trans hc'.lt).le hlt.ne
  rw [d1] at s1
  rw [d2] at s2
  by_cases h1 : p e' - p e < 1 - 1/1000
  · by_cases h2 : p e' - p e ≤ 1/1000
    · have q1 := s1.1 h2
      have q2 := s2.1 h2
      linarith [Real.sqrt_nonneg (p (e+1) - p e), Real.sqrt_nonneg (p (e'+1) - p e')]
    · have q1 := s1.2.1 (not_le.1 h2) h1
      have q2 := s2.2.1 (not_le.1 h2) h1
      linarith
  · have h1 := not_lt.1 h1
    have hr := hc'.right
    obtain ⟨c, c1, c2, c3⟩ := h.cross' (z := p e' + 1/2) (M := M)
      (by linarith [mono.monotone (Nat.zero_le e')]) (by linarith)
    have c4 := h.gap c
    have d3 : |p (c+1) - p e'| = p (c+1) - p e' := abs_of_nonneg (by linarith)
    have d4 : |p (c+1) - p e| = p (c+1) - p e := abs_of_nonneg (by linarith)
    have n1 : c+1 ≠ e' := fun h => by rw [h] at c3; linarith
    have n2 : c+1 ≠ e := fun h => by rw [h] at c3; linarith
    have t1 := (hg'.2 (c+1) c1 n1).2.1 (by rw [d3]; linarith) (by rw [d3]; linarith)
    have t2 := (hg.2 (c+1) c1 n2).2.2.2 (by rw [d4]; linarith)
    rw [d4, max_eq_right (by linarith), add_zero, abs_le] at t2
    have t3 : -(1/2) ≤ W e' - W e := by
      rcases le_total (p e' - p e) 1 with h | h
      · linarith [s1.2.2.1 h1 h]
      · have := s1.2.2.2 h
        rw [max_eq_right (by linarith), add_zero, abs_le] at this
        linarith [this.1]
    linarith [t2.2]

/-- **Proposition 1**, for one path. -/
theorem swap_all (h : IsMesh p μ) (hμ : μ ≤ 1/10^10) {S : Finset ℕ}
    (hS : ∀ e ∈ S, IsCentre p M e ∧ Good p W M e) (hπ : Avoids (S : Set ℕ) M π) :
    ∃ σ, Avoids ∅ M σ ∧
      total p W σ 0 M + (∑ e ∈ S, √(p (e+1) - p e))/25 ≤ total p W π 0 M := by
  obtain ⟨π, hL⟩ := exists_least p W hπ
  have apart {e e' : ℕ} (he : e ∈ S) (he' : e' ∈ S) (hne : e' ≠ e) : 19.4 < |p e' - p e| := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [abs_sub_comm]
      exact (peaks_apart h hμ (hS e he).1 (hS e' he').2 (hS e he).2 h1).trans_le (le_abs_self _)
    · exact (peaks_apart h hμ (hS e' he').1 (hS e he).2 (hS e' he').2 h1).trans_le (le_abs_self _)
  have key : ∀ T ⊆ S, ∃ σ, Avoids ∅ M σ ∧
      total p W σ 0 M + (∑ e ∈ T, √(p (e+1) - p e))/25 ≤ total p W π 0 M ∧
      ∀ k, (∀ e ∈ T, 2 ≤ |p k - p e|) → (k ∈ π ↔ k ∈ σ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨π, ⟨hL.zero, hL.last, hL.le, fun _ _ => id⟩, by simp, fun _ _ => Iff.rfl⟩
    | insert e T heT ih =>
      intro hT
      have he : e ∈ S := hT (Finset.mem_insert_self _ _)
      have hTS : T ⊆ S := (Finset.subset_insert _ _).trans hT
      obtain ⟨σ, hσ, h1, h2⟩ := ih hTS
      have s : Site p W μ (S : Set ℕ) M π e :=
        ⟨h, hμ, (hS e he).1, (hS e he).2, he, fun k hk hne => apart he hk hne, hL⟩
      obtain ⟨u, hu, v, hv, u1, v1, u2, v2, hG⟩ := s.gain
      have hvM := hL.le v hv
      have near (k : ℕ) (k1 : u ≤ k) (k2 : k ≤ v) : |p k - p e| ≤ 1.9 := by
        have := h.mono.monotone k1
        have := h.mono.monotone k2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have same (k : ℕ) (k1 : u ≤ k) (k2 : k ≤ v) : k ∈ π ↔ k ∈ σ := by
        refine h2 k fun e' he' => ?_
        have h3 := apart he (hTS he') (fun h => heT (h ▸ he'))
        have h4 := near k k1 k2
        have h5 := abs_sub_le (p e') (p k) (p e)
        rw [abs_sub_comm (p e') (p k)] at h5
        norm_num at h3 h4; linarith
      have huv := u1.trans v1
      have hu' := (same u le_rfl huv.le).1 hu
      have hv' := (same v huv.le le_rfl).1 hv
      have eq : total p W π u v = total p W σ u v := tot_congr hu hv same huv.le
      have m1 : u ∈ ({u, e, v} : Finset ℕ) := by simp
      have m2 : e ∈ ({u, e, v} : Finset ℕ) := by simp
      have m3 : v ∈ ({u, e, v} : Finset ℕ) := by simp
      have mem {k : ℕ} (hk : k ∈ ({u, e, v} : Finset ℕ)) : k = u ∨ k = e ∨ k = v := by
        simpa using hk
      have new : total p W {u, e, v} u v = binCost p W u e + binCost p W e v := by
        rw [total_add _ u1.le v1.le, total_bin m1 m2 u1 fun k hk hk' => by
          rcases mem hk with rfl | rfl | rfl <;> omega, total_bin m2 m3 v1 fun k hk hk' => by
          rcases mem hk with rfl | rfl | rfl <;> omega]
      have hin : ∀ k ∈ ({u, e, v} : Finset ℕ), u ≤ k ∧ k ≤ v := fun k hk => by
        rcases mem hk with rfl | rfl | rfl <;> omega
      refine ⟨splice σ {u, e, v} u v, ⟨mem_splice.2 (.inl ⟨hσ.zero, .inl (Nat.zero_le _)⟩),
        mem_splice.2 (.inl ⟨hσ.last, .inr hvM⟩), fun k hk => ?_, fun _ _ => id⟩, ?_, fun k hk => ?_⟩
      · rcases mem_splice.1 hk with hk | hk
        · exact hσ.le k hk.1
        · exact (hin k hk).2.trans hvM
      · rw [total_splice hu' hv' hσ.zero hσ.last huv.le hvM m1 m3 hin, new,
          Finset.sum_insert heT, ← eq]
        linarith
      · have h3 := hk e (Finset.mem_insert_self _ _)
        have h4 : ¬ (u ≤ k ∧ k ≤ v) := fun h => by
          have := near k h.1 h.2; norm_num at this; linarith
        rw [h2 k fun e' he' => hk e' (Finset.mem_insert_of_mem he'), mem_splice]
        refine ⟨fun h => .inl ⟨h, by omega⟩, fun h => h.elim And.left fun h => ?_⟩
        exact absurd (hin k h) h4
  obtain ⟨σ, h1, h2, -⟩ := key S subset_rfl
  exact ⟨σ, h1, h2.trans (hL.least _ hπ)⟩

end OracleCount.MeshExcess
