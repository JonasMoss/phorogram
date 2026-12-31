import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # One sequence of widths for two sample sizes

A least width w n is used at the two sizes b n and n. Along a subsequence all these sizes differ, and
one function u of the sample size gives the width at both. -/

open Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut

theorem interleave {φ b : ℕ → ℕ} (hφ : StrictMono φ) (hb : Tendsto b atTop atTop) (hlt : ∀ᶠ n in atTop, b n < n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ i, b (φ (ψ i)) < φ (ψ i)) ∧ ∀ i, φ (ψ i) < b (φ (ψ (i+1))) := by
  have hnext : ∀ N : ℕ, ∃ M, N < M ∧ φ N < b (φ M) ∧ b (φ M) < φ M := fun N =>
    ((eventually_gt_atTop N).and (((hb.comp hφ.tendsto_atTop).eventually_gt_atTop (φ N)).and
      (hφ.tendsto_atTop.eventually hlt))).exists
  choose g g1 g2 g3 using hnext
  have e : ∀ i, g^[i+1] 0 = g (g^[i] 0) := fun i => Function.iterate_succ_apply' g i 0
  refine ⟨fun i => g^[i+1] 0, strictMono_nat_of_lt_succ fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [e (i+1)]; exact g1 _
  · simp only [e i]; exact g3 _
  · simp only [e (i+1)]; exact g2 _

/-- One sequence u that takes the values w and w' at the two sizes, and d elsewhere. -/
theorem merge_two {α : Type*} {φ b : ℕ → ℕ} (h1 : ∀ i, b (φ i) < φ i) (h2 : ∀ i, φ i < b (φ (i+1)))
    (w w' d : ℕ → α) : ∃ u : ℕ → α, (∀ i, u (φ i) = w (φ i) ∧ u (b (φ i)) = w' (φ i)) ∧
      (∀ P : ℕ → α → Prop, (∀ i, P (φ i) (w (φ i))) → (∀ i, P (b (φ i)) (w' (φ i))) → (∀ m, P m (d m)) →
        ∀ m, P m (u m)) ∧
      ∀ (G : ℕ → α → ℝ) (l : Filter ℝ), Tendsto (fun i => G (φ i) (w (φ i))) atTop l →
        Tendsto (fun i => G (b (φ i)) (w' (φ i))) atTop l → Tendsto (fun m => G m (d m)) atTop l →
        Tendsto (fun m => G m (u m)) atTop l := by
  classical
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun i => (h2 i).trans (h1 _)
  have hbφ : StrictMono fun i => b (φ i) := strictMono_nat_of_lt_succ fun i => (h1 i).trans (h2 i)
  have hne : ∀ i j, b (φ i) ≠ φ j := fun i j => by
    rcases lt_or_ge j i with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, i = m+1 := ⟨i-1, by omega⟩
      exact ((hφ.monotone (Nat.le_of_lt_succ h)).trans_lt (h2 m)).ne'
    · exact ((h1 i).trans_le (hφ.monotone h)).ne
  let u : ℕ → α := fun m => if m ∈ range φ then w m else
    if h : ∃ i, b (φ i) = m then w' (φ h.choose) else d m
  have u1 : ∀ i, u (φ i) = w (φ i) := fun i => by simp [u]
  have u2 : ∀ i, u (b (φ i)) = w' (φ i) := fun i => by
    have n1 : b (φ i) ∉ range φ := by rintro ⟨j, hj⟩; exact hne i j hj.symm
    have n2 : ∃ j, b (φ j) = b (φ i) := ⟨i, rfl⟩
    simp only [u, n1, ite_false, n2, dite_true]
    rw [hbφ.injective n2.choose_spec]
  have u3 : ∀ m, m ∉ range φ → (¬∃ i, b (φ i) = m) → u m = d m := fun m n1 n2 => by
    simp only [u, n1, ite_false, n2, dite_false]
  refine ⟨u, fun i => ⟨u1 i, u2 i⟩, fun P p1 p2 p3 m => ?_, fun G l t1 t2 t3 S hS => ?_⟩
  · by_cases h : m ∈ range φ
    · obtain ⟨i, rfl⟩ := h
      rw [u1]; exact p1 i
    by_cases h' : ∃ i, b (φ i) = m
    · obtain ⟨i, rfl⟩ := h'
      rw [u2]; exact p2 i
    · rw [u3 m h h']; exact p3 m
  obtain ⟨I, hI⟩ := eventually_atTop.mp (t1 hS)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (t2 hS)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (t3 hS)
  refine eventually_atTop.mpr ⟨max (φ I) (max (φ J) N), fun m hm => ?_⟩
  have m1 := (le_max_left _ _).trans hm
  have m2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have m3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  change G m (u m) ∈ S
  by_cases h : m ∈ range φ
  · obtain ⟨i, rfl⟩ := h
    rw [u1]; exact hI i (hφ.le_iff_le.mp m1)
  by_cases h' : ∃ i, b (φ i) = m
  · obtain ⟨i, rfl⟩ := h'
    rw [u2]; exact hJ i (hbφ.le_iff_le.mp ((h1 J).le.trans m2))
  · rw [u3 m h h']; exact hN m m3

theorem merge {φ b : ℕ → ℕ} (h1 : ∀ i, b (φ i) < φ i) (h2 : ∀ i, φ i < b (φ (i+1))) (w d : ℕ → ℝ) :
    ∃ u : ℕ → ℝ, (∀ i, u (φ i) = w (φ i) ∧ u (b (φ i)) = w (φ i)) ∧
      ∀ (G : ℕ → ℝ → ℝ) (l : Filter ℝ), Tendsto (fun i => G (φ i) (w (φ i))) atTop l →
        Tendsto (fun i => G (b (φ i)) (w (φ i))) atTop l → Tendsto (fun m => G m (d m)) atTop l →
        Tendsto (fun m => G m (u m)) atTop l := by
  obtain ⟨u, hu, _, hG⟩ := merge_two h1 h2 w w d
  exact ⟨u, hu, hG⟩

/-- What is needed of a size b n close to n. -/
structure Close (b : ℕ → ℕ) : Prop where
  lt : ∀ᶠ n in atTop, b n < n
  ratio : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 1)

theorem Close.top {b : ℕ → ℕ} (h : Close b) : Tendsto b atTop atTop := by
  have h1 : ∀ᶠ n : ℕ in atTop, (n:ℝ)/2 ≤ b n := by
    filter_upwards [h.ratio.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)), eventually_gt_atTop 0]
      with n h1 h2
    have : (0:ℝ) < n := by exact_mod_cast h2
    rw [lt_div_iff₀ this] at h1; linarith
  exact tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono' atTop h1 (tendsto_natCast_atTop_atTop.atTop_div_const two_pos))

/-- It is enough to look at subsequences along which all the sizes differ. -/
theorem reduce {φ b : ℕ → ℕ} (hφ : StrictMono φ) (hb : Close b) {q : ℕ → ℝ}
    (H : ∀ ψ : ℕ → ℕ, StrictMono ψ → (∀ i, b (φ (ψ i)) < φ (ψ i)) → (∀ i, φ (ψ i) < b (φ (ψ (i+1)))) →
      Tendsto (fun i => q (φ (ψ i))) atTop (𝓝 1)) : Tendsto (fun i => q (φ i)) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨χ, hχ, hsχ⟩ := strictMono_subseq_of_tendsto_atTop hs
  obtain ⟨ψ, hψ, h1, h2⟩ := interleave (hφ.comp hsχ) hb.top hb.lt
  exact ⟨χ ∘ ψ, H (s ∘ χ ∘ ψ) (hsχ.comp hψ) h1 h2⟩

/-- Two sequences that come close and stay away from zero have a ratio that tends to one. -/
theorem ratio_one {x y : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (hy : ∀ᶠ i in atTop, m ≤ y i)
    (hxy : ∀ ε > 0, ∀ᶠ i in atTop, |x i - y i| ≤ ε) : Tendsto (fun i => x i/y i) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hy, hxy (ε/2*m) (by positivity)] with i h1 h2
  have h0 : 0 < y i := hm.trans_le h1
  rw [Real.dist_eq, div_sub_one h0.ne', abs_div, abs_of_pos h0, div_lt_iff₀ h0]
  nlinarith

/-- From an oracle inequality at every e to a ratio that tends to one. -/
theorem conclude {E Hb H g : ℕ → ℝ} (H0 : ∀ n, 0 ≤ H n) (hr : Tendsto (fun n => Hb n/H n) atTop (𝓝 1))
    (hg : Tendsto (fun n => g n/H n) atTop (𝓝 0))
    (key : ∀ e > 0, e < 1 → ∃ B : ℝ, ∀ᶠ n in atTop, Hb n ≤ E n ∧ (1-e)*E n ≤ (1+e)*Hb n + B*g n) :
    Tendsto (fun n => E n/H n) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨B, hB⟩ := key (1/2) (by norm_num) (by norm_num)
    filter_upwards [hB, hr.eventually (lt_mem_nhds hp)] with n h1 h2
    exact h2.trans_le (div_le_div_of_nonneg_right h1.1 (H0 n))
  · have hq : Tendsto (fun e : ℝ => (1+e)/(1-e)) (𝓝[>] 0) (𝓝 1) := by
      have : ContinuousAt (fun e : ℝ => (1+e)/(1-e)) 0 := by fun_prop (disch := simp)
      have h1 := this.tendsto
      simp only [add_zero, sub_zero, div_one] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨h1, h2⟩, h3⟩ := (((hq.eventually (gt_mem_nhds hp)).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).and self_mem_nhdsWithin).exists
    obtain ⟨B, hB⟩ := key e h3 h2
    have hl := ((hr.const_mul (1+e)).add (hg.const_mul B)).div_const (1-e)
    rw [mul_one, mul_zero, add_zero] at hl
    filter_upwards [hB, hl.eventually (gt_mem_nhds h1)] with n h4 h5
    refine lt_of_le_of_lt ?_ h5
    rw [le_div_iff₀ (by linarith)]
    calc _ = (1-e)*E n/H n := by ring
      _ ≤ ((1+e)*Hb n + B*g n)/H n := div_le_div_of_nonneg_right h4.2 (H0 n)
      _ = _ := by ring

end OracleCount.HoldOut
