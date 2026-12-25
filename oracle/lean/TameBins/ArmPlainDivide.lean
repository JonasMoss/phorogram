module

public import TameBins.ArmPlainArm
import Mathlib.Tactic

/-!
# The division of a thin arm into cells

A thin arm is a finite union of cells, up to a part `V` with a small probability (`division`). There
is no best histogram in the statement. The sum of the errors of the cells is at most `C Λ √n`.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.Zone.Cell
open Rest (End law_noAtoms)
open Parts (Err obs)

/-- A division of the arm. The indices are the dyadic sizes of the distance, of `f` and of `|f'|`. -/
structure Division (f : ℝ → ℝ) (D : Set ℝ) (e : End) (J : ℤ) (Λ C : ℝ) (n : ℕ)
    (S : Finset (ℤ × ℤ × ℕ)) (a b φ T : ℤ × ℤ × ℕ → ℝ) (κ : ℤ × ℤ × ℕ → ℕ) (V : Set ℝ) : Prop where
  cell : ∀ c ∈ S, IsCell f n (φ c) (T c) (κ c) (a c) (b c)
  arm : ∀ c ∈ S, Icc (a c) (b c) ⊆ arm e J
  dom : ∀ c ∈ S, Icc (a c) (b c) ⊆ D
  half : ∀ c ∈ S, (law f).real (Icc (a c) (b c)) ≤ 1 / 2
  disj : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (Ioo (a c) (b c)) (Ioo (a d) (b d))
  sum_root : ∑ c ∈ S, root n (φ c) (T c) (κ c) ≤ C * Λ * √n
  sum_law : ∑ c ∈ S, (law f).real (Icc (a c) (b c)) ≤ Λ
  meas : MeasurableSet V
  rest : Err (samples f n) (fun X => (obs X V : ℝ)) (Λ * √n)
  cover : ∀ᵐ X ∂samples f n, ∀ k, X k ∈ Zone.arm e J → X k ∈ V ∨ ∃ c ∈ S, X k ∈ Ioo (a c) (b c)

theorem peak_pos {f : ℝ → ℝ} {e : End} {J : ℤ} {Λ : ℝ} (h : Thin f e J Λ) : 0 < Λ := by
  obtain ⟨j, hj⟩ : ∃ j, j ∈ shells J e := by
    cases e
    exacts [⟨J, le_refl J⟩, ⟨J, le_refl J⟩, ⟨J - 1, sub_one_lt J⟩, ⟨J - 1, sub_one_lt J⟩]
  have h1 := h.summable.le_tsum (⟨j, hj⟩ : shells J e) fun i _ =>
    Real.rpow_nonneg (shell_facts h i.2).2.2.le _
  exact (Real.rpow_pos_of_pos (shell_facts h hj).2.2 _).trans_le (h1.trans h.sum_le)

/-- **The division.** The constant is absolute. -/
theorem division : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ) (e : End) (J : ℤ) (Λ : ℝ) (n : ℕ),
    Density f → IsDomain f D → Thin f e J Λ → 0 < n →
      ∃ S a b φ T κ V, Division f D e J Λ C n S a b φ T κ V := by
  obtain ⟨C, hC, hsum⟩ := sum_roots
  refine ⟨C, hC, fun f D e J Λ n hf hD h hn => ?_⟩
  have := hf.prob
  have := law_noAtoms f
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΛ := peak_pos h
  obtain ⟨α, β, hp, hV⟩ := exists_part h hf
    (show 0 < min (1 / (n : ℝ)) (Λ ^ 2 / 2) by positivity)
  obtain ⟨a', b', hc, hs⟩ := hp.curved
  obtain ⟨S, a, b, h1, h2⟩ := exists_division (t := dist e) hn hc hs hp.pos hp.mon
  classical
  set S' := S.filter fun c => a c < b c
  have m1 {c} (hc : c ∈ S') : Icc (a c) (b c) ⊆ Icc α β := (h1 c (Finset.mem_filter.1 hc).1).1
  have m2 {c} (hc : c ∈ S') := (h1 c (Finset.mem_filter.1 hc).1).2
  -- each cell lies in one shell
  have m3 {c} (hc : c ∈ S') : c.1 ∈ shells J e ∧
      Ioo (a c) (b c) ⊆ uIcc (pt (2 ^ c.1) e) (pt (2 ^ (c.1 + 1)) e) := by
    have hab := (Finset.mem_filter.1 hc).2
    have h3 := (Icc_subset_Icc_iff hab.le).1 (m1 hc)
    have k (x) (hx : x ∈ Ioo (a c) (b c)) := hp.shell x ⟨h3.1.trans_lt hx.1, hx.2.trans_le h3.2⟩
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
    refine ⟨(m2 hc x hx).1 ▸ (k x hx).1, fun y hy => ?_⟩
    have := (k y hy).2
    rwa [(m2 hc y hy).1] at this
  have m4 {c} (hc' : c ∈ S') : (2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1 ≤ 2 * peak f e c.1 := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 (Finset.mem_filter.1 hc').2
    have k1 := (shell_facts h (m3 hc').1).1 x ((m3 hc').2 hx)
    have k2 := (dya_spec (hc.pos x (hs (m1 hc' (Ioo_subset_Icc_self hx))))).1
    rw [(m2 hc' x hx).2.1] at k2
    calc (2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1 = 2 * (2 ^ c.1 * 2 ^ c.2.1) := by
          rw [zpow_add_one₀ two_ne_zero]; ring
      _ ≤ 2 * (2 ^ c.1 * max (f (pt (2 ^ c.1) e)) (f (pt (2 ^ (c.1 + 1)) e))) := by
          have := k2.trans k1
          gcongr
  have hdisj : ∀ c ∈ S', ∀ d ∈ S', c ≠ d → Disjoint (Ioo (a c) (b c)) (Ioo (a d) (b d)) := by
    refine fun c hc d hd hcd => disjoint_left.2 fun x hx hx' => hcd ?_
    obtain ⟨k1, k2, k3⟩ := m2 hc x hx
    obtain ⟨k4, k5, k6⟩ := m2 hd x hx'
    have e1 := k1.symm.trans k4
    have e2 := k2.symm.trans k5
    rw [e1, e2] at k3
    exact Prod.ext e1 (Prod.ext e2 (k3.symm.trans k6))
  have hpk (j : ℤ) : 0 ≤ peak f e j :=
    mul_nonneg (by positivity) (le_max_of_le_left (hf.nonneg _))
  refine ⟨S', a, b, fun c => 2 ^ (c.2.1 + 1), fun c => 2 ^ c.1, fun c => c.2.2 - 1,
    arm e J \ Icc α β, fun c hc' => ?_, fun c hc' => (m1 hc').trans hp.sub, fun c hc' x hx => ?_,
    fun c hc' => (measureReal_mono ((m1 hc').trans hp.sub)).trans h.half, hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCell hn hc ((m1 hc').trans hs) (Finset.mem_filter.1 hc').2
      (fun x hx => hp.pos x (m1 hc' hx)) (fun x hx y hy => hp.diff x (m1 hc' hx) y (m1 hc' hy))
      (m2 hc') ((m4 hc').trans (by linarith [h.peak_le _ (m3 hc').1]))
  · by_contra hxD
    exact (hc.pos x (hs (m1 hc' hx))).ne' (hD.support x hxD)
  · have k := hsum S' (shells J e) (peak f e)
      (fun c hc' => ⟨(m3 hc').1, (shell_facts h (m3 hc').1).2.2, m4 hc'⟩) hpk h.summable
    calc _ = √n * ∑ c ∈ S', ((2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1) ^ (1 / 4 : ℝ) * tht ^ (c.2.2 - 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [root]; ring
      _ ≤ √n * (C * Λ) := by
          have := h.sum_le
          gcongr
          exact k.trans (by gcongr)
      _ = _ := by ring
  · set A := S'.image fun c => c.1
    have hA : ∀ j ∈ A, j ∈ shells J e := by
      intro j hj
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hj
      exact (m3 hc').1
    calc ∑ c ∈ S', (law f).real (Icc (a c) (b c)) = ∑ c ∈ S', (law f).real (Ioo (a c) (b c)) :=
          Finset.sum_congr rfl fun c _ => measureReal_congr Ioo_ae_eq_Icc.symm
      _ = (law f).real (⋃ c ∈ S', Ioo (a c) (b c)) :=
          (measureReal_biUnion_finset (fun c hc' d hd => hdisj c hc' d hd)
            fun _ _ => measurableSet_Ioo).symm
      _ ≤ (law f).real (⋃ j ∈ A, uIcc (pt (2 ^ j) e) (pt (2 ^ (j + 1)) e)) := by
          refine measureReal_mono (iUnion₂_subset fun c hc' => (m3 hc').2.trans ?_)
            (measure_ne_top _ _)
          exact subset_iUnion₂ (s := fun (j : ℤ) (_ : j ∈ A) =>
            uIcc (pt (2 ^ j) e) (pt (2 ^ (j + 1)) e)) c.1 (Finset.mem_image_of_mem _ hc')
      _ ≤ ∑ j ∈ A, (law f).real (uIcc (pt (2 ^ j) e) (pt (2 ^ (j + 1)) e)) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ A, peak f e j ^ (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun j hj => (shell_facts h (hA j hj)).2.1.trans ?_
          calc peak f e j = peak f e j ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (shell_facts h (hA j hj)).2.2
                (h.peak_le j (hA j hj)) (by norm_num)
      _ ≤ Λ := by
          refine le_trans ?_ h.sum_le
          rw [← Finset.sum_subtype_of_mem (fun j => peak f e j ^ (1 / 4 : ℝ)) hA]
          exact h.summable.sum_le_tsum _ fun j _ => Real.rpow_nonneg (hpk j) _
  · exact (ordConnected_arm e J).measurableSet.diff measurableSet_Icc
  · set ε := min (1 / (n : ℝ)) (Λ ^ 2 / 2)
    have k1 : n * ε ≤ 1 := by
      calc n * ε ≤ n * (1 / n) := by gcongr; exact min_le_left _ _
        _ = 1 := by field_simp
    refine (Parts.obs_few hf ((ordConnected_arm e J).measurableSet.diff measurableSet_Icc)
      (mul_le_mul_of_nonneg_left hV hn'.le) k1).mono ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn'.le]
    calc 2 * (n * ε) ≤ 2 * (n * (Λ ^ 2 / 2)) := by gcongr; exact min_le_right _ _
      _ = _ := by ring
  · have hfin : (((S.image a ∪ S.image b : Finset ℝ) : Set ℝ)ᶜ) ∈ ae volume :=
      compl_mem_ae_iff.2 (Finset.measure_zero _ _)
    filter_upwards [ae_samples hf n (P := fun x => x ∉ (S.image a ∪ S.image b : Finset ℝ))
      (by filter_upwards [hfin] with x hx _ using hx)] with X hX k hk
    by_cases hx : X k ∈ Icc α β
    · obtain ⟨c, hc', h3⟩ := h2 _ hx
      have h4 := hX k
      rw [Finset.mem_union, not_or] at h4
      have h5 : X k ∈ Ioo (a c) (b c) := ⟨lt_of_le_of_ne h3.1 fun h6 =>
        h4.1 (h6 ▸ Finset.mem_image_of_mem _ hc'), lt_of_le_of_ne h3.2 fun h6 =>
        h4.2 (h6 ▸ Finset.mem_image_of_mem _ hc')⟩
      exact .inr ⟨c, Finset.mem_filter.2 ⟨hc', h5.1.trans h5.2⟩, h5⟩
    · exact .inl ⟨hk, hx⟩

end TameBins.Zone.Cell
