module

public import TameBins.ArmPlainDivide
import TameBins.NormalOutside
import Mathlib.Tactic

/-!
# Theorem A: the bins of a thin arm

`armPlain_of` proves `ArmPlain` from the variance of the problem on a zone, the comparison on a zone,
and the envelope. The statistic `Y` is the sum of the statistics of the cells (`cell_ok`). They are
independent, and the errors add up by the triangle inequality (`division`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open OracleCount (Batch draw poissonSample)
open OracleCount.CLT (IsWin countField countField_mono)
noncomputable section
@[expose] public section
namespace TameBins.Zone
open Rest (End Close inside)
open Parts (Err obs)
namespace Cell

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End} {J : ℤ} {n : ℕ} {Λ B C C' : ℝ}
  {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ}

/-- **The sum of the cells.** -/
theorem sum_cells {S : Finset (ℤ × ℤ × ℕ)} {a b φ T : ℤ × ℤ × ℕ → ℝ} {κ : ℤ × ℤ × ℕ → ℕ} {V : Set ℝ}
    (h : Division f D e J Λ C' n S a b φ T κ V) (hf : Density f) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hC' : 0 ≤ C') (hΛ : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hg : ∀ c ∈ S, Good f D n count C (B * root n (φ c) (T c) (κ c)) (a c) (b c)) :
    ∃ Y : Batch → ℝ, Measurable[countField (arm e J)] Y ∧ MemLp Y 2 (poissonSample (law f) n) ∧
      Var[Y; poissonSample (law f) n] ≤ C * Λ * n ∧
      Close f D count (arm e J) ((B * C' + 1) ^ 2 * Λ) n fun X => Y (draw n X) := by
  have := hf.prob
  choose! Y E y1 y2 y3 y4 y5 using hg
  have hr {c} (hc : c ∈ S) : 0 ≤ B * root n (φ c) (T c) (κ c) :=
    mul_nonneg hB (root_nonneg (mul_pos (h.cell c hc).pos (h.cell c hc).T_pos).le)
  have hErr : Err (samples f n) (fun X => (obs X V : ℝ) + ∑ c ∈ S, E c X)
      ((B * C' + 1) * Λ * √n) := by
    refine (h.rest.add (Err.sum S y4 fun c hc => hr hc) (by positivity)
      (Finset.sum_nonneg fun c hc => hr hc)).mono ?_
    rw [← Finset.mul_sum]
    calc _ ≤ Λ * √n + B * (C' * Λ * √n) := by gcongr; exact h.sum_root
      _ = _ := by ring
  refine ⟨fun w => ∑ c ∈ S, Y c w, ?_, memLp_finsetSum S y2, ?_, _, hErr.1,
    (hErr.sq (by positivity)).trans ?_, ?_⟩
  · refine @Finset.measurable_fun_sum _ _ _ _ _ _ (countField _) _ _ fun c hc => ?_
    exact (y1 c hc).mono (countField_mono (Ico_subset_Icc_self.trans (h.arm c hc))) le_rfl
  · have hv : Var[fun w => ∑ c ∈ S, Y c w; poissonSample (law f) n] =
        ∑ c ∈ S, Var[Y c; poissonSample (law f) n] := by
      rw [← IndepFun.variance_sum y2]
      · congr 1; ext w; exact (Finset.sum_apply _ _ _).symm
      · intro c hc d hd hcd
        refine Normal.fun_indep ?_ (y1 c hc) (y1 d hd)
        have h1 := h.disj c hc d hd hcd
        rw [Ioo_disjoint_Ioo] at h1
        rwa [Ico_disjoint_Ico]
    rw [hv]
    calc _ ≤ ∑ c ∈ S, C * (law f).real (Icc (a c) (b c)) * n := Finset.sum_le_sum y3
      _ = C * (∑ c ∈ S, (law f).real (Icc (a c) (b c))) * n := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C * Λ * n := by have := h.sum_law; gcongr
  · rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    gcongr
    nlinarith
  · have hall : ∀ᵐ X ∂samples f n, ∀ c ∈ S, ∀ s, Gap.IsBest f D X s →
        (Gap.cells n s).length = count n X → |(inside (Icc (a c) (b c)) s : ℝ) - Y c (draw n X)| +
          2 * ((min 1 (obs X (Icc (a c) (b c))) : ℕ) : ℝ) ≤ E c X :=
      (ae_ball_iff S.countable_toSet).2 y5
    filter_upwards [hall, h.cover, ae_injective f n] with X hX hcov hinj s hs hl
    obtain ⟨c1, c2⟩ := core_facts hs.1
    have k1 : ∑ c ∈ S, (inside (Icc (a c) (b c)) s : ℝ) ≤ inside (arm e J) s := by
      exact_mod_cast Parts.parts_le c1 h.arm h.disj
    have k2 : (inside (arm e J) s : ℝ) ≤ obs X V + ∑ c ∈ S, ((inside (Icc (a c) (b c)) s : ℝ) +
        2 * ((min 1 (obs X (Icc (a c) (b c))) : ℕ) : ℝ)) := by
      exact_mod_cast Parts.le_parts hinj c1 c2 (ordConnected_arm e J) hcov
    have k3 : ∑ c ∈ S, ((inside (Icc (a c) (b c)) s : ℝ) +
        2 * ((min 1 (obs X (Icc (a c) (b c))) : ℕ) : ℝ)) ≤ ∑ c ∈ S, (Y c (draw n X) + E c X) :=
      Finset.sum_le_sum fun c hc => by
        linarith [hX c hc s hs hl, le_abs_self ((inside (Icc (a c) (b c)) s : ℝ) - Y c (draw n X))]
    have k4 : ∑ c ∈ S, (Y c (draw n X) - E c X) ≤ ∑ c ∈ S, (inside (Icc (a c) (b c)) s : ℝ) :=
      Finset.sum_le_sum fun c hc => by
        have : (0 : ℝ) ≤ ((min 1 (obs X (Icc (a c) (b c))) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [hX c hc s hs hl,
          neg_abs_le ((inside (Icc (a c) (b c)) s : ℝ) - Y c (draw n X))]
    rw [Finset.sum_add_distrib (f := fun c => Y c (draw n X))] at k3
    rw [Finset.sum_sub_distrib] at k4
    have k5 : (0 : ℝ) ≤ obs X V := Nat.cast_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem covers_of (h : ZoneEnvelope) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ f : ℝ → ℝ, Density f → Covers f n C := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, h.mono fun n h f hf φ S a b h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  have := hf.prob_samples n
  obtain ⟨Y, -, y1, y2, -, y3⟩ := h f φ S a b hf h1 h2 h3 h4 h5 h6 h7
  exact ⟨Y, y1.mono_exponent (by norm_num), y2, y3.mono fun X hX => hX.core⟩

end Cell

open Cell in
/-- **Theorem A**, from the three results on zones. -/
theorem armPlain_of (hV : ZoneVariance) (hc : ZoneCompare) (hE : ZoneEnvelope) : ArmPlain := by
  obtain ⟨C, K₁, hC, hV⟩ := hV
  obtain ⟨C₂, K₂, hC₂, hc⟩ := hc
  obtain ⟨C₁, hC₁, hE⟩ := covers_of hE
  set K₀ := max 1 (max K₁ K₂)
  have hK₁ : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : K₂ ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨B, hB, H⟩ := cell_ok hC.le hC₁.le hC₂.le (K₀ := K₀) (le_max_left _ _)
  obtain ⟨C', hC', hdiv⟩ := division
  refine ⟨C + (B * C' + 1) ^ 2, by positivity, ?_⟩
  filter_upwards [hc, hE, eventually_gt_atTop 0] with n hc hE hn f D e J Λ hf hD h hΛ1
  have hΛ := (peak_pos h).le
  obtain ⟨S, a, b, φ, T, κ, V, d⟩ := hdiv f D e J Λ n hf hD h hn
  have key (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ)
      (hw : IsWin win) (hcmp : Compares f D n count (win f n) C₂ K₀) :
      ∃ Y : Batch → ℝ, Measurable[countField (arm e J)] Y ∧ MemLp Y 2 (poissonSample (law f) n) ∧
        Var[Y; poissonSample (law f) n] ≤ (C + (B * C' + 1) ^ 2) * Λ * n ∧
        Close f D count (arm e J) ((C + (B * C' + 1) ^ 2) * Λ) n fun X => Y (draw n X) := by
    obtain ⟨Y, y1, y2, y3, E, e1, e2, e3⟩ := sum_cells (count := count) d hf hC.le hB.le hC'.le hΛ hΛ1
      fun c hc => H f D n count (win f n) hf hn (hE f hf)
        (fun φ s a b hz hK => hV f φ s a b n hf hn hz (hK₁.trans hK) win hw) hcmp _ _ _ _ _
        (d.cell c hc) (d.half c hc) (d.dom c hc)
    refine ⟨Y, y1, y2, y3.trans ?_, E, e1, e2.trans ?_, e3⟩
    · gcongr; exact le_add_of_nonneg_right (by positivity)
    · gcongr; exact le_add_of_nonneg_left hC.le
  exact ⟨key _ _ (.inl rfl) fun φ s a b hz hP hK => (hc f D φ s a b hf hD hz hP (hK₂.trans hK)).1,
    key _ _ (.inr rfl) fun φ s a b hz hP hK => (hc f D φ s a b hf hD hz hP (hK₂.trans hK)).2⟩

end TameBins.Zone
