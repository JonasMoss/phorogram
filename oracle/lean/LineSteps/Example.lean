module

public import LineSteps.Count

/-! # The bound 2k-1 fails on the line

Two pieces and four distinct observations for which every nearly optimal fit has four occupied bins.
The density is 3/7 on [0,7/10) and 7/3 on [7/10,1). The observations are 0, 0.17, 0.57, 0.79. The best
fit discards the observation 0 in a bin that extends far to the left, at a cost that tends to zero. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {l r u ν : ℝ}

def exDensity (x : ℝ) : ℝ :=
  (Ico (0 : ℝ) (7 / 10)).indicator (fun _ => 3 / 7) x + (Ico (7 / 10 : ℝ) 1).indicator (fun _ => 7 / 3) x

def exKnots : Fin 3 → ℝ := ![0, 7 / 10, 1]

def exSample : Fin 4 → ℝ := ![0, 17 / 100, 57 / 100, 79 / 100]

theorem exDensity_shape : StepShape exDensity exKnots := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> norm_num [exKnots]
  · intro j
    fin_cases j
    · refine ⟨3 / 7, fun x hx => ?_⟩
      have h1 : 0 < x := by simpa [exKnots] using hx.1
      have h2 : x < 7 / 10 := by simpa [exKnots] using hx.2
      unfold exDensity
      rw [indicator_of_mem (show x ∈ Ico (0 : ℝ) (7 / 10) from ⟨h1.le, h2⟩),
        indicator_of_notMem (show x ∉ Ico (7 / 10 : ℝ) 1 from fun h => by linarith [h.1]), add_zero]
    · refine ⟨7 / 3, fun x hx => ?_⟩
      have h1 : 7 / 10 < x := by simpa [exKnots] using hx.1
      have h2 : x < 1 := by simpa [exKnots] using hx.2
      unfold exDensity
      rw [indicator_of_notMem (show x ∉ Ico (0 : ℝ) (7 / 10) from fun h => by linarith [h.2]),
        indicator_of_mem (show x ∈ Ico (7 / 10 : ℝ) 1 from ⟨h1.le, h2⟩), zero_add]
  · intro x hx
    have h1 : x < 0 := by simpa [exKnots] using hx
    unfold exDensity
    rw [indicator_of_notMem (show x ∉ Ico (0 : ℝ) (7 / 10) from fun h => by linarith [h.1]),
      indicator_of_notMem (show x ∉ Ico (7 / 10 : ℝ) 1 from fun h => by linarith [h.1]), add_zero]
  · intro x hx
    have h1 : 1 < x := by simpa [exKnots, Fin.last] using hx
    unfold exDensity
    rw [indicator_of_notMem (show x ∉ Ico (0 : ℝ) (7 / 10) from fun h => by linarith [h.2]),
      indicator_of_notMem (show x ∉ Ico (7 / 10 : ℝ) 1 from fun h => by linarith [h.2]), add_zero]

private theorem indicator_int (a b c : ℝ) : Integrable ((Ico a b).indicator fun _ : ℝ => c) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))

theorem exDensity_mass (l r : ℝ) : ∫ x in Ico l r, exDensity x =
    3 / 7 * max (min r (7 / 10) - max l 0) 0 + 7 / 3 * max (min r 1 - max l (7 / 10)) 0 := by
  unfold exDensity
  rw [integral_add (indicator_int _ _ _).integrableOn (indicator_int _ _ _).integrableOn,
    setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ico,
    Ico_inter_Ico, Ico_inter_Ico, setIntegral_const, setIntegral_const, Real.volume_real_Ico,
    Real.volume_real_Ico, smul_eq_mul, smul_eq_mul]
  ring

theorem exDensity_density : SquareDensity exDensity := by
  refine ⟨fun x => ?_, (indicator_int _ _ _).add (indicator_int _ _ _), ?_, ?_⟩
  · exact add_nonneg (indicator_nonneg (fun _ _ => by norm_num) _)
      (indicator_nonneg (fun _ _ => by norm_num) _)
  · unfold exDensity
    rw [integral_add (indicator_int _ _ _) (indicator_int _ _ _), integral_indicator measurableSet_Ico,
      integral_indicator measurableSet_Ico, setIntegral_const, setIntegral_const, Real.volume_real_Ico,
      Real.volume_real_Ico]
    norm_num
  · have h : (fun x => exDensity x ^ 2) = fun x => (Ico (0 : ℝ) (7 / 10)).indicator (fun _ => (3 / 7) ^ 2) x +
        (Ico (7 / 10 : ℝ) 1).indicator (fun _ => (7 / 3) ^ 2) x := by
      funext x
      unfold exDensity
      by_cases h1 : x ∈ Ico (0 : ℝ) (7 / 10)
      · have h2 : x ∉ Ico (7 / 10 : ℝ) 1 := fun h => by linarith [h.1, h1.2]
        simp [h1, h2]
      · simp only [indicator_of_notMem h1, zero_add]
        by_cases h2 : x ∈ Ico (7 / 10 : ℝ) 1 <;> simp [h2]
    rw [h]
    exact (indicator_int _ _ _).add (indicator_int _ _ _)

theorem exSample_mem (i : Fin 4) : exSample i ∈ Icc (exKnots 0) (exKnots (Fin.last 2)) := by
  fin_cases i <;> norm_num [exSample, exKnots, Fin.last]

private theorem exSample_mass (l r : ℝ) : sampleMass exSample l r =
    ((if l ≤ 0 ∧ 0 < r then 1 else 0) + (if l ≤ 17 / 100 ∧ 17 / 100 < r then 1 else 0) +
      (if l ≤ 57 / 100 ∧ 57 / 100 < r then 1 else 0) +
      (if l ≤ 79 / 100 ∧ 79 / 100 < r then 1 else 0)) / 4 := by
  unfold sampleMass
  rw [Fin.sum_univ_four]
  simp only [exSample, Matrix.cons_val, Nat.cast_ofNat]
  congr!

/-- A lower bound for a bin value follows from an inequality that is linear in both end points. -/
private theorem value_ge (hlr : l < r) (hu : sampleMass exSample l r = u)
    (h : 2 * u * (3 / 7 * max (min r (7 / 10) - max l 0) 0 + 7 / 3 * max (min r 1 - max l (7 / 10)) 0) ≤
      u ^ 2 + ν * (r - l)) : -ν ≤ binValue exDensity exSample l r := by
  unfold binValue
  rw [exDensity_mass, hu, le_div_iff₀ (sub_pos.mpr hlr)]
  linarith

private theorem v00 (h1 : l ≤ 0) (h2 : 0 < r) (h3 : r ≤ 17 / 100) : -(0) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 1 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_left (show l ≤ 0 ∧ 0 < r from ⟨by linarith, by linarith⟩),
      ite_eq_right (show ¬(l ≤ 17 / 100 ∧ 17 / 100 < r) from fun h => by linarith [h.2]),
      ite_eq_right (show ¬(l ≤ 57 / 100 ∧ 57 / 100 < r) from fun h => by linarith [h.2]),
      ite_eq_right (show ¬(l ≤ 79 / 100 ∧ 79 / 100 < r) from fun h => by linarith [h.2])]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v01 (h1 : l ≤ 0) (h2 : 17 / 100 < r) (h3 : r ≤ 57 / 100) : -(0) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 2 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_left (show l ≤ 0 ∧ 0 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 17 / 100 ∧ 17 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_right (show ¬(l ≤ 57 / 100 ∧ 57 / 100 < r) from fun h => by linarith [h.2]),
      ite_eq_right (show ¬(l ≤ 79 / 100 ∧ 79 / 100 < r) from fun h => by linarith [h.2])]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v02 (h1 : l ≤ 0) (h2 : 57 / 100 < r) (h3 : r ≤ 79 / 100) : -(257 / 1000) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 3 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_left (show l ≤ 0 ∧ 0 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 17 / 100 ∧ 17 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 57 / 100 ∧ 57 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_right (show ¬(l ≤ 79 / 100 ∧ 79 / 100 < r) from fun h => by linarith [h.2])]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v03 (h1 : l ≤ 0) (h2 : 79 / 100 < r) : -(1) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 4 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_left (show l ≤ 0 ∧ 0 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 17 / 100 ∧ 17 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 57 / 100 ∧ 57 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 79 / 100 ∧ 79 / 100 < r from ⟨by linarith, by linarith⟩)]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v11 (h0 : 0 < l) (h1 : l ≤ 17 / 100) (h2 : 17 / 100 < r) (h3 : r ≤ 57 / 100) : -(105 / 1000) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 1 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_right (show ¬(l ≤ 0 ∧ 0 < r) from fun h => by linarith [h.1]),
      ite_eq_left (show l ≤ 17 / 100 ∧ 17 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_right (show ¬(l ≤ 57 / 100 ∧ 57 / 100 < r) from fun h => by linarith [h.2]),
      ite_eq_right (show ¬(l ≤ 79 / 100 ∧ 79 / 100 < r) from fun h => by linarith [h.2])]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v12 (h0 : 0 < l) (h1 : l ≤ 17 / 100) (h2 : 57 / 100 < r) (h3 : r ≤ 79 / 100) : -(330 / 1000) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 2 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_right (show ¬(l ≤ 0 ∧ 0 < r) from fun h => by linarith [h.1]),
      ite_eq_left (show l ≤ 17 / 100 ∧ 17 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 57 / 100 ∧ 57 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_right (show ¬(l ≤ 79 / 100 ∧ 79 / 100 < r) from fun h => by linarith [h.2])]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v13 (h0 : 0 < l) (h1 : l ≤ 17 / 100) (h2 : 79 / 100 < r) : -(998 / 1000) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 3 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_right (show ¬(l ≤ 0 ∧ 0 < r) from fun h => by linarith [h.1]),
      ite_eq_left (show l ≤ 17 / 100 ∧ 17 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 57 / 100 ∧ 57 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 79 / 100 ∧ 79 / 100 < r from ⟨by linarith, by linarith⟩)]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v22 (h0 : 17 / 100 < l) (h1 : l ≤ 57 / 100) (h2 : 57 / 100 < r) (h3 : r ≤ 79 / 100) : -(320 / 1000) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 1 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_right (show ¬(l ≤ 0 ∧ 0 < r) from fun h => by linarith [h.1]),
      ite_eq_right (show ¬(l ≤ 17 / 100 ∧ 17 / 100 < r) from fun h => by linarith [h.1]),
      ite_eq_left (show l ≤ 57 / 100 ∧ 57 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_right (show ¬(l ≤ 79 / 100 ∧ 79 / 100 < r) from fun h => by linarith [h.2])]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v23 (h0 : 17 / 100 < l) (h1 : l ≤ 57 / 100) (h2 : 79 / 100 < r) : -(1177 / 1000) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 2 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_right (show ¬(l ≤ 0 ∧ 0 < r) from fun h => by linarith [h.1]),
      ite_eq_right (show ¬(l ≤ 17 / 100 ∧ 17 / 100 < r) from fun h => by linarith [h.1]),
      ite_eq_left (show l ≤ 57 / 100 ∧ 57 / 100 < r from ⟨by linarith, by linarith⟩),
      ite_eq_left (show l ≤ 79 / 100 ∧ 79 / 100 < r from ⟨by linarith, by linarith⟩)]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem v33 (h0 : 57 / 100 < l) (h1 : l ≤ 79 / 100) (h2 : 79 / 100 < r) : -(959 / 1000) ≤ binValue exDensity exSample l r := by
  refine value_ge (u := 1 / 4) (by linarith) ?_ ?_
  · rw [exSample_mass, ite_eq_right (show ¬(l ≤ 0 ∧ 0 < r) from fun h => by linarith [h.1]),
      ite_eq_right (show ¬(l ≤ 17 / 100 ∧ 17 / 100 < r) from fun h => by linarith [h.1]),
      ite_eq_right (show ¬(l ≤ 57 / 100 ∧ 57 / 100 < r) from fun h => by linarith [h.1]),
      ite_eq_left (show l ≤ 79 / 100 ∧ 79 / 100 < r from ⟨by linarith, by linarith⟩)]
    norm_num
  · simp only [max_def, min_def]
    split_ifs <;> linarith

/-- With fewer than four occupied bins the loss exceeds ∫ f² - 1.289. -/
theorem ex_lower {B : Bins} (h : LineFit exSample B) (ho : occupied exSample B < 4) :
    (∫ x, exDensity x ^ 2) - 1289 / 1000 ≤ lineLoss exDensity exSample B := by
  classical
  have hf := exDensity_density
  obtain ⟨e₀, m₀, k₀⟩ := h.covers 0
  obtain ⟨e₁, m₁, k₁⟩ := h.covers 1
  obtain ⟨e₂, m₂, k₂⟩ := h.covers 2
  obtain ⟨e₃, m₃, k₃⟩ := h.covers 3
  have hsum : ∑ e ∈ B, binValue exDensity exSample e.1 e.2 =
      ∑ e ∈ ({e₀, e₁, e₂, e₃} : Bins), binValue exDensity exSample e.1 e.2 := by
    refine (Finset.sum_subset ?_ fun e he hn => ?_).symm
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · have : ∀ k, exSample k ∉ Ico e.1 e.2 := by
        intro k hk
        refine hn ?_
        have hs {g : ℝ × ℝ} (hg : g ∈ B) (hkg : exSample k ∈ Ico g.1 g.2) : e = g :=
          same_bin (S := (B : Set (ℝ × ℝ))) h.sep he hg hk hkg
        fin_cases k
        · simp [hs m₀ k₀]
        · simp [hs m₁ k₁]
        · simp [hs m₂ k₂]
        · simp [hs m₃ k₃]
      simp [binValue, sampleMass_eq_zero this]
  have hocc (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
      (h23 : e₂ ≠ e₃) : False := by
    have hc : ({e₀, e₁, e₂, e₃} : Bins).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hsub : ({e₀, e₁, e₂, e₃} : Bins) ⊆ B.filter fun e => 0 < sampleMass exSample e.1 e.2 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨m₀, sampleMass_pos_iff.mpr ⟨_, k₀⟩⟩
      · exact Finset.mem_filter.mpr ⟨m₁, sampleMass_pos_iff.mpr ⟨_, k₁⟩⟩
      · exact Finset.mem_filter.mpr ⟨m₂, sampleMass_pos_iff.mpr ⟨_, k₂⟩⟩
      · exact Finset.mem_filter.mpr ⟨m₃, sampleMass_pos_iff.mpr ⟨_, k₃⟩⟩
    have := Finset.card_le_card hsub
    unfold occupied at ho
    omega
  rw [h.loss_eq hf.integrable hf.sq, hsum]
  clear hsum
  have hk₀ : e₀.1 ≤ 0 ∧ 0 < e₀.2 := by simpa [exSample] using k₀
  have hk₁ : e₁.1 ≤ 17 / 100 ∧ 17 / 100 < e₁.2 := by simpa [exSample] using k₁
  have hk₂ : e₂.1 ≤ 57 / 100 ∧ 57 / 100 < e₂.2 := by simpa [exSample] using k₂
  have hk₃ : e₃.1 ≤ 79 / 100 ∧ 79 / 100 < e₃.2 := by simpa [exSample] using k₃
  have s₁ : e₀ = e₁ ∨ e₀.2 ≤ e₁.1 := (h.sep _ m₀ _ m₁).imp_right fun h' =>
    h'.resolve_right fun h'' => by linarith
  have s₂ : e₁ = e₂ ∨ e₁.2 ≤ e₂.1 := (h.sep _ m₁ _ m₂).imp_right fun h' =>
    h'.resolve_right fun h'' => by linarith
  have s₃ : e₂ = e₃ ∨ e₂.2 ≤ e₃.1 := (h.sep _ m₂ _ m₃).imp_right fun h' =>
    h'.resolve_right fun h'' => by linarith
  clear k₀ k₁ k₂ k₃ ho m₀ m₁ m₂ m₃
  have ne {a b : ℝ × ℝ} (h' : a.1 < b.1) : a ≠ b := fun h'' => by rw [h''] at h'; exact lt_irrefl _ h'
  rcases s₁ with rfl | s₁ <;> rcases s₂ with rfl | s₂ <;> rcases s₃ with rfl | s₃
  · have a := v03 hk₀.1 hk₃.2
    simp only [Finset.insert_eq_of_mem, Finset.mem_singleton, Finset.sum_singleton]
    linarith
  · have a := v02 hk₀.1 hk₂.2 (by linarith)
    have b := v33 (by linarith) hk₃.1 hk₃.2
    have n1 : e₀ ≠ e₃ := ne (by linarith)
    simp only [Finset.insert_eq_of_mem, Finset.mem_insert, Finset.mem_singleton, true_or]
    rw [Finset.sum_pair n1]
    linarith
  · have a := v01 hk₀.1 hk₁.2 (by linarith)
    have b := v23 (by linarith) hk₂.1 hk₃.2
    have n1 : e₀ ≠ e₂ := ne (by linarith)
    simp only [Finset.insert_eq_of_mem, Finset.mem_insert, Finset.mem_singleton, true_or]
    rw [Finset.sum_pair n1]
    linarith
  · have a := v01 hk₀.1 hk₁.2 (by linarith)
    have b := v22 (by linarith) hk₂.1 hk₂.2 (by linarith)
    have c := v33 (by linarith) hk₃.1 hk₃.2
    have n1 : e₀ ≠ e₂ := ne (by linarith)
    have n2 : e₀ ≠ e₃ := ne (by linarith)
    have n3 : e₂ ≠ e₃ := ne (by linarith)
    simp only [Finset.insert_eq_of_mem, Finset.mem_insert, Finset.mem_singleton, true_or]
    rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3]
    linarith
  · have a := v00 hk₀.1 hk₀.2 (by linarith)
    have b := v13 (by linarith) hk₁.1 hk₃.2
    have n1 : e₀ ≠ e₁ := ne (by linarith)
    simp only [Finset.insert_eq_of_mem, Finset.mem_singleton]
    rw [Finset.sum_pair n1]
    linarith
  · have a := v00 hk₀.1 hk₀.2 (by linarith)
    have b := v12 (by linarith) hk₁.1 hk₂.2 (by linarith)
    have c := v33 (by linarith) hk₃.1 hk₃.2
    have n1 : e₀ ≠ e₁ := ne (by linarith)
    have n2 : e₀ ≠ e₃ := ne (by linarith)
    have n3 : e₁ ≠ e₃ := ne (by linarith)
    simp only [Finset.insert_eq_of_mem, Finset.mem_insert, Finset.mem_singleton, true_or]
    rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3]
    linarith
  · have a := v00 hk₀.1 hk₀.2 (by linarith)
    have b := v11 (by linarith) hk₁.1 hk₁.2 (by linarith)
    have c := v23 (by linarith) hk₂.1 hk₃.2
    have n1 : e₀ ≠ e₁ := ne (by linarith)
    have n2 : e₀ ≠ e₂ := ne (by linarith)
    have n3 : e₁ ≠ e₂ := ne (by linarith)
    simp only [Finset.insert_eq_of_mem, Finset.mem_singleton]
    rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3]
    linarith
  · exact (hocc (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith))
      (ne (by linarith)) (ne (by linarith))).elim

/-- Four bins, the first of length about 1000, get below ∫ f² - 1.292. -/
theorem ex_upper : ∃ B, LineFit exSample B ∧
    lineLoss exDensity exSample B ≤ (∫ x, exDensity x ^ 2) - 1292 / 1000 := by
  classical
  have hf := exDensity_density
  have hB : LineFit exSample {(-1000, 1 / 1000), (1 / 1000, 57 / 100), (57 / 100, 79 / 100), (79 / 100, 1)} := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> norm_num
    · intro e he g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hg
      rcases he with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;> norm_num
    · intro k
      fin_cases k
      · exact ⟨(-1000, 1 / 1000), by simp, by norm_num [exSample]⟩
      · exact ⟨(1 / 1000, 57 / 100), by simp, by norm_num [exSample]⟩
      · exact ⟨(57 / 100, 79 / 100), by simp, by norm_num [exSample]⟩
      · exact ⟨(79 / 100, 1), by simp, by norm_num [exSample]⟩
  refine ⟨_, hB, ?_⟩
  rw [hB.loss_eq hf.integrable hf.sq, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_singleton]
  simp only [binValue, exDensity_mass, exSample_mass]
  norm_num
  linarith

/-- **The bound 2k-1 fails on the line.** For the two-piece density f = 3/7 on [0,7/10), 7/3 on
[7/10,1) and the sample 0, 0.17, 0.57, 0.79, all in the support, the smallest count is
4 = 2k > 2k-1 = 3. -/
theorem ex_leastCount : leastCount exDensity exSample = 4 := by
  have hm := leastCount_mem exDensity exSample (1 / 1000) (by norm_num)
  obtain ⟨B, hB, hn⟩ := hm
  have h4 : leastCount exDensity exSample ≤ 4 := hn ▸ hB.1.occupied_le
  by_contra hne
  have h3 := ex_lower hB.1 (by omega)
  obtain ⟨C, hC, hC'⟩ := ex_upper
  have := hB.2 C hC
  linarith

/-- For two pieces the bound 2k+1 = 5 holds on the line and 2k-1 = 3 does not. -/
theorem two_k_sub_one_fails : ∃ (f : ℝ → ℝ) (t : Fin 3 → ℝ) (X : Fin 4 → ℝ), SquareDensity f ∧
    StepShape f t ∧ (∀ i, X i ∈ Icc (t 0) (t (Fin.last 2))) ∧ Function.Injective X ∧
    leastCount f X = 4 := by
  refine ⟨exDensity, exKnots, exSample, exDensity_density, exDensity_shape, exSample_mem, ?_,
    ex_leastCount⟩
  refine StrictMono.injective (Fin.strictMono_iff_lt_succ.mpr fun i => ?_)
  fin_cases i <;> norm_num [exSample]

end OracleCount
