module
public import HaarRisk.ShiftCells
public import HaarRisk.ShiftFloor
import Mathlib.Tactic

/-! Histograms whose bins are cells of a shifted dyadic grid, cut at 0 and 1 or wrapped
around the circle. They keep or drop every coefficient, so the floor holds for them. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot

variable {ι : Type*} {f : ℝ → ℝ} {θ : ℝ} {n : ℕ} {P : ι → Set ℝ} {S : Finset ι}

/-- The bins P c with c in S are disjoint and cover [0,1). -/
def IsPart (P : ι → Set ℝ) (S : Finset ι) : Prop :=
  (S : Set ι).PairwiseDisjoint P ∧ Ico 0 1 ⊆ ⋃ c ∈ S, P c

/-- Fraction of the sample in a set. -/
def freq (X : Fin n → ℝ) (A : Set ℝ) : ℝ := (∑ i, A.indicator 1 (X i)) / n

/-- The histogram with bins P c, c in S: on each bin the fraction of the sample in the
bin divided by its length. -/
def hist (X : Fin n → ℝ) (P : ι → Set ℝ) (S : Finset ι) (x : ℝ) : ℝ :=
  ∑ c ∈ S, (P c).indicator (fun _ => freq X (P c) / volume.real (P c)) x

/-- A bin contains a grid cell, misses it, or lies in one half of it. -/
def Laminar (θ : ℝ) (A : Set ℝ) : Prop := ∀ (j : ℕ) (k : ℤ), gridCell θ (j,k) ⊆ Ico 0 1 →
  gridCell θ (j,k) ⊆ A ∨ Disjoint A (gridCell θ (j,k)) ∨
    A ⊆ gridCell θ (j+1,2*k) ∨ A ⊆ gridCell θ (j+1,2*k+1)

theorem freq_Ico (X : Fin n → ℝ) (l r : ℝ) : sampleMass X l r = freq X (Ico l r) := by
  unfold sampleMass freq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [indicator, mem_Ico]

/-- Integral of a sum of constants on sets. -/
theorem step_integral {h : ι → ℝ} (hP : ∀ c ∈ S, MeasurableSet (P c)) {l r : ℝ} (hlr : l ≤ r) :
    ∫ x in l..r, ∑ c ∈ S, (P c).indicator (fun _ => h c) x =
      ∑ c ∈ S, volume.real (P c ∩ Ico l r) * h c := by
  rw [intervalIntegral.integral_of_le hlr, ← integral_Ico_eq_integral_Ioc,
    integral_finsetSum _ fun c hc => (integrable_const (h c)).indicator (hP c hc)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [integral_indicator (hP c hc), Measure.restrict_restrict (hP c hc), setIntegral_const,
    smul_eq_mul]

theorem hist_memLp (hP : ∀ c ∈ S, MeasurableSet (P c)) (X : Fin n → ℝ) :
    MemLp (hist X P S) 2 (volume.restrict (Ioc 0 1)) :=
  memLp_finsetSum _ fun c hc => (memLp_const _).indicator (hP c hc).nullMeasurableSet

private theorem freq_split (hS : IsPart P S) (X : Fin n → ℝ) {H : Set ℝ} (hH : H ⊆ Ico 0 1) :
    freq X H = ∑ c ∈ S, freq X (P c ∩ H) := by
  unfold freq
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : X i ∈ H
  · obtain ⟨c,hc,hxc⟩ := mem_iUnion₂.mp (hS.2 (hH hx))
    rw [Finset.sum_eq_single_of_mem c hc]
    · simp [hx, hxc]
    · intro e he hec
      have : X i ∉ P e := fun h => Set.disjoint_left.mp (hS.1 he hc hec) h hxc
      simp [this]
  · simp [hx]

theorem hist_keepOrDrop (hP : ∀ c ∈ S, MeasurableSet (P c))
    (h0 : ∀ c ∈ S, volume.real (P c) = 0 → P c = ∅) (hS : IsPart P S)
    (hL : ∀ c ∈ S, Laminar θ (P c)) (X : Fin n → ℝ) : KeepOrDrop θ X (hist X P S) := by
  intro l r hc hl hr
  have hlr := hc.lt
  obtain ⟨j,k,e,e1,e2⟩ := hc.eq
  have hI : gridCell θ (j,k) ⊆ Ico 0 1 := e ▸ Ico_subset_Ico hl hr
  have s1 : gridCell θ (j+1,2*k) ⊆ gridCell θ (j,k) := by rw [cell_halves θ j k]; exact subset_union_left
  have s2 : gridCell θ (j+1,2*k+1) ⊆ gridCell θ (j,k) := by
    rw [cell_halves θ j k]; exact subset_union_right
  have i1 := step_integral (h := fun c => freq X (P c)/volume.real (P c)) hP
    (show l ≤ (l+r)/2 by linarith)
  have i2 := step_integral (h := fun c => freq X (P c)/volume.real (P c)) hP
    (show (l+r)/2 ≤ r by linarith)
  unfold haarCoef hist
  rw [i1, i2]
  by_cases hex : ∃ c ∈ S, gridCell θ (j,k) ⊆ P c
  · left
    obtain ⟨c,hcS,hcI⟩ := hex
    have hne : ∀ e ∈ S, e ≠ c → Disjoint (P e) (gridCell θ (j,k)) := fun e he hec =>
      (hS.1 he hcS hec).mono_right hcI
    rw [Finset.sum_eq_single_of_mem c hcS, Finset.sum_eq_single_of_mem c hcS]
    · rw [inter_eq_self_of_subset_right (by rw [e1]; exact s1.trans hcI),
        inter_eq_self_of_subset_right (by rw [e2]; exact s2.trans hcI),
        Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Ico_of_le (by linarith)]
      ring
    · intro b hb hbc
      rw [((hne b hb hbc).mono_right (e2 ▸ s2)).inter_eq]; simp
    · intro b hb hbc
      rw [((hne b hb hbc).mono_right (e1 ▸ s1)).inter_eq]; simp
  · right
    push Not at hex
    have key {H : Set ℝ} (hHI : H ⊆ gridCell θ (j,k))
        (hH : ∀ c ∈ S, P c ⊆ H ∨ Disjoint (P c) H) :
        ∑ c ∈ S, volume.real (P c ∩ H) * (freq X (P c)/volume.real (P c)) = freq X H := by
      rw [freq_split hS X (hHI.trans hI)]
      refine Finset.sum_congr rfl fun c hcS => ?_
      rcases hH c hcS with h | h
      · rw [inter_eq_self_of_subset_left h]
        by_cases hv : volume.real (P c) = 0
        · rw [h0 c hcS hv]; simp [freq]
        · rw [mul_div_cancel₀ _ hv]
      · rw [h.inter_eq]; simp [freq]
    have hd : Disjoint (gridCell θ (j+1,2*k)) (gridCell θ (j+1,2*k+1)) := by
      rw [← e1, ← e2, Set.disjoint_left]
      intro x h1 h2
      exact absurd h1.2 (not_lt.mpr h2.1)
    unfold sampleCoef
    rw [freq_Ico, freq_Ico, e1, e2, key s1, key s2]
    · intro c hcS
      rcases hL c hcS j k hI with h | h | h | h
      · exact absurd h (hex c hcS)
      · exact .inr (h.mono_right s2)
      · exact .inr (hd.mono_left h)
      · exact .inl h
    · intro c hcS
      rcases hL c hcS j k hI with h | h | h | h
      · exact absurd h (hex c hcS)
      · exact .inr (h.mono_right s1)
      · exact .inl h
      · exact .inr (hd.symm.mono_left h)

/-! ### Cut and wrapped cells -/

/-- The part of a cell inside [0,1). The label `none` is the whole interval, the root. -/
def cutBin (θ : ℝ) : Option (ℕ × ℤ) → Set ℝ
  | none => Ico 0 1
  | some c => gridCell θ c ∩ Ico 0 1

/-- The cell wrapped around the circle [0,1). The label `none` is the whole circle. -/
def wrapBin (θ : ℝ) : Option (ℕ × ℤ) → Set ℝ
  | none => Ico 0 1
  | some c => {x | x ∈ Ico 0 1 ∧ ∃ i : ℤ, x + i ∈ gridCell θ c}

private theorem cell_laminar (c : ℕ × ℤ) (j : ℕ) (k : ℤ) :
    gridCell θ (j,k) ⊆ gridCell θ c ∨ Disjoint (gridCell θ c) (gridCell θ (j,k)) ∨
    gridCell θ c ⊆ gridCell θ (j+1,2*k) ∨ gridCell θ c ⊆ gridCell θ (j+1,2*k+1) := by
  obtain ⟨j',k'⟩ := c
  rcases le_or_gt j' j with h | h
  · rcases cell_dich (θ := θ) (k := k') (k' := k) h with h | h
    · exact .inl h
    · exact .inr (.inl h.symm)
  · rcases cell_nest (θ := θ) (k := k') (k' := k) h with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)

theorem cut_laminar (θ : ℝ) (c : Option (ℕ × ℤ)) : Laminar θ (cutBin θ c) := by
  intro j k hI
  cases c with
  | none => exact .inl hI
  | some c =>
    rcases cell_laminar (θ := θ) c j k with h | h | h | h
    · exact .inl (subset_inter h hI)
    · exact .inr (.inl (h.mono_left inter_subset_left))
    · exact .inr (.inr (.inl (inter_subset_left.trans h)))
    · exact .inr (.inr (.inr (inter_subset_left.trans h)))

theorem wrap_laminar (θ : ℝ) (c : Option (ℕ × ℤ)) : Laminar θ (wrapBin θ c) := by
  intro j k hI
  cases c with
  | none => exact .inl hI
  | some c =>
    obtain ⟨j',k'⟩ := c
    by_cases h1 : ∃ i : ℤ, gridCell θ (j,k) ⊆ gridCell θ (j',k'-i*2^j')
    · obtain ⟨i,hi⟩ := h1
      exact .inl fun x hx => ⟨hI hx,i,(cell_shift i).mpr (hi hx)⟩
    push Not at h1
    -- a bin inside a half of the cell has no other part in [0,1)
    have inside {H : Set ℝ} (hH : H ⊆ gridCell θ (j,k)) (i : ℤ)
        (hi : gridCell θ (j',k'-i*2^j') ⊆ H) : wrapBin θ (some (j',k')) ⊆ H := by
      rintro x ⟨hx,i',hi'⟩
      have h2 : x + (i'-i : ℤ) ∈ gridCell θ (j',k'-i*2^j') := by
        rw [← cell_shift]; push_cast; rwa [show x+((i':ℝ)-i)+i = x+i' by ring]
      have h3 := hI (hH (hi h2))
      have h4 : i'-i = 0 := by
        have a1 : (-1:ℝ) < (i'-i : ℤ) := by linarith [hx.2, h3.1]
        have a2 : ((i'-i : ℤ):ℝ) < 1 := by linarith [hx.1, h3.2]
        have a1' : -1 < i'-i := by exact_mod_cast a1
        have a2' : i'-i < 1 := by exact_mod_cast a2
        omega
      rw [h4] at h2
      exact hi (by simpa using h2)
    have s1 : gridCell θ (j+1,2*k) ⊆ gridCell θ (j,k) := by
      rw [cell_halves θ j k]; exact subset_union_left
    have s2 : gridCell θ (j+1,2*k+1) ⊆ gridCell θ (j,k) := by
      rw [cell_halves θ j k]; exact subset_union_right
    by_cases h2 : ∃ i : ℤ, ¬ Disjoint (gridCell θ (j',k'-i*2^j')) (gridCell θ (j,k))
    · obtain ⟨i,hi⟩ := h2
      rcases cell_laminar (θ := θ) (j',k'-i*2^j') j k with h | h | h | h
      · exact absurd h (h1 i)
      · exact absurd h hi
      · exact .inr (.inr (.inl (inside s1 i h)))
      · exact .inr (.inr (.inr (inside s2 i h)))
    · push Not at h2
      right; left
      rw [Set.disjoint_left]
      rintro x ⟨_,i,hi⟩ hx
      exact Set.disjoint_left.mp (h2 i) ((cell_shift i).mp hi) hx

theorem cut_measurable (θ : ℝ) (c : Option (ℕ × ℤ)) : MeasurableSet (cutBin θ c) := by
  cases c with
  | none => exact measurableSet_Ico
  | some c => exact measurableSet_Ico.inter measurableSet_Ico

theorem wrap_eq (θ : ℝ) (c : ℕ × ℤ) :
    wrapBin θ (some c) = ⋃ i : ℤ, cutBin θ (some (c.1,c.2-i*2^c.1)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hx,i,hi⟩; exact ⟨i,(cell_shift i).mp hi,hx⟩
  · rintro ⟨i,hi,hx⟩; exact ⟨hx,i,(cell_shift i).mpr hi⟩

theorem wrap_measurable (θ : ℝ) (c : Option (ℕ × ℤ)) : MeasurableSet (wrapBin θ c) := by
  cases c with
  | none => exact measurableSet_Ico
  | some c => rw [wrap_eq]; exact MeasurableSet.iUnion fun i => cut_measurable _ _

private theorem Ico_null {a b : ℝ} (h : volume (Ico a b) = 0) : Ico a b = ∅ := by
  rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at h
  exact Ico_eq_empty (by linarith)

private theorem cut_null (θ : ℝ) (c : Option (ℕ × ℤ)) (h : volume (cutBin θ c) = 0) :
    cutBin θ c = ∅ := by
  cases c with
  | none => exact Ico_null h
  | some c =>
    rw [cutBin, gridCell, Ico_inter_Ico] at h ⊢
    exact Ico_null h

private theorem real_null {A : Set ℝ} (hA : A ⊆ Ico 0 1) (h : volume.real A = 0) :
    volume A = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
  refine h.resolve_right ((measure_mono hA).trans_lt ?_).ne
  simp

theorem cut_empty (θ : ℝ) (c : Option (ℕ × ℤ)) (h : volume.real (cutBin θ c) = 0) :
    cutBin θ c = ∅ := by
  refine cut_null θ c (real_null ?_ h)
  cases c with
  | none => exact Subset.rfl
  | some c => exact inter_subset_right

theorem wrap_empty (θ : ℝ) (c : Option (ℕ × ℤ)) (h : volume.real (wrapBin θ c) = 0) :
    wrapBin θ c = ∅ := by
  cases c with
  | none => exact Ico_null (real_null Subset.rfl h)
  | some c =>
    have hsub : wrapBin θ (some c) ⊆ Ico 0 1 := fun x hx => And.left hx
    have h1 := real_null hsub h
    rw [wrap_eq] at h1 ⊢
    rw [measure_iUnion_null_iff] at h1
    exact iUnion_eq_empty.mpr fun i => cut_null _ _ (h1 i)

/-- Least squared error of a histogram whose bins form a partition of [0,1) into
cells of one shifted dyadic grid, cut at 0 and 1. -/
def bestCutHist (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (θ : ℝ) (S : Finset (Option (ℕ × ℤ))) (_ : IsPart (cutBin θ) S),
    ENNReal.ofReal (sqDist (hist X (cutBin θ) S) f)

/-- The same with cells wrapped around the circle. -/
def bestWrapHist (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (θ : ℝ) (S : Finset (Option (ℕ × ℤ))) (_ : IsPart (wrapBin θ) S),
    ENNReal.ofReal (sqDist (hist X (wrapBin θ) S) f)

theorem bestShift_le {g : ℝ → ℝ} {X : Fin n → ℝ} (h : KeepOrDrop θ X g)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) : bestShift f X ≤ ENNReal.ofReal (sqDist g f) :=
  iInf_le_of_le θ (iInf_le_of_le g (iInf_le_of_le h (iInf_le _ hg)))

theorem bestShift_le_cut (f : ℝ → ℝ) (X : Fin n → ℝ) : bestShift f X ≤ bestCutHist f X :=
  le_iInf fun θ => le_iInf fun _ => le_iInf fun hS =>
    bestShift_le (hist_keepOrDrop (fun c _ => cut_measurable θ c) (fun c _ => cut_empty θ c) hS
      (fun c _ => cut_laminar θ c) X) (hist_memLp (fun c _ => cut_measurable θ c) X)

theorem bestShift_le_wrap (f : ℝ → ℝ) (X : Fin n → ℝ) : bestShift f X ≤ bestWrapHist f X :=
  le_iInf fun θ => le_iInf fun _ => le_iInf fun hS =>
    bestShift_le (hist_keepOrDrop (fun c _ => wrap_measurable θ c) (fun c _ => wrap_empty θ c) hS
      (fun c _ => wrap_laminar θ c) X) (hist_memLp (fun c _ => wrap_measurable θ c) X)

/-- Any loss above `bestShift` obeys the same floor. -/
theorem shift_floor_mono (hf : H1Density f) {L : ∀ n, (Fin n → ℝ) → ℝ≥0∞}
    (h : ∀ n X, bestShift f X ≤ L n X) :
    ENNReal.ofReal (haarK * J f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, L n X ∂sampleLaw f n) atTop :=
  (shift_floor hf).trans (liminf_le_liminf (Eventually.of_forall fun n => by
    gcongr
    exact h n _))

/-- **Histograms on the best shifted grid, cut to [0,1].** -/
theorem cut_floor (hf : H1Density f) :
    ENNReal.ofReal (haarK * J f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, bestCutHist f X ∂sampleLaw f n) atTop :=
  shift_floor_mono hf fun _ => bestShift_le_cut f

/-- **Histograms on the best shifted grid, wrapped around the circle.** -/
theorem wrap_floor (hf : H1Density f) :
    ENNReal.ofReal (haarK * J f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, bestWrapHist f X ∂sampleLaw f n) atTop :=
  shift_floor_mono hf fun _ => bestShift_le_wrap f

end OracleCount.HaarRisk
