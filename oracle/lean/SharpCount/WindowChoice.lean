module

public import SharpCount.Window

/-! # Few chosen windows, at one sample size

At most w^16 T windows of length one are chosen after looking at the data and the curve. Cut time
into cells of length about w^8. Few cells meet a chosen window, so the constants Q are summed over
few cells, and a fourth moment controls the worst choice. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {T b t₀ t₁ w x h L : ℝ}

/-- Integers in an interval. -/
theorem card_le_length {s : Finset ℕ} (hL : 0 ≤ L) (h : ∀ j ∈ s, x ≤ (j:ℝ) ∧ (j:ℝ) ≤ x + L) :
    (s.card:ℝ) ≤ L + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  · have h1 : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) := fun j hj =>
      Finset.mem_Icc.mpr ⟨s.min'_le j hj, s.le_max' j hj⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 := (h _ (s.min'_mem hs)).1
    have h4 := (h _ (s.max'_mem hs)).2
    have h5 : s.min' hs ≤ s.max' hs := s.min'_le _ (s.max'_mem hs)
    have h6 : s.card + s.min' hs ≤ s.max' hs + 1 := by omega
    have h7 : (s.card:ℝ) + s.min' hs ≤ s.max' hs + 1 := by exact_mod_cast h6
    linarith

/-- The times in the unit windows with left ends in S. -/
def chosen (T : ℝ) (S : Finset ℝ) : Set ℝ := {t | ∃ s ∈ S, T*t ∈ Icc s (s+1)}

/-- Cells of length h that meet a chosen window. -/
theorem chosen_cells (hT : 0 < T) (hh : 0 < h) (hh1 : T*h ≤ 1) (t₀ : ℝ) (N : ℕ) (S : Finset ℝ) :
    ∃ J ⊆ Finset.range N, (J.card:ℝ) ≤ S.card*(3/(T*h)) ∧
      chosen T S ∩ Ioc t₀ (t₀+N*h) ⊆ ⋃ j ∈ J, Ioc (t₀+j*h) (t₀+j*h+h) := by
  classical
  have hTh : 0 < T*h := mul_pos hT hh
  let F (s : ℝ) := (Finset.range N).filter fun j : ℕ =>
    ∃ t, T*t ∈ Icc s (s+1) ∧ t ∈ Ioc (t₀+j*h) (t₀+j*h+h)
  refine ⟨S.biUnion F, Finset.biUnion_subset.mpr fun s _ => Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 (s : ℝ) : ((F s).card:ℝ) ≤ 3/(T*h) := by
      have h2 : ((F s).card:ℝ) ≤ (1/(T*h) + 1) + 1 := by
        refine card_le_length (x := (s/T-t₀-h)/h) (by positivity) fun j hj => ?_
        obtain ⟨-, t, ⟨h3, h4⟩, h5, h6⟩ := Finset.mem_filter.mp hj
        rw [← div_le_iff₀' hT] at h3
        rw [← le_div_iff₀' hT, add_div] at h4
        constructor
        · rw [div_le_iff₀ hh]; linarith
        · have : (s/T-t₀-h)/h + (1/(T*h) + 1) = (s/T + 1/T - t₀)/h := by field_simp; ring
          rw [this, le_div_iff₀ hh]; linarith
      refine h2.trans ?_
      rw [le_div_iff₀ hTh]
      have : (1/(T*h) + 1 + 1)*(T*h) = 1 + 2*(T*h) := by field_simp; ring
      linarith
    calc ((S.biUnion F).card:ℝ) ≤ ∑ s ∈ S, ((F s).card:ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, 3/(T*h) := Finset.sum_le_sum fun s _ => h1 s
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rintro t ⟨⟨s, hs, hst⟩, h1, h2⟩
    let y := (t-t₀)/h
    have hy : 0 < y := div_pos (by linarith) hh
    have hyt : y*h = t - t₀ := div_mul_cancel₀ _ hh.ne'
    have hc : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy
    have h3 : ((⌈y⌉₊-1 : ℕ):ℝ) = ⌈y⌉₊ - 1 := by push_cast [Nat.cast_sub hc]; ring
    have h4 : ((⌈y⌉₊-1 : ℕ):ℝ) < y := by rw [h3]; linarith [Nat.ceil_lt_add_one hy.le]
    have h5 : y ≤ ((⌈y⌉₊-1 : ℕ):ℝ) + 1 := by rw [h3]; linarith [Nat.le_ceil y]
    have h6 : t ∈ Ioc (t₀+(⌈y⌉₊-1 : ℕ)*h) (t₀+(⌈y⌉₊-1 : ℕ)*h+h) := by
      constructor <;> nlinarith
    have h7 : ⌈y⌉₊ - 1 < N := by
      have : ⌈y⌉₊ ≤ N := Nat.ceil_le.mpr (by rw [div_le_iff₀ hh]; linarith)
      omega
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr h7, t, hst, h6⟩⟩, h6⟩

/-- Either Q is small or its fourth power pays for it. -/
theorem split_fourth {Q y : ℝ} (hQ : 0 ≤ Q) (hy : 0 < y) : Q ≤ y + Q^4/y^3 := by
  by_cases h : Q ≤ y
  · linarith [show 0 ≤ Q^4/y^3 by positivity]
  · have h1 : y^3 ≤ Q^3 := pow_le_pow_left₀ hy.le (not_le.mp h).le 3
    have h2 : Q ≤ Q^4/y^3 := by
      rw [le_div_iff₀ (by positivity)]
      calc Q*y^3 ≤ Q*Q^3 := by gcongr
        _ = Q^4 := by ring
    linarith

/-- Lemma 2 summed over any choice of cells. Here R is the scale T√b of one cell, y and A are free,
and D bounds the number of chosen cells. -/
theorem choice_bound {N : Set ℝ → ℝ} (hN : SubCount N) {m : ℕ} {W : ℕ → Set ℝ} {J : Finset ℕ}
    (hJ : J ⊆ Finset.range m) {Q V e : ℕ → ℝ} {R C A y D E : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hA : 0 < A) (hy : 0 < y) (hQ : ∀ j < m, 0 ≤ Q j) (hV : ∀ j < m, 0 ≤ V j)
    (he : ∀ j < m, 0 ≤ e j) (hD : (J.card:ℝ) ≤ D) (hE : ∑ j ∈ Finset.range m, e j ≤ E)
    (hb : ∀ j < m, N (W j) ≤ R*((if e j ≤ 1 then Q j else C*A*e j) + V j/A^2)) {U : Set ℝ}
    (hU : U ⊆ ⋃ j ∈ J, W j) :
    N U ≤ R*(D*y + (∑ j ∈ Finset.range m, Q j^4)/y^3 + C*A*E +
      (∑ j ∈ Finset.range m, V j)/A^2) := by
  have hlt {j} (hj : j ∈ J) : j < m := Finset.mem_range.mp (hJ hj)
  refine (hN.mono hU).trans ((hN.biUnion _ _).trans ?_)
  have h1 (j) (hj : j ∈ J) : N (W j) ≤ R*(y + Q j^4/y^3 + C*A*e j + V j/A^2) := by
    refine (hb j (hlt hj)).trans (mul_le_mul_of_nonneg_left ?_ hR)
    have h2 := split_fourth (hQ j (hlt hj)) hy
    have h3 : 0 ≤ C*A*e j := mul_nonneg (by positivity) (he j (hlt hj))
    have h4 := hQ j (hlt hj)
    split_ifs
    · linarith
    · have : 0 ≤ y + Q j^4/y^3 := h4.trans h2
      linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hR
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum]
  have s1 : ∑ j ∈ J, Q j^4 ≤ ∑ j ∈ Finset.range m, Q j^4 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ fun i _ _ => by positivity
  have s2 : ∑ j ∈ J, V j ≤ ∑ j ∈ Finset.range m, V j :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ fun i hi _ => hV i (Finset.mem_range.mp hi)
  have s3 : ∑ j ∈ J, e j ≤ E := (Finset.sum_le_sum_of_subset_of_nonneg hJ
    fun i hi _ => he i (Finset.mem_range.mp hi)).trans hE
  gcongr

/-- Equal cells of an interval of times are disjoint. -/
theorem equal_cells (hh : 0 < h) (t₀ : ℝ) (N : ℕ) :
    DisjointIntervals t₀ (t₀+N*h) (fun j : Fin N => t₀+j*h) fun j : Fin N => t₀+j*h+h := by
  refine ⟨fun j => le_add_of_nonneg_right (by positivity), fun j => by linarith, fun j => ?_, ?_⟩
  · have : ((j:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    nlinarith
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · left
      have : ((i:ℕ):ℝ) + 1 ≤ (j:ℕ) := by exact_mod_cast h1
      nlinarith
    · right
      have : ((j:ℕ):ℝ) + 1 ≤ (i:ℕ) := by exact_mod_cast h1
      nlinarith

/-- `energy_split` for equal cells, indexed by natural numbers. -/
theorem energy_cells {u : ℝ → ℝ} {E : ℝ} (hh : 0 < h) {N : ℕ}
    (hu : HasEnergyOn u t₀ (t₀+N*h) E) :
    ∃ e : ℕ → ℝ, (∀ j < N, HasEnergyOn u (t₀+j*h) (t₀+j*h+h) (e j)) ∧
      ∑ j ∈ Finset.range N, e j ≤ E := by
  obtain ⟨e, h1, h2⟩ := energy_split hu (equal_cells hh t₀ N)
  refine ⟨fun j => if hj : j < N then e ⟨j, hj⟩ else 0, fun j hj => ?_, ?_⟩
  · simp only [dite_eq_left hj]; exact h1 ⟨j, hj⟩
  · rw [Finset.sum_range]; simpa using h2

/-- An interval of times has equal cells of length between β/2 and β, in units of 1/T. -/
theorem exists_cells {β : ℝ} (hT : 0 < T) (hβ : 0 < β) (h : β ≤ (t₁-t₀)*T) :
    ∃ (N : ℕ) (h : ℝ), 0 < h ∧ t₀ + N*h = t₁ ∧ T*h ≤ β ∧ β ≤ 2*(T*h) := by
  have h0 : 0 < (t₁-t₀)*T := hβ.trans_le h
  have hq : 1 ≤ (t₁-t₀)*T/β := by rwa [le_div_iff₀ hβ, one_mul]
  have hN : (t₁-t₀)*T/β ≤ ⌈(t₁-t₀)*T/β⌉₊ := Nat.le_ceil _
  have hN' : (⌈(t₁-t₀)*T/β⌉₊:ℝ) < (t₁-t₀)*T/β + 1 := Nat.ceil_lt_add_one (by linarith)
  set N := ⌈(t₁-t₀)*T/β⌉₊
  have hN0 : (0:ℝ) < N := by linarith
  have hd : 0 < t₁-t₀ := pos_of_mul_pos_left h0 hT.le
  refine ⟨N, (t₁-t₀)/N, by positivity, by field_simp; ring, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hN0]
    rw [div_le_iff₀ hβ] at hN; linarith
  · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hN0]
    have h1 : (N:ℝ) ≤ 2*((t₁-t₀)*T/β) := by linarith
    calc β*N ≤ β*(2*((t₁-t₀)*T/β)) := by gcongr
      _ = _ := by field_simp

end OracleCount.SharpCount
