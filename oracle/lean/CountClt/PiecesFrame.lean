module

public import CountClt.PiecesFill
import Mathlib.Tactic

/-! # The frame of the zones

For Lemma 9 of `oracle/notes/clt-class-lean.md`. The ends of the zones around the critical points
and the two cuts q₁, q₂ divide [0,1] into at most 2|Z|+3 gaps (`exists_frame`). Each gap is a zone,
or all its points have distance at least ϑ from Z. The bound for the number of gaps does not depend
on ϑ. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {Z : Finset ℝ} {ϑ q₁ q₂ : ℝ} {N i₁ i₂ : ℕ} {s : ℕ → ℝ}

/-- The points of a finite set in their order, from 0 to 1. -/
theorem exists_sorted {C : Finset ℝ} (c0 : (0:ℝ) ∈ C) (c1 : (1:ℝ) ∈ C)
    (unit : ∀ c ∈ C, c ∈ Icc (0:ℝ) 1) : ∃ (N : ℕ) (s : ℕ → ℝ), N + 1 = C.card ∧ s 0 = 0 ∧ s N = 1 ∧
      (∀ i j, i < j → j ≤ N → s i < s j) ∧ (∀ i ≤ N, s i ∈ C) ∧ (∀ c ∈ C, ∃ i ≤ N, s i = c) ∧
      ∀ c ∈ C, ∀ i < N, s i < c → c < s (i+1) → False := by
  classical
  let e := C.orderEmbOfFin rfl
  have eC (k : Fin C.card) : e k ∈ C := C.orderEmbOfFin_mem rfl k
  have ex {c : ℝ} (hc : c ∈ C) : ∃ k, e k = c := by
    have : c ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hc
    exact this
  have hcard : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨0, c0, 1, c1, zero_ne_one⟩
  let s (i : ℕ) : ℝ := if h : i < C.card then e ⟨i, h⟩ else 1
  have es (k : Fin C.card) : s k = e k := by simp only [s, k.2, dite_true]
  have sC (i : ℕ) (hi : i ≤ C.card-1) : s i ∈ C := by
    rw [show s i = e ⟨i, by omega⟩ from es ⟨i, by omega⟩]; exact eC _
  have slt (i j : ℕ) (hij : i < j) (hj : j ≤ C.card-1) : s i < s j := by
    rw [show s i = e ⟨i, by omega⟩ from es ⟨i, by omega⟩,
      show s j = e ⟨j, by omega⟩ from es ⟨j, by omega⟩]
    exact e.strictMono hij
  have ex' (c : ℝ) (hc : c ∈ C) : ∃ i ≤ C.card-1, s i = c := by
    obtain ⟨k, hk⟩ := ex hc
    exact ⟨k, by omega, (es k).trans hk⟩
  refine ⟨C.card-1, s, by omega, ?_, ?_, slt, sC, ex', fun c hc i hi h2 h3 => ?_⟩
  · obtain ⟨k, hk, h1⟩ := ex' 0 c0
    rcases Nat.eq_zero_or_pos k with h2 | h2
    · rw [← h1, h2]
    · have h3 := slt 0 k h2 hk
      rw [h1] at h3
      exact absurd (unit _ (sC 0 (by omega))).1 h3.not_ge
  · obtain ⟨k, hk, h1⟩ := ex' 1 c1
    rcases hk.eq_or_lt with h2 | h2
    · rw [← h1, h2]
    · have h3 := slt k _ h2 le_rfl
      rw [h1] at h3
      exact absurd (unit _ (sC _ le_rfl)).2 h3.not_ge
  · obtain ⟨k, hk, rfl⟩ := ex' c hc
    rcases Nat.lt_or_ge i k with h4 | h4
    · rcases (Nat.succ_le_of_lt h4).eq_or_lt with h5 | h5
      · rw [← h5] at h3; exact lt_irrefl _ h3
      · exact lt_asymm h3 (slt _ _ h5 hk)
    · rcases h4.eq_or_lt with h5 | h5
      · rw [h5] at h2; exact lt_irrefl _ h2
      · exact lt_asymm h2 (slt _ _ h5 (by omega))

/-- The points s 0 < … < s N divide [0,1] into zones and gaps away from Z. The cuts q₁ and q₂ are
among the points. -/
structure Frame (Z : Finset ℝ) (ϑ q₁ q₂ : ℝ) (N i₁ i₂ : ℕ) (s : ℕ → ℝ) : Prop where
  zero : s 0 = 0
  one : s N = 1
  lt : ∀ i < N, s i < s (i+1)
  cut1 : s i₁ = q₁
  cut2 : s i₂ = q₂
  le12 : i₁ ≤ i₂
  le2 : i₂ ≤ N
  zone : ∀ i < N, (∃ z ∈ Z, s i = zl z ϑ ∧ s (i+1) = zr z ϑ) ∨ Icc (s i) (s (i+1)) ⊆ off Z ϑ
  out : ∀ i, 0 < i → i < N → s i ∉ Z

theorem Frame.mono (h : Frame Z ϑ q₁ q₂ N i₁ i₂ s) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    s i ≤ s j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.lt j (by omega)).le

theorem Frame.mem (h : Frame Z ϑ q₁ q₂ N i₁ i₂ s) {j : ℕ} (hj : j ≤ N) : s j ∈ Icc (0:ℝ) 1 :=
  ⟨h.zero ▸ h.mono (Nat.zero_le j) hj, h.one ▸ h.mono hj le_rfl⟩

/-- **The frame.** The zones are disjoint, and q₁ and q₂ are not in the zones. -/
theorem exists_frame (hϑ : 0 < ϑ) (hZ : ∀ z ∈ Z, z ∈ Icc (0:ℝ) 1)
    (hsep : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2*ϑ < |z - z'|) (h0 : 0 < q₁) (h12 : q₁ < q₂) (h1 : q₂ < 1)
    (hq1 : q₁ ∈ off Z ϑ) (hq2 : q₂ ∈ off Z ϑ) :
    ∃ (N i₁ i₂ : ℕ) (s : ℕ → ℝ), N ≤ 2*Z.card+3 ∧ Frame Z ϑ q₁ q₂ N i₁ i₂ s := by
  classical
  let C : Finset ℝ := {0, 1, q₁, q₂} ∪ (Z.image (fun z => zl z ϑ) ∪ Z.image fun z => zr z ϑ)
  have memC {c : ℝ} (hc : c ∈ C) : (c = 0 ∨ c = 1 ∨ c = q₁ ∨ c = q₂) ∨
      (∃ z ∈ Z, zl z ϑ = c) ∨ ∃ z ∈ Z, zr z ϑ = c := by
    simpa only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] using hc
  have c0 : (0:ℝ) ∈ C := by simp [C]
  have c1 : (1:ℝ) ∈ C := by simp [C]
  have cq1 : q₁ ∈ C := by simp [C]
  have cq2 : q₂ ∈ C := by simp [C]
  have cl {z : ℝ} (hz : z ∈ Z) : zl z ϑ ∈ C :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  have cr {z : ℝ} (hz : z ∈ Z) : zr z ϑ ∈ C :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  have unit {c : ℝ} (hc : c ∈ C) : c ∈ Icc (0:ℝ) 1 := by
    rcases memC hc with (h | h | h | h) | ⟨z, hz, h⟩ | ⟨z, hz, h⟩
    · simp [h]
    · simp [h]
    · rw [h]; exact ⟨h0.le, (h12.trans h1).le⟩
    · rw [h]; exact ⟨(h0.trans h12).le, h1.le⟩
    · rw [← h]; exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hZ z hz).2])⟩
    · rw [← h]; exact ⟨le_min zero_le_one (by linarith [(hZ z hz).1]), min_le_left _ _⟩
  -- no point of C is inside of a zone
  have free {c z : ℝ} (hc : c ∈ C) (hz : z ∈ Z) (hl : zl z ϑ < c) (hr : c < zr z ϑ) : False := by
    have l0 : 0 ≤ zl z ϑ := le_max_left _ _
    have l1 : z - ϑ ≤ zl z ϑ := le_max_right _ _
    have r0 : zr z ϑ ≤ 1 := min_le_left _ _
    have r1 : zr z ϑ ≤ z + ϑ := min_le_right _ _
    have qq {q : ℝ} (hq : q ∈ off Z ϑ) (e : c = q) : False := by
      have := hq z hz
      rw [← e] at this
      exact this.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rcases memC hc with (h | h | h | h) | ⟨z', hz', h⟩ | ⟨z', hz', h⟩
    · linarith
    · linarith
    · exact qq hq1 h
    · exact qq hq2 h
    · rcases eq_or_ne z z' with rfl | hne
      · linarith
      rcases lt_abs.mp (hsep z hz z' hz' hne) with h2 | h2
      · have : zl z' ϑ ≤ zl z ϑ := max_le_max le_rfl (by linarith)
        linarith
      · have : z' - ϑ ≤ zl z' ϑ := le_max_right _ _
        linarith
    · rcases eq_or_ne z z' with rfl | hne
      · linarith
      rcases lt_abs.mp (hsep z hz z' hz' hne) with h2 | h2
      · have : zr z' ϑ ≤ z' + ϑ := min_le_right _ _
        linarith
      · have : zr z ϑ ≤ zr z' ϑ := min_le_min le_rfl (by linarith)
        linarith
  obtain ⟨M, s, hM, s0, s1, slt, sC, ex, nb⟩ := exists_sorted c0 c1 fun c hc => unit hc
  obtain ⟨k₁, l₁, hk₁⟩ := ex q₁ cq1
  obtain ⟨k₂, l₂, hk₂⟩ := ex q₂ cq2
  refine ⟨M, k₁, k₂, s, ?_, s0, s1, fun i hi => slt i (i+1) i.lt_succ_self hi, hk₁, hk₂, ?_, l₂,
    fun i hi => ?_, fun i hi0 hi hmem => ?_⟩
  · have h2 : C.card ≤ 4 + (Z.card + Z.card) :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_four
        ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)))
    omega
  · by_contra! h2
    have := slt _ _ h2 l₁
    rw [hk₁, hk₂] at this
    exact lt_asymm h12 this
  · by_cases h2 : ∃ z ∈ Z, ∃ t ∈ Ioo (s i) (s (i+1)), |t - z| < ϑ
    · obtain ⟨z, hz, t, ht, h3⟩ := h2
      obtain ⟨h4, h5⟩ := abs_lt.mp h3
      have a1 := (unit (sC i (by omega))).1
      have a2 := (unit (sC (i+1) hi)).2
      have h6 : zl z ϑ < t := max_lt (a1.trans_lt ht.1) (by linarith)
      have h7 : t < zr z ϑ := lt_min (ht.2.trans_le a2) (by linarith)
      have h8 : zl z ϑ ≤ s i := by
        by_contra! h9; exact nb _ (cl hz) i hi h9 (h6.trans ht.2)
      have h9 : s (i+1) ≤ zr z ϑ := by
        by_contra! h9; exact nb _ (cr hz) i hi (ht.1.trans h7) h9
      refine .inl ⟨z, hz, le_antisymm ?_ h8, le_antisymm h9 ?_⟩
      · by_contra! h10; exact free (sC i (by omega)) hz h10 (ht.1.trans h7)
      · by_contra! h10; exact free (sC (i+1) hi) hz (h6.trans ht.2) h10
    · push Not at h2
      refine .inr fun t ht z hz => ?_
      have h3 : Icc (s i) (s (i+1)) ⊆ {t | ϑ ≤ |t - z|} := by
        rw [← closure_Ioo (slt i (i+1) i.lt_succ_self hi).ne]
        exact closure_minimal (fun t ht => h2 z hz t ht)
          (isClosed_le continuous_const (by fun_prop))
      exact h3 ht
  · have a1 : 0 < s i := s0 ▸ slt 0 i hi0 hi.le
    have a2 : s i < 1 := s1 ▸ slt i M hi le_rfl
    exact free (sC i (by omega)) hmem (max_lt a1 (by linarith)) (lt_min a2 (by linarith))

end OracleCount.CLT
