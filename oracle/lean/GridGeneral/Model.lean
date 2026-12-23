module

public import GridGeneral.Basic

/-! # Least cost chains between two sites

Everything here is deterministic: c is any matrix of costs.

* `optBetween_cross`: an optimal chain passes a site or jumps over it.
* `Forced.mid`: an optimal chain on at most M cells passes every M-forced site.
* `not_through_around`: the events `Through` and `Around` exclude each other.
* `isOpen_through`, `isOpen_around`: both are open conditions on the costs. -/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {c c' : ℕ → ℕ → ℝ} {p q e i j M o R d₁ d₂ : ℕ}

/-! ### Chains between two sites -/

theorem optBetween_self (c : ℕ → ℕ → ℝ) (p : ℕ) : optBetween c p p = 0 := by
  rw [optBetween, Nat.sub_self, opt_zero]

theorem optBetween_add (c : ℕ → ℕ → ℝ) (h1 : p ≤ e) (h2 : e ≤ q) :
    optBetween c p q ≤ optBetween c p e + optBetween c e q := by
  have h := opt_add (fun a b => c (p+a) (p+b)) (e-p) (q-e)
  unfold optBetween
  rw [show q - p = e - p + (q - e) by omega]
  refine h.trans_eq ?_
  simp only [← add_assoc, Nat.add_sub_cancel' h1]

theorem optBetween_le_one (c : ℕ → ℕ → ℝ) (h : p < q) : optBetween c p q ≤ c p q := by
  have := opt_le_one (fun a b => c (p+a) (p+b)) (Nat.sub_pos_of_lt h)
  simpa only [optBetween, add_zero, Nat.add_sub_cancel' h.le] using this

theorem optBetween_last (c : ℕ → ℕ → ℝ) (h : p < q) :
    ∃ i, p ≤ i ∧ i < q ∧ optBetween c p q = optBetween c p i + c i q := by
  obtain ⟨i, hi, he⟩ := opt_eq (fun a b => c (p+a) (p+b)) (Nat.sub_pos_of_lt h)
  refine ⟨p+i, by omega, by omega, ?_⟩
  rw [optBetween, he, optBetween, Nat.add_sub_cancel_left, Nat.add_sub_cancel' h.le]

/-- A chain with a given step is not better than the optimum. -/
theorem optBetween_jump (c : ℕ → ℕ → ℝ) (h1 : p ≤ i) (h2 : i < j) (h3 : j ≤ q) :
    optBetween c p q ≤ optBetween c p i + c i j + optBetween c j q := by
  linarith [optBetween_add c (h1.trans h2.le) h3, optBetween_add c h1 h2.le,
    optBetween_le_one c h2]

/-- An optimal chain passes the site e or has a step that jumps over it. -/
theorem optBetween_cross (c : ℕ → ℕ → ℝ) (h1 : p ≤ e) (h2 : e ≤ q) :
    optBetween c p q = optBetween c p e + optBetween c e q ∨
      ∃ i j, p ≤ i ∧ i < e ∧ e < j ∧ j ≤ q ∧
        optBetween c p q = optBetween c p i + c i j + optBetween c j q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases h2.eq_or_lt with rfl | h2
    · left; rw [optBetween_self, add_zero]
    obtain ⟨i, h3, h4, h5⟩ := optBetween_last c (h1.trans_lt h2)
    rcases lt_or_ge i e with h | h
    · exact Or.inr ⟨i, q, h3, h, h2, le_rfl, by rw [h5, optBetween_self, add_zero]⟩
    have h6 := optBetween_add c h h4.le
    have h7 := optBetween_le_one c h4
    rcases ih i h4 h with h8 | ⟨a, b, ha, hae, hb, hbi, h8⟩
    · left
      exact le_antisymm (optBetween_add c h1 h2.le) (by linarith)
    · refine Or.inr ⟨a, b, ha, hae, hb, hbi.trans h4.le, le_antisymm
        (optBetween_jump c ha (hae.trans hb) (hbi.trans h4.le)) ?_⟩
      linarith [optBetween_add c hbi h4.le]

/-- An optimal chain has a first step. -/
theorem optBetween_first (c : ℕ → ℕ → ℝ) (h : p < q) :
    ∃ j, p < j ∧ j ≤ q ∧ optBetween c p q = c p j + optBetween c j q := by
  rcases optBetween_cross c (Nat.le_succ p) h with h1 | ⟨i, j, h1, h2, h3, h4, h5⟩
  · refine ⟨p+1, by omega, h, ?_⟩
    obtain ⟨i, h2, h3, h4⟩ := optBetween_last c (Nat.lt_succ_self p)
    obtain rfl : i = p := by omega
    rw [h1, h4, optBetween_self, zero_add]
  · obtain rfl : i = p := by omega
    exact ⟨j, by omega, h4, by rw [h5, optBetween_self, zero_add]⟩

/-! ### Forced sites -/

/-- An optimal chain on at most M cells passes every M-forced site. -/
theorem Forced.mid (h : Forced c M e) (h1 : p ≤ e) (h2 : e ≤ q) (hM : q ≤ p + M) :
    optBetween c p q = optBetween c p e + optBetween c e q := by
  rcases optBetween_cross c h1 h2 with h3 | ⟨i, j, hi, hie, hj, hjq, h3⟩
  · exact h3
  have h4 := h i j hie hj (by omega) (by omega)
  linarith [optBetween_add c (hi.trans hie.le) (hj.le.trans hjq), optBetween_add c hi hie.le,
    optBetween_add c hj.le hjq, optBetween_le_one c hie, optBetween_le_one c hj,
    optBetween_add c h1 h2]

/-- If all jumps over o are worse, the optimal chains pass o. -/
theorem mid_of_jumps (h1 : d₁ ≤ o) (h2 : o ≤ d₂)
    (h : ∀ i j, d₁ ≤ i → i < o → o < j → j ≤ d₂ →
      optBetween c d₁ d₂ < optBetween c d₁ i + c i j + optBetween c j d₂) :
    optBetween c d₁ d₂ = optBetween c d₁ o + optBetween c o d₂ := by
  rcases optBetween_cross c h1 h2 with h3 | ⟨i, j, hi, hie, hj, hjq, h3⟩
  · exact h3
  · exact absurd h3 (h i j hi hie hj hjq).ne

/-- The two events exclude each other. All windows have at most 2R ≤ R² cells. -/
theorem not_through_around (hR : 2 ≤ R) (h : Through c o R) (h' : Around c o R) : False := by
  obtain ⟨d₁, d₂, a1, a2, a3, a4, F1, F2, hT⟩ := h
  obtain ⟨e₁, e₂, b1, b2, b3, b4, E1, E2, hA⟩ := h'
  have hM : 2 * R ≤ R^2 := by nlinarith
  have hT := mid_of_jumps a1.le a2.le hT
  set p := min d₁ e₁
  set q := max d₂ e₂
  have p1 : p ≤ d₁ := min_le_left _ _
  have p2 : p ≤ e₁ := min_le_right _ _
  have p3 : o ≤ p + R := by omega
  have q1 : d₂ ≤ q := le_max_left _ _
  have q2 : e₂ ≤ q := le_max_right _ _
  have q3 : q ≤ o + R := max_le a4 b4
  have h1 := F1.mid p1 (a1.le.trans (a2.le.trans q1)) (by omega)
  have h2 := F2.mid (a1.le.trans a2.le) q1 (by omega)
  have h3 := E1.mid p2 (b1.le.trans (b2.le.trans q2)) (by omega)
  have h4 := E2.mid (b1.le.trans b2.le) q2 (by omega)
  have h5 := E1.mid p2 b1.le (by omega)
  have h6 := E2.mid b2.le q2 (by omega)
  linarith [optBetween_add c p1 a1.le, optBetween_add c a2.le q1]

/-- If o itself is forced, every jump over it is worse. -/
theorem through_of_forced (hR : 2 ≤ R) (h : Forced c (R^2) o) (h1 : d₁ < o) (h2 : o < d₂)
    (h3 : o ≤ d₁ + R) (h4 : d₂ ≤ o + R) (F1 : Forced c (R^2) d₁) (F2 : Forced c (R^2) d₂) :
    Through c o R := by
  have hM : 2 * R ≤ R^2 := by nlinarith
  refine ⟨d₁, d₂, h1, h2, h3, h4, F1, F2, fun i j a1 a2 a3 a4 => ?_⟩
  have h5 := h i j a2 a3 (by omega) (by omega)
  linarith [optBetween_add c (a1.trans a2.le) (a3.le.trans a4), optBetween_add c a1 a2.le,
    optBetween_add c a3.le a4, optBetween_le_one c a2, optBetween_le_one c a3]

/-- Without a tie one of the two events holds, once there are forced sites on both sides. -/
theorem through_or_around (h1 : d₁ < o) (h2 : o < d₂) (h3 : o ≤ d₁ + R) (h4 : d₂ ≤ o + R)
    (F1 : Forced c (R^2) d₁) (F2 : Forced c (R^2) d₂)
    (hne : ∀ i j, d₁ ≤ i → i < o → o < j → j ≤ d₂ → optBetween c d₁ o + optBetween c o d₂ ≠
      optBetween c d₁ i + c i j + optBetween c j d₂) : Through c o R ∨ Around c o R := by
  rcases (optBetween_add c h1.le h2.le).lt_or_eq with h | h
  · exact Or.inr ⟨d₁, d₂, h1, h2, h3, h4, F1, F2, h⟩
  · refine Or.inl ⟨d₁, d₂, h1, h2, h3, h4, F1, F2, fun i j a1 a2 a3 a4 => ?_⟩
    exact (optBetween_jump c a1 (a2.trans a3) a4).lt_of_ne (h ▸ hne i j a1 a2 a3 a4)

/-! ### The events are open and depend on finitely many costs -/

theorem optBetween_continuous (p q : ℕ) : Continuous fun c : ℕ → ℕ → ℝ => optBetween c p q :=
  opt_continuous (c := fun (c : ℕ → ℕ → ℝ) a b => c (p+a) (p+b)) (fun _ _ => by fun_prop) _

theorem isOpen_forced (M e : ℕ) : IsOpen {c : ℕ → ℕ → ℝ | Forced c M e} := by
  have h : {c : ℕ → ℕ → ℝ | Forced c M e} = ⋂ i ∈ Finset.range e, ⋂ j ∈ Finset.range (e+M+1),
      {c | e < j → e ≤ i + M → c i e + c e j < c i j} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, Forced]
    exact ⟨fun h i hi j hj h1 h2 => h i j hi h1 h2 (by omega),
      fun h i j hi h1 h2 h3 => h i hi j (by omega) h1 h2⟩
  rw [h]
  refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => ?_
  by_cases h : e < j ∧ e ≤ i + M
  · simp only [h.1, h.2, forall_const]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  · convert isOpen_univ using 1
    ext c
    exact iff_of_true (fun h1 h2 => absurd ⟨h1, h2⟩ h) trivial

theorem isOpen_through (o R : ℕ) : IsOpen {c : ℕ → ℕ → ℝ | Through c o R} := by
  simp only [Through, ofPred_exists]
  refine isOpen_iUnion fun d₁ => isOpen_iUnion fun d₂ => ?_
  by_cases h : d₁ < o ∧ o < d₂ ∧ o ≤ d₁ + R ∧ d₂ ≤ o + R
  · simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, true_and]
    refine (isOpen_forced _ _).and ((isOpen_forced _ _).and ?_)
    have h1 : {c : ℕ → ℕ → ℝ | ∀ i j, d₁ ≤ i → i < o → o < j → j ≤ d₂ →
        optBetween c d₁ d₂ < optBetween c d₁ i + c i j + optBetween c j d₂} =
        ⋂ i ∈ Finset.range o, ⋂ j ∈ Finset.range (d₂+1), {c | d₁ ≤ i → o < j →
          optBetween c d₁ d₂ < optBetween c d₁ i + c i j + optBetween c j d₂} := by
      ext c
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range]
      exact ⟨fun h i hi j hj a b => h i j a hi b (by omega),
        fun h i j a hi b hj => h i hi j (by omega) a b⟩
    rw [h1]
    refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => ?_
    by_cases h : d₁ ≤ i ∧ o < j
    · simp only [h.1, h.2, forall_const]
      exact isOpen_lt (optBetween_continuous _ _)
        (((optBetween_continuous _ _).add (by fun_prop)).add (optBetween_continuous _ _))
    · convert isOpen_univ using 1
      ext c
      exact iff_of_true (fun h1 h2 => absurd ⟨h1, h2⟩ h) trivial
  · convert isOpen_empty using 1
    ext c
    exact iff_of_false (fun ⟨h1, h2, h3, h4, _⟩ => h ⟨h1, h2, h3, h4⟩) id

theorem isOpen_around (o R : ℕ) : IsOpen {c : ℕ → ℕ → ℝ | Around c o R} := by
  simp only [Around, ofPred_exists]
  refine isOpen_iUnion fun d₁ => isOpen_iUnion fun d₂ => ?_
  by_cases h : d₁ < o ∧ o < d₂ ∧ o ≤ d₁ + R ∧ d₂ ≤ o + R
  · simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, true_and]
    exact (isOpen_forced _ _).and ((isOpen_forced _ _).and
      (isOpen_lt (optBetween_continuous _ _)
        ((optBetween_continuous _ _).add (optBetween_continuous _ _))))
  · convert isOpen_empty using 1
    ext c
    exact iff_of_false (fun ⟨h1, h2, h3, h4, _⟩ => h ⟨h1, h2, h3, h4⟩) id

section congr
variable {L : ℕ} {r : ℝ}

theorem optBetween_congr (h : ∀ i j, i < j → j ≤ L → c i j = r * c' i j) (hr : 0 ≤ r)
    (hpq : p ≤ q) (hq : q ≤ L) : optBetween c p q = r * optBetween c' p q := by
  unfold optBetween
  rw [← opt_smul _ hr]
  exact opt_congr fun i j h1 h2 => h _ _ (by omega) (by omega)

theorem Forced.congr (h : ∀ i j, i < j → j ≤ L → c i j = r * c' i j) (hr : 0 < r)
    (hL : e + M ≤ L) (hF : Forced c' M e) : Forced c M e := by
  intro i j h1 h2 h3 h4
  rw [h i e h1 (by omega), h e j h2 (by omega), h i j (h1.trans h2) (by omega), ← mul_add]
  exact mul_lt_mul_of_pos_left (hF i j h1 h2 h3 h4) hr

/-- The events only see the costs up to L, and only up to a positive factor. -/
theorem Through.congr (h : ∀ i j, i < j → j ≤ L → c i j = r * c' i j) (hr : 0 < r)
    (hL : o + R + R^2 ≤ L) (hT : Through c' o R) : Through c o R := by
  obtain ⟨d₁, d₂, a1, a2, a3, a4, F1, F2, h1⟩ := hT
  refine ⟨d₁, d₂, a1, a2, a3, a4, F1.congr h hr (by omega), F2.congr h hr (by omega),
    fun i j b1 b2 b3 b4 => ?_⟩
  rw [optBetween_congr h hr.le (by omega) (by omega), optBetween_congr h hr.le b1 (by omega),
    h i j (by omega) (by omega), optBetween_congr h hr.le b4 (by omega), ← mul_add, ← mul_add]
  exact mul_lt_mul_of_pos_left (h1 i j b1 b2 b3 b4) hr

theorem Around.congr (h : ∀ i j, i < j → j ≤ L → c i j = r * c' i j) (hr : 0 < r)
    (hL : o + R + R^2 ≤ L) (hT : Around c' o R) : Around c o R := by
  obtain ⟨d₁, d₂, a1, a2, a3, a4, F1, F2, h1⟩ := hT
  refine ⟨d₁, d₂, a1, a2, a3, a4, F1.congr h hr (by omega), F2.congr h hr (by omega), ?_⟩
  rw [optBetween_congr h hr.le (by omega) (by omega), optBetween_congr h hr.le a1.le (by omega),
    optBetween_congr h hr.le a2.le (by omega), ← mul_add]
  exact mul_lt_mul_of_pos_left h1 hr

end congr

end OracleCount.GridGeneral
