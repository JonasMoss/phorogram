module

public import LinearZero.RampScan

/-!
# Finite operations in the ramp scan

Round the square-root expression by taking the integer square root of
a single integer quotient. A passing coordinate can always be replaced
by either the trial position or one of the observations, including when
the trial energy is nonpositive.
-/

@[expose] public section
namespace LinearZero.Scan
open FreeCuts Rigid

variable {n : ℕ}

/-- Integer square root computes the rounded quotient even at zero, under
Lean's totalized division. -/
theorem floor_div_sqrt {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    ⌊p / √x⌋₊ = Nat.sqrt ⌊p^2 / x⌋₊ := by
  have h (j : ℕ) : j ≤ ⌊p / √x⌋₊ ↔ j ≤ Nat.sqrt ⌊p^2 / x⌋₊ := by
    have hy : 0 ≤ p / √x := by positivity
    rw [Nat.le_floor_iff hy,Nat.le_sqrt,Nat.le_floor_iff (by positivity),Nat.cast_mul,
      ← sq,← sq_le_sq₀ (Nat.cast_nonneg j) hy,div_pow,Real.sq_sqrt hx]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem width_finite (n : ℕ) (U q : ℝ) :
    width n U q =
      if 0 ≤ q ∧ 2*q ≤ U then
        (Nat.sqrt ⌊(q/tick n)^2 / (U-2*q)⌋₊ : ℝ) * tick n
      else 0 := by
  have ht : 0 ≤ tick n := by unfold tick mesh; positivity
  unfold width down
  split
  · next h =>
      rw [div_right_comm,floor_div_sqrt (div_nonneg h.1 ht) (sub_nonneg.mpr h.2)]
  · next h =>
      push Not at h
      rcases le_total q 0 with hq|hq
      · have h0 := div_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg hq (Real.sqrt_nonneg (U-2*q))) ht
        rw [Nat.floor_of_nonpos h0,Nat.cast_zero,zero_mul]
      · simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (h hq).le)]

theorem passes_finite (X : Fin n → ℝ) (j : ℕ) (R U : ℝ) (i : ℕ) :
    passes X j R U i ↔
      let q := share n i j
      let y := R - width n U q
      ∃ z ∈ insert y (Finset.univ.image X), (z,i) ∈ allowed X ∧ z ≤ y ∧
        (U-2*q)*(y-z) ≤ mesh n := by
  let q := share n i j
  let y := R - width n U q
  constructor
  · rintro ⟨x,hx,hxy,herr⟩
    let s := (insert y (Finset.univ.image X)).filter (x ≤ ·)
    have hy : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,hxy⟩
    let z := s.min' ⟨y,hy⟩
    have hz : z ∈ s := s.min'_mem _
    have hzy : z ≤ y := s.min'_le y hy
    obtain ⟨hm,hxz⟩ := Finset.mem_filter.mp hz
    refine ⟨z,hm,⟨?_,?_⟩,hzy,?_⟩
    · apply le_trans _ hx.1
      refine Finset.card_le_card fun k hk => ?_
      simp at hk ⊢
      exact lt_of_not_ge fun he => hk.not_ge (s.min'_le _ (Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩),he⟩))
    · apply le_trans hx.2
      exact Finset.card_le_card fun k hk => by simp at hk ⊢; exact hk.trans hxz
    · rcases le_total 0 (U-2*q) with h|h
      · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hxz y) h).trans herr
      · exact (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hzy)).trans
          (by unfold mesh; positivity)
  · rintro ⟨z,_,hz⟩
    exact ⟨z,hz⟩

end LinearZero.Scan
