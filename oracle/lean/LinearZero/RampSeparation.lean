module

public import LinearZero.RampAttain
public import LinearZero.RampLevels
public import LinearZero.RampSuffix

/-!
# Quantitative force separation for the ramp

Minimize within the two competing compositions. If their slopes and
those of all single splices are close, then all occupied levels align
by rank. Tracing back from the right endpoint then forces the two lists
of positive increments to agree. This also handles exact ties.
-/

noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {P Q : List Knot} {e : ℝ}

/-- The minimum within a near-optimal composition is stationary at free cuts. -/
theorem minimum_of_partition (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (hp : IsPartition X P) (hl : loss ramp n P ≤ value X + e) :
    ∃ Q, Minimum X e Q ∧ composition Q = composition P := by
  obtain ⟨Q,hq,c,best⟩ := attain_composition hn inside hp
  exact ⟨Q,⟨candidate_of_fixed hn hq (fun S hs eq => best S hs (congrArg increments eq))
    ((best P hp c.symm).trans hl),best⟩,c⟩

def forceScale (n : ℕ) : ℝ := 1/(10000*(n:ℝ)^9)

theorem forceScale_pos (hn : 0 < n) : 0 < forceScale n := by
  unfold forceScale
  positivity

private theorem forceScale_small (hn : 0 < n) :
    (n:ℝ)*(2*forceScale n) < (1/(2*(n:ℝ)))^2 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h6 : 1 ≤ (n:ℝ)^6 := one_le_pow₀ hn1
  unfold forceScale
  field_simp
  linarith

/-- The two minima and their single splices at common observed knots suffice. -/
theorem local_force_separation (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (he : 0 ≤ e) (he' : e < 1/(625*(n:ℝ)^8))
    (hp : Minimum X e P) (hq : Minimum X e Q) (ne : composition P ≠ composition Q) :
    LocalSeparated X (forceScale n) P Q := by
  by_contra no
  apply ne
  apply of_aligned hn inside inj (forceScale_pos hn) le_rfl he' hp hq
  rintro u p q v w r t z rfl rfl eq pos
  exact levels_close_local hn inside inj (forceScale_pos hn) (forceScale_small hn) he no
    hp.toCandidate hq.toCandidate hp.best hq.best (hp.occupied hn) (hq.occupied hn) eq pos

/-- Two distinct compositions within `e` of the optimum yield two stationary
competitors within `2*e` whose forces differ by at least `1/(10000*n^9)` at
some labelled observation. The original placements need only be feasible. -/
theorem force_separation (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (he : 0 ≤ e) (he' : e < 1/(625*(n:ℝ)^8)) :
    Separation X e (forceScale n) := by
  rintro ⟨P,Q,hp,hq,lp,lq,ne⟩
  obtain ⟨A,hA,ca⟩ := minimum_of_partition hn inside hp lp
  obtain ⟨B,hB,cb⟩ := minimum_of_partition hn inside hq lq
  have diff : composition A ≠ composition B := by rwa [ca,cb]
  exact (local_force_separation hn inside inj he he' hA hB diff).mem_separated
    hn inside inj he hA.toCandidate hB.toCandidate

end LinearZero.GapIntegral
