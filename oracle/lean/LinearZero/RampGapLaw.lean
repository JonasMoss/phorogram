module

public import LinearZero.RampGapMeasure
public import LinearZero.RampGapCurvature
public import FreeCuts.WiggleLaw
public import FreeCuts.BalanceNull
public import FreeCuts.Exists

/-!
# The finite-difference test for the ramp value function

Use the measurable infimum over rational knots for the reduced loss. On distinct
inputs, this agrees with every optimal real placement. The additive constant
`4 / 3` in the integrated squared error cancels in all second differences.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts

variable {s a b M : ℝ} {n : ℕ}

/-- A measurable version of the ramp value, omitting the fixed term `4 / 3`. -/
def value (X : Fin n → ℝ) : ℝ := (least ramp X).toReal

theorem measurable_value : Measurable (value (n := n)) := (measurable_least ramp).ereal_toReal

theorem value_eq {X : Fin n → ℝ} {P : List Knot}
    (hX : Function.Injective X) (h : IsOptimal ramp X P) : value X = loss ramp n P := by
  rw [value, le_antisymm (h.1.least_le ramp_density.integrable hX) h.le_least, EReal.toReal_coe]

private abbrev put (i : Fin (n+1)) (Y : Fin n → ℝ) (t : ℝ) : Fin (n+1) → ℝ :=
  i.insertNth (α := fun _ => ℝ) t Y

variable {l r : ℝ} {i : Fin (n+1)} {Y : Fin n → ℝ}

private theorem put_injective (hy : Function.Injective Y) (hno : ∀ j, Y j ∉ Ioo l r)
    {x : ℝ} (hx : x ∈ Ioo l r) : Function.Injective (put i Y x) := by
  intro j k
  cases j using Fin.succAboveCases i <;> cases k using Fin.succAboveCases i <;>
    simp only [put, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  · exact fun _ => trivial
  · exact fun e => False.elim (hno _ (e ▸ hx))
  · exact fun e => False.elim (hno _ (e.symm ▸ hx))
  · exact fun e => congrArg _ (hy e)

private theorem put_order (hno : ∀ j, Y j ∉ Ioo l r) {x y : ℝ}
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (j k : Fin (n+1)) :
    put i Y x j < put i Y x k ↔ put i Y y j < put i Y y k := by
  have hcmp (a : Fin n) : (x < Y a ↔ y < Y a) ∧ (Y a < x ↔ Y a < y) := by
    rcases hx with ⟨hx₁,hx₂⟩
    rcases hy with ⟨hy₁,hy₂⟩
    rcases le_or_gt (Y a) l with hl|hl
    · simp [show ¬ x < Y a by linarith, show ¬ y < Y a by linarith,
        show Y a < x by linarith, show Y a < y by linarith]
    · have hr : r ≤ Y a := le_of_not_gt (fun h => hno a ⟨hl,h⟩)
      simp [show x < Y a by linarith, show y < Y a by linarith,
        show ¬ Y a < x by linarith, show ¬ Y a < y by linarith]
  cases j using Fin.succAboveCases i <;> cases k using Fin.succAboveCases i <;> simp [put]
  · exact (hcmp _).1
  · exact (hcmp _).2

private theorem put_bound {x y : ℝ} (h : |x-y| ≤ s) (j : Fin (n+1)) :
    |put i Y x j - put i Y y j| ≤ s := by
  cases j using Fin.succAboveCases i <;> simp [put, h, (abs_nonneg _).trans h]

private theorem put_optimal (hl : 0 ≤ l) (hr : r ≤ 1)
    (hy : ∀ j, Y j ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo l r) :
    (∀ j, put i Y x j ∈ Ioo (0 : ℝ) 1) ∧ ∃ P, IsOptimal ramp (put i Y x) P := by
  have h : ∀ j, put i Y x j ∈ Ioo (0 : ℝ) 1 := by
    intro j
    cases j using Fin.succAboveCases i <;>
      simp only [put, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    · exact ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩
    · exact hy _
  exact ⟨h, exists_optimal ramp_density (Nat.succ_pos _) (fun j => Ioo_subset_Icc_self (h j))⟩

theorem slice_lipschitz (i : Fin (n+1)) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hinj : Function.Injective Y) (hy : ∀ j, Y j ∈ Ioo (0 : ℝ) 1) (hno : ∀ j, Y j ∉ Ioo l r)
    {x y : ℝ} (hx : x ∈ Ioo l r) (hy' : y ∈ Ioo l r) :
    |slice value i Y x - slice value i Y y| ≤ 256 * ((n+1 : ℕ) : ℝ)^3 * |x-y| := by
  obtain ⟨hx₁,P,hP⟩ := put_optimal (i := i) hl hr hy hx
  obtain ⟨hy₁,Q,hQ⟩ := put_optimal (i := i) hl hr hy hy'
  change |value (put i Y x) - value (put i Y y)| ≤ _
  rw [value_eq (put_injective hinj hno hx) hP, value_eq (put_injective hinj hno hy') hQ]
  exact GapMove.lipschitz (Nat.succ_pos _) hQ hP hy₁ hx₁ (put_order hno hy' hx) (put_bound le_rfl)


/-- The regularity hypotheses of `product_probability` hold on every gap of
every distinct interior tuple of fixed observations. -/
theorem slice_regular (i : Fin (n+1)) (hs : 0 < s)
    (hsmall : s ≤ 1/(16*((n+1 : ℕ) : ℝ)^2))
    (hinj : Function.Injective Y) (hy : ∀ j, Y j ∈ Ioo (0 : ℝ) 1) :
    SliceRegular value s (4096*((n+1 : ℕ) : ℝ)^5) (256*((n+1 : ℕ) : ℝ)^3) i Y := by
  intro l r hl _ hr hno
  refine ⟨fun _ hx _ hy' => slice_lipschitz i hl hr hinj hy hno hx hy', ?_⟩
  rintro x ⟨hx₁,hx₂⟩
  have hx : x ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have hp : x+s ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have hm : x-s ∈ Ioo l r := ⟨by linarith, by linarith⟩
  obtain ⟨hu,P,hP⟩ := put_optimal (i := i) hl hr hy hx
  obtain ⟨hv,Q,hQ⟩ := put_optimal (i := i) hl hr hy hp
  obtain ⟨hw,R,hR⟩ := put_optimal (i := i) hl hr hy hm
  change value (put i Y (x+s)) + value (put i Y (x-s)) - 2 * value (put i Y x) ≤ _
  rw [value_eq (put_injective hinj hno hp) hQ, value_eq (put_injective hinj hno hm) hR,
    value_eq (put_injective hinj hno hx) hP]
  have hit (j : Fin (n+1)) :
      put i Y (x+s) j + put i Y (x-s) j = 2 * put i Y x j := by
    cases j using Fin.succAboveCases i <;> simp [put] <;> ring
  have disp : |x+s-x| ≤ s := by simp [abs_of_pos hs]
  exact GapMove.curvature (Nat.succ_pos _) hP hQ hR hu hv hw (put_order hno hx hp)
    (put_order hno hx hm) (put_bound disp) hit hsmall

/-- Probability of a short spacing or a low second difference of the *actual*
ramp optimum under any bounded iid sampling density. The statement involves
no quantification over competing compositions. -/
theorem test_probability {p : ℝ → ℝ} (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M)
    (hs : 0 < s) (ha : 0 < a) (hb : s ≤ b) (hsmall : s ≤ 1/(16*(n:ℝ)^2)) :
    sampleLaw p n (⋃ i, bad value s a b i) ≤ ENNReal.ofReal
      ((n:ℝ) * M * (2 * n * b + 8 * (4096*(n:ℝ)^5 + n*(256*(n:ℝ)^3)) * s / a)) := by
  cases n with
  | zero => simp
  | succ n =>
    have := hp.isProbabilityMeasure
    have hsupp : obsLaw p (Icc 0 1)ᶜ = 0 := by
      apply (ae_iff (p := fun x : ℝ => x ∈ Icc (0 : ℝ) 1)).mp
      filter_upwards [hp.obs_ae 1] with x hx using Ioo_subset_Icc_self hx.1
    have hreg (i : Fin (n+1)) : ∀ᵐ Y ∂sampleLaw p n,
        SliceRegular value s (4096*((n+1 : ℕ) : ℝ)^5) (256*((n+1 : ℕ) : ℝ)^3) i Y := by
      filter_upwards [ae_injective p n, hp.sample_ae n] with Y hY hI
      exact slice_regular i hs hsmall hY hI.1
    have h := product_probability hs ha (by positivity : 0 ≤ 4096*((n+1 : ℕ) : ℝ)^5)
      (by positivity : 0 ≤ 256*((n+1 : ℕ) : ℝ)^3) hb hM measurable_value
      (fun _ : Fin (n+1) => obsLaw p) (fun _ => hsupp) (fun _ => bounded_density hden)
      hreg (Set.Subset.refl _)
    simpa only [Nat.cast_succ, sampleLaw, obsLaw] using h

/-- In particular the ramp's sampling density is bounded by two. -/
theorem ramp_test_probability (hs : 0 < s) (ha : 0 < a) (hb : s ≤ b)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) :
    sampleLaw ramp n (⋃ i, bad value s a b i) ≤ ENNReal.ofReal
      ((n:ℝ) * 2 * (2 * n * b + 8 * (4096*(n:ℝ)^5 + n*(256*(n:ℝ)^3)) * s / a)) := by
  refine test_probability ramp_density zero_le_two ?_ hs ha hb hsmall
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [ramp_eq hx]
    linarith [hx.2]
  · rw [ramp_density.outside x hx]
    exact zero_le_two

end LinearZero.GapIntegral
