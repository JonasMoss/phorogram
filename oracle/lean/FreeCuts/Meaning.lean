module

public import FreeCuts.TurningDraw

/-!
# The loss is the integrated squared error

`loss` is defined as a sum over the bins, so that it makes sense for every density. If `f²` is
integrable, it is the integrated squared error of the histogram minus a number that does not depend
on the histogram. So `IsOptimal` means: closest to `f` in mean square.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {s s' : List Knot}

theorem drawing_error (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) (s : List Knot)
    (p : Knot) (hs : (p :: s).IsChain fun p q => p.1 < q.1) :
    p.1 ≤ ((p :: s).getLast (by simp)).1 ∧
    IntervalIntegrable (fun x => (drawing n (p :: s) x - f x) ^ 2) volume p.1
      ((p :: s).getLast (by simp)).1 ∧
    ∫ x in p.1..((p :: s).getLast (by simp)).1, (drawing n (p :: s) x - f x) ^ 2 =
      loss f n (p :: s) + ∫ x in p.1..((p :: s).getLast (by simp)).1, f x ^ 2 := by
  induction s generalizing p with
  | nil => simp [loss]
  | cons q s ih =>
    rw [List.isChain_cons_cons] at hs
    obtain ⟨h1, h2, h3⟩ := ih q hs.2
    rw [List.getLast_cons (by simp)]
    generalize ((q :: s).getLast (by simp)).1 = b at h1 h2 h3 ⊢
    have i1 : ∀ x y, IntervalIntegrable f volume x y := fun _ _ => hf.intervalIntegrable
    have i2 : ∀ x y, IntervalIntegrable (fun x => f x ^ 2) volume x y :=
      fun _ _ => hf2.intervalIntegrable
    set c := height n p q with hc
    -- on the first bin the histogram is constant
    have e1 : ∀ x ∈ Ioo p.1 q.1, (drawing n (p :: q :: s) x - f x) ^ 2 =
        c ^ 2 - 2 * c * f x + f x ^ 2 := fun x hx => by
      simp only [drawing]; rw [ite_eq_left ⟨hx.1.le, hx.2⟩]; ring
    have e2 : ∀ x ∈ Ioo q.1 b, (drawing n (p :: q :: s) x - f x) ^ 2 =
        (drawing n (q :: s) x - f x) ^ 2 := fun x hx => by
      simp only [drawing]; rw [ite_eq_right fun h => absurd h.2 (not_lt.2 hx.1.le)]
    have j0 : IntervalIntegrable (fun x => c ^ 2 - 2 * c * f x) volume p.1 q.1 :=
      intervalIntegrable_const.sub ((i1 _ _).const_mul _)
    have j1 : IntervalIntegrable (fun x => (drawing n (p :: q :: s) x - f x) ^ 2) volume
        p.1 q.1 := by
      refine (j0.add (i2 _ _)).congr_uIoo fun x hx => ?_
      rw [uIoo_of_le hs.1.le] at hx
      exact (e1 x hx).symm
    have j2 : IntervalIntegrable (fun x => (drawing n (p :: q :: s) x - f x) ^ 2) volume
        q.1 b := by
      refine h2.congr_uIoo fun x hx => ?_
      rw [uIoo_of_le h1] at hx
      exact (e2 x hx).symm
    refine ⟨hs.1.le.trans h1, j1.trans j2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2,
      ← intervalIntegral.integral_add_adjacent_intervals (i2 p.1 q.1) (i2 q.1 b),
      intervalIntegral.integral_congr_Ioo_of_le hs.1.le e1,
      intervalIntegral.integral_congr_Ioo_of_le h1 e2, h3,
      intervalIntegral.integral_add j0 (i2 _ _),
      intervalIntegral.integral_sub intervalIntegrable_const ((i1 _ _).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, loss, binLoss, ← hc,
      smul_eq_mul]
    ring

/-- **The loss is the integrated squared error, up to a constant.** -/
theorem loss_eq_error (hf : IsDensity f) (hf2 : Integrable fun x => f x ^ 2)
    (h : IsPartition X s) :
    ∫ x in (0 : ℝ)..1, (drawing n s x - f x) ^ 2 = loss f n s + ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
  have h1 := (drawing_error (n := n) hf.integrable hf2 t (0, 0) (h.chain.imp fun _ _ h => h.1)).2.2
  have h2 : (((0 : ℝ), 0) :: t).getLast (by simp) = (1, n) := by
    have := h.last
    rwa [List.getLast?_eq_some_getLast (by simp), Option.some_inj] at this
  simpa only [h2] using h1

/-- **Optimal means least integrated squared error.** -/
theorem isOptimal_iff (hf : IsDensity f) (hf2 : Integrable fun x => f x ^ 2) :
    IsOptimal f X s ↔ IsPartition X s ∧ ∀ s', IsPartition X s' →
      ∫ x in (0 : ℝ)..1, (drawing n s x - f x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (drawing n s' x - f x) ^ 2 := by
  refine and_congr_right fun h => forall₂_congr fun s' h' => ?_
  rw [loss_eq_error hf hf2 h, loss_eq_error hf hf2 h', add_le_add_iff_right]

end FreeCuts
