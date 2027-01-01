import PoleRisk.Below

/-! # The bias of equal bins at a pole, from above: one bin

Let f be at most D ∑ |x-p|^(-β) over finitely many points p, with β < 1/2. Then a bin of length w has a bias of at
most a constant times w^(1-2β), wherever it lies (`bin_above`). If f is monotone on the bin, the bias is at most w times
the change of f² (`mono_bin`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PoleRisk
open GeneralPilot hiding bias
open SharpRisk SquareRisk.Lower TameRisk

variable {f : ℝ → ℝ} {l r w s p β D : ℝ} {E : Finset ℝ}

theorem abs_pow_int (hs : s < 1) (hw : 0 ≤ w) : IntervalIntegrable (fun u : ℝ => |u|^(-s)) volume (-w) w ∧
    ∫ u in (-w)..w, |u|^(-s) = 2*(w^(1-s)/(1-s)) := by
  have h1 : IntervalIntegrable (fun u : ℝ => |u|^(-s)) volume 0 w := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -s) (by linarith)).congr fun u hu => ?_
    rw [uIoc_of_le hw] at hu
    simp only [abs_of_pos hu.1]
  have e1 : ∫ u in (0:ℝ)..w, |u|^(-s) = w^(1-s)/(1-s) := by
    rw [intervalIntegral.integral_congr (g := fun u => u^(-s)) fun u hu => by
      rw [uIcc_of_le hw] at hu
      simp only [abs_of_nonneg hu.1], integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),
      sub_zero, neg_add_eq_sub]
  have h2 : IntervalIntegrable (fun u : ℝ => |u|^(-s)) volume (-w) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun u : ℝ => |u|^(-s)) (a := 0) (b := w)).mp h1
    simpa using this.symm
  have e2 : ∫ u in (-w)..0, |u|^(-s) = w^(1-s)/(1-s) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := w) fun u : ℝ => |u|^(-s)
    simp only [abs_neg, neg_zero] at this
    rw [← this, e1]
  exact ⟨h2.trans h1, by rw [← intervalIntegral.integral_add_adjacent_intervals h2 h1, e1, e2]; ring⟩

theorem shift_pow_int (hs : s < 1) (p l r : ℝ) : IntervalIntegrable (fun x : ℝ => |x-p|^(-s)) volume l r := by
  have h1 := ((abs_pow_int hs (w := |l-p|+|r-p|) (by positivity)).1).comp_sub_right p
  refine h1.mono_set ?_
  have a1 := neg_abs_le (l-p)
  have a2 := le_abs_self (l-p)
  have a3 := neg_abs_le (r-p)
  have a4 := le_abs_self (r-p)
  have a5 := abs_nonneg (l-p)
  have a6 := abs_nonneg (r-p)
  exact uIcc_subset_uIcc (by rw [mem_uIcc]; left; constructor <;> linarith)
    (by rw [mem_uIcc]; left; constructor <;> linarith)

/-- The integral of a power over a short interval, wherever it lies. -/
theorem pow_int_le (hs0 : 0 ≤ s) (hs : s < 1) (hw : 0 < w) (hlr : l ≤ r) (hr : r - l ≤ w) (p : ℝ) :
    ∫ x in l..r, |x-p|^(-s) ≤ (1 + 2/(1-s)) * w^(1-s) := by
  let g (x : ℝ) : ℝ := (Ioc (p-w) (p+w)).indicator (fun x => |x-p|^(-s)) x
  have hi := shift_pow_int hs p (p-w) (p+w)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hi)
  have hg0 (x : ℝ) : 0 ≤ g x := indicator_nonneg (fun x _ => by positivity) x
  have e1 : ∫ x, g x = 2*(w^(1-s)/(1-s)) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun x => |x|^(-s)) p, ← (abs_pow_int hs hw.le).2]
    congr 1 <;> ring
  have h1 : ∫ x in l..r, |x-p|^(-s) ≤ ∫ x in l..r, (w^(-s) + g x) := by
    refine intervalIntegral.integral_mono_on hlr (shift_pow_int hs p l r)
      (intervalIntegrable_const.add hg.intervalIntegrable) fun x _ => ?_
    by_cases hx : x ∈ Ioc (p-w) (p+w)
    · simp only [g, indicator_of_mem hx]
      have : 0 ≤ w^(-s) := by positivity
      linarith
    · simp only [g, indicator_of_notMem hx, add_zero]
      refine Real.rpow_le_rpow_of_nonpos hw ?_ (by linarith)
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : ∫ x in l..r, g x ≤ ∫ x, g x := by
    rw [intervalIntegral.integral_of_le hlr]
    exact setIntegral_le_integral hg (ae_of_all _ hg0)
  rw [intervalIntegral.integral_add intervalIntegrable_const hg.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have h3 : (r-l)*w^(-s) ≤ w*w^(-s) := by gcongr
  have h4 : w*w^(-s) = w^(1-s) := by
    rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_one]
  have : (1 + 2/(1-s)) * w^(1-s) = w^(1-s) + 2*(w^(1-s)/(1-s)) := by ring
  linarith

/-- f is at most D ∑ |x-p|^(-β) on (0,1), off the points p. -/
def PowerBound (f : ℝ → ℝ) (E : Finset ℝ) (β D : ℝ) : Prop :=
  ∀ x ∈ Ioo (0:ℝ) 1, x ∉ E → f x ≤ D * ∑ p ∈ E, |x-p|^(-β)

/-- **Every bin**, also at a pole. -/
theorem bin_above (h : SDens f) (hβ : 0 ≤ β) (hβ1 : β < 1/2) (hD : PowerBound f E β D) (hl : 0 ≤ l)
    (hlr : l < r) (hr : r ≤ 1) :
    bias f l r ≤ D^2 * E.card^2 * (1 + 2/(1-2*β)) * (r-l)^(1-2*β) := by
  have hw := sub_pos.mpr hlr
  have hs : 2*β < 1 := by linarith
  have h1 : bias f l r ≤ ∫ x in l..r, f x ^ 2 := by simpa using h.bias_le hlr 0
  have hi (p : ℝ) := shift_pow_int hs p l r
  have h2 : ∫ x in l..r, f x ^ 2 ≤ ∫ x in l..r, D^2 * E.card * ∑ p ∈ E, |x-p|^(-(2*β)) := by
    refine intervalIntegral.integral_mono_ae_restrict hlr.le (h.sq l r)
      (by simpa only [Finset.sum_apply] using
        (IntervalIntegrable.sum E fun p _ => hi p).const_mul (D^2 * E.card)) ?_
    have hE : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (insert 0 (insert 1 E) : Finset ℝ) :=
      (Finset.finite_toSet _).countable.ae_notMem _
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hE] with x hx hxE
    simp only [Finset.mem_insert, not_or] at hxE
    have h3 := hD x ⟨(hl.trans hx.1).lt_of_ne (Ne.symm hxE.1), (hx.2.trans hr).lt_of_ne hxE.2.1⟩ hxE.2.2
    calc f x ^ 2 ≤ (D * ∑ p ∈ E, |x-p|^(-β))^2 := pow_le_pow_left₀ (h.nonneg x) h3 2
      _ = D^2 * (∑ p ∈ E, |x-p|^(-β))^2 := by ring
      _ ≤ D^2 * (E.card * ∑ p ∈ E, (|x-p|^(-β))^2) := by gcongr; exact sq_sum_le_card_mul_sum_sq
      _ = _ := by
        rw [← mul_assoc]; congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Real.rpow_mul_natCast (abs_nonneg _)]; congr 1; push_cast; ring
  refine h1.trans (h2.trans ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun p _ => hi p]
  calc _ ≤ D^2 * E.card * ∑ _ ∈ E, (1 + 2/(1-2*β)) * (r-l)^(1-2*β) := by
        gcongr with p _
        exact pow_int_le (by linarith) hs hw hlr.le le_rfl p
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **A bin on which f is monotone.** -/
theorem mono_bin (h : SDens f) (hlr : l < r) (hm : Mono f (Icc l r)) :
    bias f l r ≤ (r-l) * |f r ^ 2 - f l ^ 2| := by
  have hw := sub_pos.mpr hlr
  have hl : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have hr : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  have h0 := h.nonneg l
  have h1 := h.nonneg r
  calc bias f l r ≤ ∫ x in l..r, (f x - f l)^2 := h.bias_le hlr _
    _ ≤ ∫ _ in l..r, |f r ^ 2 - f l ^ 2| := by
      refine intervalIntegral.integral_mono_on hlr.le (h.sq_int _ _ _) intervalIntegrable_const fun x hx => ?_
      rcases hm with hm | hm
      · have h2 := hm hl hx hx.1
        have h3 := hm hx hr hx.2
        refine le_trans ?_ (le_abs_self _)
        nlinarith
      · have h2 := hm hl hx hx.1
        have h3 := hm hx hr hx.2
        refine le_trans ?_ (neg_le_abs _)
        nlinarith
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **The changes add up to at most the largest value.** -/
theorem changes_le {g x : ℕ → ℝ} {F : ℝ → ℝ} {S : Set ℝ} {M : ℝ} {k : ℕ} {J : Finset ℕ} (hx : Monotone x)
    (hJ : J ⊆ Finset.range k) (hg : g = fun j => F (x j)) (hm : Mono F S) (hF : ∀ y ∈ S, F y ∈ Icc 0 M)
    (hM : 0 ≤ M) (hS : ∀ j ∈ J, x j ∈ S ∧ x (j+1) ∈ S) : ∑ j ∈ J, |g (j+1) - g j| ≤ M := by
  subst hg
  have key : ∀ F : ℝ → ℝ, MonotoneOn F S → (∀ y ∈ S, F y ∈ Icc 0 M) →
      ∑ j ∈ J, |F (x (j+1)) - F (x j)| ≤ M := fun F hm hF => by
    obtain ⟨G, hG, he⟩ := hm.exists_monotone_extension ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (hF y hy).1⟩
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hF y hy).2⟩
    let H (y : ℝ) : ℝ := max 0 (min M (G y))
    have hH : Monotone H := fun a b hab => max_le_max le_rfl (min_le_min le_rfl (hG hab))
    have hHe (y : ℝ) (hy : y ∈ S) : F y = H y := by
      simp only [H, ← he hy, min_eq_right (hF y hy).2, max_eq_right (hF y hy).1]
    have hd (j : ℕ) : 0 ≤ H (x (j+1)) - H (x j) := sub_nonneg.mpr (hH (hx j.le_succ))
    calc _ = ∑ j ∈ J, (H (x (j+1)) - H (x j)) := Finset.sum_congr rfl fun j hj => by
          rw [hHe _ (hS j hj).1, hHe _ (hS j hj).2, abs_of_nonneg (hd j)]
      _ ≤ ∑ j ∈ Finset.range k, (H (x (j+1)) - H (x j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ fun j _ _ => hd j
      _ = H (x k) - H (x 0) := Finset.sum_range_sub (fun j => H (x j)) k
      _ ≤ M := by
          have h1 : H (x k) ≤ M := max_le hM (min_le_left _ _)
          have h2 : 0 ≤ H (x 0) := le_max_left _ _
          linarith
  rcases hm with hm | hm
  · exact key F hm hF
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (key (fun y => M - F y)
      (fun a ha b hb hab => sub_le_sub_left (hm ha hb hab) M)
      fun y hy => ⟨by linarith [(hF y hy).2], by linarith [(hF y hy).1]⟩)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]

end OracleCount.PoleRisk
