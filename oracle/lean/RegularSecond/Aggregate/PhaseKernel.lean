module

public import RegularSecond.Aggregate.FreeGain

/-! # The residual of a pilot at arbitrary origins, and its diagonal and off-diagonal parts -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

theorem domain : (univ : Set ℝ) ∈ lineDomains := by simp [lineDomains]

/-- The count of the frozen rule that only uses origin zero. -/
abbrev anchor {n : ℕ} (X : Fin n → ℝ) := frozenLinePick domain X

section
variable {n : ℕ} {f : ℝ → ℝ}

/-- Twice the empirical mean of the within-bin pilot error residual.
Only differences between candidate grids matter. -/
def residual (e : ℝ → ℝ) (h b : ℝ) (X : Fin n → ℝ) :=
  2 * ((∑ i, (e (X i) - avg e h b (X i))) / n)

theorem score_identity {h : ℝ} (hh : 0 < h) (b : ℝ) {g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (X : Fin n → ℝ) :
    (∫ x, (hist h b X x - g x) ^ 2) = loss f h b X + base f g X +
      residual (fun x => g x - f x) h b X := by
  let e := fun x => g x - f x
  have he : MemLp e 2 volume := hg.sub hf
  have hH := memLp_hist (a := b) hh X
  have i1 : Integrable fun x => (hist h b X x - f x) ^ 2 := (hH.sub hf).integrable_sq
  have i2 : Integrable fun x => g x ^ 2 - f x ^ 2 := hg.integrable_sq.sub hf.integrable_sq
  have i3 : Integrable fun x => hist h b X x * e x := hH.integrable_mul he
  have i4 : Integrable fun x => (hist h b X x - f x) ^ 2 + (g x ^ 2 - f x ^ 2) := i1.add i2
  have eq : (∫ x, (hist h b X x - g x) ^ 2) =
      loss f h b X + (∫ x, (g x ^ 2 - f x ^ 2)) - 2 * ∫ x, hist h b X x * e x := by
    rw [loss, ← integral_add i1 i2, ← integral_const_mul, ← integral_sub i4 (i3.const_mul 2)]
    congr 1; ext x; simp only [e]; ring
  rw [eq, hist_pair_at b hh X he, base, residual, Finset.sum_sub_distrib]
  simp only [e, Finset.sum_sub_distrib]
  ring

end

section
variable {δ h c : ℝ} {k : ℝ → ℝ → ℝ} {n m : ℕ}

/-- The kernel contribution left after bin averaging. -/
def diff (k : ℝ → ℝ → ℝ) (h b x y : ℝ) :=
  k x y - avg (fun z => k z y) h b x

theorem diff_le (K : Ker univ δ k) (hd : 0 < δ) (hh : 0 < h) (b x y : ℝ) :
    |diff k h b x y| ≤ 7 * h / δ ^ 2 := by
  exact Shift.dq_sup K (Or.inl rfl) hd hh (Or.inr rfl : Aligned univ b) x y

/-- For expected regret the diagonal can be handled pointwise. This is
the same scale already absorbed by Anchored.diagonal_gap. -/
theorem diagonal_le (hc : 0 < c) (hn : 0 < n) (hm : 0 < m)
    (K : Ker univ (gap4 c n) k) (b : ℝ) (X : Fin n → ℝ) :
    |(∑ i, diff k (1/m) b (X i) (X i)) / (n:ℝ)^2| ≤ fac c n m := by
  have hd : 0 < gap4 c n := by unfold gap4; positivity
  rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    diff_le K hd (by positivity : 0 < (1:ℝ)/m) b (X i) (X i)) (sq_nonneg _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, fac]
  exact le_of_eq (by field_simp)

end

variable {f v : ℝ → ℝ} {c C : ℝ} {k : ℕ → ℝ → ℝ → ℝ}

/-- Each count may have a different deterministic origin. -/
theorem off_diagonal (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) (a : ℕ → ℝ) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
      |Shift.rhoOut (a m) f (1/m) (k n) X| ≤ Y ⟨n,X⟩ := by
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  obtain ⟨L,hL⟩ := rho_menu_scaled_at a (fun _ => Or.inr rfl) D P hc K
  exact max_tail D (fun d m => |Shift.rhoOut (a m) f (1/m) (k d.n) d.X|)
    (L := L) (hL.mono fun n hn m hm z hz => (hn m hm z hz).1)

theorem sum_remainders {ι : Type} (s : Finset ι) (Y : ι → Draw → ℝ)
    (hy : ∀ i ∈ s, Remainder f (Y i)) :
    Remainder f (fun d => ∑ i ∈ s, Y i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Remainder.zero (f := f))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hy i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hy j (Finset.mem_insert_of_mem hj))

end Phases
end OracleCount.RegularSecond.Aggregate
