module

public import RegularSecond.LineFormula.Risk
public import RegularSecond.Formula.Level

/-! # Counting inverse-width cells on a narrow band of the leading risk

On either side of the minimizer the change of the leading risk bounds the
squared distance between two inverse widths. This works even if the band
lies entirely above the minimum of the continuous leading risk. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

open LineFormula Formula
variable {x y b d r ℓ : ℝ} {n : ℕ} {S : Finset ℕ}

private theorem quadratic (hb : 0 < b) (hn : 0 < n)
    (hx : |x-b| ≤ b/2) (hy : |y-b| ≤ b/2)
    (hs : b ≤ y ∧ y ≤ x ∨ x ≤ y ∧ y ≤ b) :
    (x-y)^2 / (2*b*n) ≤ smooth b n x - smooth b n y := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx₀ : 0 < x := by linarith [(abs_le.mp hx).1]
  have hy₀ : 0 < y := by linarith [(abs_le.mp hy).1]
  have hx₁ : x ≤ 2*b := by linarith [(abs_le.mp hx).2]
  have hsgn : 0 ≤ (x-y) * (2*x*y^3 - b^3*(x+y)) := by
    rcases hs with ⟨hby,hyx⟩ | ⟨hxy,hyb⟩
    · apply mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr ?_)
      calc
        _ ≤ y^3*(x+x) := by gcongr
        _ = _ := by ring
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr ?_)
      calc
        _ = y^3*(x+x) := by ring
        _ ≤ _ := by gcongr
  calc
    _ ≤ (x-y)^2 / (x*n) := by gcongr
    _ ≤ (x-y)^2 / (x*n) + (x-y) * (2*x*y^3 - b^3*(x+y)) / (2 * x^2 * y^2 * n) :=
      le_add_of_nonneg_right (div_nonneg hsgn (by positivity))
    _ = _ := by unfold smooth; field_simp; ring

private theorem count_cells (hr : 1 ≤ r)
    (close : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ) ≤ j + r + 1) : (S.card:ℝ) ≤ 3*r := by
  rcases S.eq_empty_or_nonempty with rfl | hm
  · simp; linarith
  let a := S.min' hm
  have hsub : S ⊆ Finset.Icc a ⌊(a:ℝ) + r + 1⌋₊ := fun i hi => Finset.mem_Icc.mpr
    ⟨S.min'_le i hi, Nat.le_floor (close i hi _ (S.min'_mem hm))⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have ha := Nat.le_floor (show (a:ℝ) ≤ a + r + 1 by linarith)
  have hd : (S.card:ℝ) + a ≤ ⌊(a:ℝ) + r + 1⌋₊ + 1 := by exact_mod_cast (by omega)
  linarith [Nat.floor_le (show 0 ≤ (a:ℝ) + r + 1 by linarith [(Nat.cast_nonneg (α := ℝ) a)])]

/-- At most six times the square-root radius in all, counting both sides. -/
theorem band (hb : 0 < b) (hn : 0 < n)
    (hr : 1 ≤ r) (hd : d * (2*b*n) ≤ r^2)
    (hm : ∀ i ∈ S, ∃ x : ℝ, (i:ℝ) ≤ x ∧ x < i+1 ∧ |x-b| ≤ b/2 ∧
      ℓ ≤ smooth b n x ∧ smooth b n x ≤ ℓ + d) : (S.card:ℝ) ≤ 6*r := by
  classical
  choose! w hw using hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have close (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S)
      (hs : (w i ≤ b ∧ w j ≤ b) ∨ (b ≤ w i ∧ b ≤ w j)) :
      (i:ℝ) ≤ j + r + 1 := by
    obtain ⟨hi₀,hi₁,hi₂,hi₃,hi₄⟩ := hw i hi
    obtain ⟨hj₀,hj₁,hj₂,hj₃,hj₄⟩ := hw j hj
    rcases le_total (w i) (w j) with h | h
    · linarith
    have hdist : (w i - w j)^2 / (2*b*n) ≤ d := by
      rcases hs with ⟨hi',_⟩ | ⟨_,hj'⟩
      · rw [sub_sq_comm]
        exact (quadratic hb hn hj₂ hi₂ (.inr ⟨h,hi'⟩)).trans (by linarith)
      · exact (quadratic hb hn hi₂ hj₂ (.inl ⟨hj',h⟩)).trans (by linarith)
    rw [div_le_iff₀ (by positivity)] at hdist
    have hg := abs_le_of_sq_le_sq (hdist.trans hd) (by linarith)
    linarith [(abs_le.mp hg).2]
  let p (i) := w i ≤ b
  have left : ((S.filter p).card:ℝ) ≤ 3*r := by
    refine count_cells hr fun i hi j hj => ?_
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    exact close i hi j hj (.inl ⟨hi',hj'⟩)
  have right : ((S.filter (fun i => ¬p i)).card:ℝ) ≤ 3*r := by
    refine count_cells hr fun i hi j hj => ?_
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    exact close i hi j hj (.inr ⟨le_of_not_ge hi',le_of_not_ge hj'⟩)
  rw [← Finset.card_filter_add_card_filter_not (s := S) p, Nat.cast_add]
  linarith

end OracleCount.RegularSecond.Modulus
