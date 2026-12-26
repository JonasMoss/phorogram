module

public import GridMiddle.GridHit

/-! Ordered excursions force proximity to a run endpoint. The two
excursions may occur between sites and need not straddle a midpoint. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {L R A C x y : ℝ}

private theorem short_step (h : GridMinimizer X G B) (hl : 0 ≤ L) (hr : R ≤ 1)
    (hC : 0 ≤ C) (hc : ∀ z ∈ Ico L R, histogram X B z ≤ C)
    (hx : L ≤ x) (hxy : x ≤ y) (hy : y ≤ R) (hw : y-x ≤ 1/(G:ℝ)) :
    -drift X B y - -drift X B x ≤ C*((n:ℝ)/G) := by
  have ht {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      IntervalIntegrable (histogram X B) volume u v := by
    apply (h.valid.histogram_integrable X).mono_set
    rw [uIcc_of_le huv,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu hv
  have ha := ht (hl.trans hx) hxy (hy.trans hr)
  have hb := intervalIntegral.integral_mono_on_of_le_Ioo hxy ha
    (intervalIntegrable_const (c := C)) (fun z hz => hc z ⟨hx.trans hz.1.le,hz.2.trans_le hy⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  unfold drift
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ht le_rfl (hl.trans hx) (hxy.trans (hy.trans hr))) ha]
  have hm := mul_le_mul_of_nonneg_left (leftCDF_mono X hxy) (Nat.cast_nonneg (α := ℝ) n)
  have hh := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hw hC))
    (Nat.cast_nonneg (α := ℝ) n)
  rw [div_eq_mul_inv (n:ℝ)]
  rw [one_div] at hh
  linarith only [hm,hh]

/-- An ordered pair of excursions somewhere within A count units after t
forces t within 2A of an endpoint. -/
theorem excursion_end {t : ℝ} (h : GridMinimizer X G B) (hX : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (hl : 0 ≤ L) (hr : R ≤ 1)
    (kl : IsKnot B L) (kr : IsKnot B R) (gr : OnGrid G R) (ha : 0 < A)
    (osc : ∀ u ∈ Ico L R, ∀ v ∈ Ico L R,
      |histogram X B u - histogram X B v| ≤ A/n/128)
    (hC : 0 ≤ C) (hc : ∀ z ∈ Ico L R, histogram X B z ≤ C)
    (hd : C*((n:ℝ)/G) ≤ A^2/(16*n)) (htx : t ≤ x) (hxy : x ≤ y)
    (hyt : y ≤ t+A/n) (hx : -drift X B x < 0) (hy : 2*(A^2/(16*n)) ≤ -drift X B y) :
    t-L < A/n ∨ R-t < 2*A/n := by
  by_contra! far
  rw [mul_div_assoc] at far
  have hA : 0 < A/n := by positivity
  have hL : L ≤ x := by linarith [far.1]
  have hR : y ≤ R := by linarith [far.2]
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  let i := ⌈x*G⌉₊
  let j := ⌊y*G⌋₊
  have hx0 : 0 ≤ x := hl.trans hL
  have hy0 := hx0.trans hxy
  have hi : x ≤ (i:ℝ)/G := (le_div_iff₀ hg').mpr (Nat.le_ceil _)
  have hj : (j:ℝ)/G ≤ y := (div_le_iff₀ hg').mpr (Nat.floor_le (by positivity))
  have hi' : (i:ℝ)/G - x ≤ 1/G := by
    field_simp
    linarith [(Nat.ceil_lt_add_one (mul_nonneg hx0 hg'.le) : (i:ℝ) < x*G+1)]
  have hj' : y - (j:ℝ)/G ≤ 1/G := by
    field_simp
    linarith [(Nat.lt_floor_add_one (y*G) : y*G < (j:ℝ)+1)]
  have hsep : 1/(G:ℝ) < y-x := by
    by_contra! hthin
    have hstep := short_step h hl hr hC hc hL hxy hR hthin
    linarith only [hstep,hx,hy,hd,show 0 < A^2/(16*n) by positivity]
  have hij : i ≤ j := Nat.le_floor (by
    rw [← div_le_iff₀ hg']; linarith)
  have hij' : (i:ℝ)/G ≤ (j:ℝ)/G := by gcongr
  have hjG : j ≤ G := by
    have := (div_le_one hg').mp (hj.trans hR |>.trans hr)
    exact_mod_cast this
  have hleft := short_step h hl hr hC hc hL hi (hij'.trans (hj.trans hR)) hi'
  have hright := short_step h hl hr hC hc ((hL.trans hi).trans hij') hj hR hj'
  have hno := no_upcrossing h hX hn hg hl hr kl kr gr ha hij hjG
    (by linarith [far.1]) (by linarith [far.2]) osc
    (fun z hz => hc z ⟨(hL.trans hi).trans hz.1,hz.2.trans_le (hj.trans hR)⟩)
    hd (by linarith only [hleft,hd,hx])
  linarith only [hno,hright,hd,hy]

end OracleCount.GridMiddle
