module

public import H1Counts.Density

/-! Split gains where f' is close to a nonzero slope a in the mean. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l t r a x y m M v : ℝ}

/-- The derivative is close to a on average over the interval. -/
def NearSlope (g : ℝ → ℝ) (a l r : ℝ) : Prop := (∫ x in l..r, |g x - a|) ≤ |a|/4*(r-l)

theorem Dens.dev_int (h : Dens f g) (a l r : ℝ) :
    IntervalIntegrable (fun x => |g x - a|) volume l r :=
  ((h.int l r).sub intervalIntegrable_const).abs

private theorem linear_error (h : Dens f g) (a : ℝ) (hlx : l ≤ x) :
    |f x - f l - a*(x-l)| ≤ ∫ x in l..x, |g x - a| := by
  have : f x - f l - a*(x-l) = ∫ x in l..x, (g x - a) := by
    rw [intervalIntegral.integral_sub (h.int _ _) intervalIntegrable_const, ← h.ftc,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [this]
  exact intervalIntegral.abs_integral_le_integral_abs hlx

private theorem lin_int (hf : Continuous f) (a c l r t : ℝ) :
    (∫ x in l..r, (f x - c - a*(x-t))) =
      prim f r - prim f l - c*(r-l) - a*((r-t)^2-(l-t)^2)/2 := by
  have h1 : (∫ x in l..r, a*(x-t)) = a*((r-t)^2-(l-t)^2)/2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x)]
    simp; ring
  have h2 : (∫ x in l..r, (f x - c - a*(x-t))) = (∫ x in l..r, (f x - c)) - ∫ x in l..r, a*(x-t) :=
    intervalIntegral.integral_sub ((hf.sub continuous_const).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => a*(x-t)).intervalIntegrable _ _)
  rw [h2, h1, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem Dens.chord_near (h : Dens f g) (a : ℝ) (hlt : l < t) (htr : t < r) :
    |chordDev f l t r - a*((t-l)*(r-t))/2| ≤ (t-l)*(r-t)/(r-l) * ∫ x in l..r, |g x - a| := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := t)
    (C := ∫ x in l..t, |g x - a|) (f := fun x => f x - f t - a*(x-t)) (fun x hx => by
      rw [uIoc_of_le hlt.le] at hx
      have h2 : f x - f t - a*(x-t) = -(f t - f x - a*(t-x)) := by ring
      rw [h2, norm_neg, Real.norm_eq_abs]
      refine (linear_error h a hx.2).trans ?_
      exact intervalIntegral.integral_mono_interval hx.1.le hx.2 le_rfl
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (h.dev_int _ _ _))
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r)
    (C := ∫ x in t..r, |g x - a|) (f := fun x => f x - f t - a*(x-t)) (fun x hx => by
      rw [uIoc_of_le htr.le] at hx
      rw [Real.norm_eq_abs]
      refine (linear_error h a hx.1.le).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (h.dev_int _ _ _))
  rw [lin_int h.cont, Real.norm_eq_abs, abs_of_pos ha] at h1
  rw [lin_int h.cont, Real.norm_eq_abs, abs_of_pos hb] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.dev_int a l t) (h.dev_int a t r)]
  have h3 : chordDev f l t r - a*((t-l)*(r-t))/2 =
      ((t-l)*(prim f r - prim f t - f t*(r-t) - a*((r-t)^2-(t-t)^2)/2) -
       (r-t)*(prim f t - prim f l - f t*(t-l) - a*((t-t)^2-(l-t)^2)/2))/(r-l) := by
    unfold chordDev; field_simp; ring
  rw [h3, abs_div, abs_of_pos hw, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hw.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have h4 := mul_le_mul_of_nonneg_left h1 hb.le
  have h5 := mul_le_mul_of_nonneg_left h2 ha.le
  linarith

theorem Dens.chord_slope (h : Dens f g) (hn : NearSlope g a l r) (hlt : l < t) (htr : t < r) :
    |chordDev f l t r - a*((t-l)*(r-t))/2| ≤ |a| * ((t-l)*(r-t))/4 := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  refine (h.chord_near a hlt htr).trans ?_
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
  field_simp

/-- A small discrepancy in the direction of a gives a strictly profitable split. -/
theorem Dens.gain_small (h : Dens f g) (hn : NearSlope g a l r) (hlt : l < t) (htr : t < r)
    (hv : 0 ≤ v) (hs : v ≤ |a| * ((t-l)*(r-t))/4)
    (hz : fittedCDF X l r t - leftCDF X t = SignType.sign a * v) :
    (r-l)*v * |a|/4 ≤ binLossOf f X l r - binLossOf f X l t - binLossOf f X t r := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have hP : 0 < (t-l)*(r-t) := mul_pos ha hb
  rw [bin_gain h.cont hlt htr, hz, le_div_iff₀ hP]
  have h1 := abs_le.mp (h.chord_slope hn hlt htr)
  set L := chordDev f l t r
  set P := (t-l)*(r-t)
  suffices v * |a|/4*P ≤ (SignType.sign a : ℝ)*v*(2*L - SignType.sign a*v) by
    nlinarith [mul_le_mul_of_nonneg_left this hw.le]
  rcases lt_trichotomy a 0 with h' | rfl | h'
  · simp only [sign_neg h', abs_of_neg h'] at *
    rw [show ((-1:SignType):ℝ) = -1 by simp]
    have key : -a*P/4 ≤ -(2*L)-v := by linarith [h1.2]
    linarith [mul_le_mul_of_nonneg_left key hv]
  · simp
  · simp only [sign_pos h', abs_of_pos h'] at *
    rw [show ((1:SignType):ℝ) = 1 by simp]
    have key : a*P/4 ≤ 2*L-v := by linarith [h1.1]
    linarith [mul_le_mul_of_nonneg_left key hv]

/-- If the empirical chord is accurate, the split gains a fixed multiple of a²wαβ. -/
theorem Dens.gain_large (h : Dens f g) (hn : NearSlope g a l r) (hlt : l < t) (htr : t < r)
    (hz : |fittedCDF X l r t - leftCDF X t - chordDev f l t r| ≤ |a| * ((t-l)*(r-t))/8) :
    a^2*((r-l)*((t-l)*(r-t)))/32 ≤ binLossOf f X l r - binLossOf f X l t - binLossOf f X t r := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have hP : 0 < (t-l)*(r-t) := mul_pos ha hb
  rw [bin_gain h.cont hlt htr, le_div_iff₀ hP]
  have h1 := h.chord_slope hn hlt htr
  set L := chordDev f l t r
  set P := (t-l)*(r-t)
  set z := fittedCDF X l r t - leftCDF X t
  have h2 : |a| * P/4 ≤ |L| := by
    have h3 : |a*P/2| = |a| * P/2 := by
      rw [abs_div, abs_mul, abs_of_pos hP]; norm_num
    have h4 := abs_sub_abs_le_abs_sub (a*P/2) L
    rw [abs_sub_comm] at h4
    linarith
  have h3 : (z-L)^2 ≤ (|a| * P/8)^2 := by rw [← sq_abs (z-L)]; gcongr
  have h4 : (|a| * P/4)^2 ≤ L^2 := by rw [← sq_abs L]; gcongr
  have h5 : a^2*P^2/32 ≤ z*(2*L-z) := by
    have : z*(2*L-z) = L^2-(z-L)^2 := by ring
    rw [this]
    have h6 : (|a| * P/4)^2 - (|a| * P/8)^2 = 3*(a^2*P^2)/64 := by
      rw [div_pow, div_pow, mul_pow, sq_abs]; ring
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg P)]
  have := mul_le_mul_of_nonneg_left h5 hw.le
  linarith

/-! ### Levels between two crossings -/

private theorem left_const (X : Fin n → ℝ) (s : ℝ) :
    ∃ u < s, ∀ t, u < t → t ≤ s → leftCDF X t = leftCDF X s := by
  let A := (Finset.univ.filter fun i => X i < s).image X
  obtain ⟨u, hu, h⟩ : ∃ u < s, ∀ i, X i < s → X i ≤ u := by
    by_cases hA : A.Nonempty
    · refine ⟨A.max' hA, ?_, fun i hi => Finset.le_max' _ _
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)⟩
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (A.max'_mem hA)
      rw [← he]; exact (Finset.mem_filter.mp hi).2
    · refine ⟨s-1, by linarith, fun i hi => (hA ⟨X i, Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩).elim⟩
  refine ⟨u, hu, fun t ht hts => ?_⟩
  unfold leftCDF
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact propext ⟨fun hi => hi.trans_le hts, fun hi => (h i hi).trans_lt ht⟩

/-- Between two robust crossings every small level is attained exactly, away
from both ends of the bin. -/
theorem RobustCrossing.level (hx : RobustCrossing X l r m x) (hy : RobustCrossing X l r m y)
    (hm : 0 < m) (hlr : l < r) (hlx : l ≤ x) (hxy : x < y) (hyr : y ≤ r)
    (hM : 0 < M) (hh : sampleHeight X l r ≤ M) (hv : |v| ≤ m/2) :
    ∃ t, fittedCDF X l r t - leftCDF X t = v ∧ m/M ≤ t-l ∧ m/(2*M) ≤ r-t := by
  let k := sampleHeight X l r
  have hk : 0 ≤ k := div_nonneg (by unfold sampleMass; positivity) (sub_pos.mpr hlr).le
  let z := fun t => fittedCDF X l r t - leftCDF X t
  have hfit (s t : ℝ) : fittedCDF X l r t = fittedCDF X l r s + k*(t-s) := by
    unfold fittedCDF k; ring
  obtain ⟨v1, v2⟩ := abs_le.mp hv
  have zy : m ≤ z y := by have := hy.1; simp only [z]; linarith
  let S := {s | s ∈ Icc x y ∧ z s ≤ v}
  have hbd : BddAbove S := ⟨y, fun s hs => hs.1.2⟩
  have hne : ∃ s ∈ S, x < s := by
    let s := min y (x + m/(2*(k+1)))
    have hk1 : 0 < k+1 := by linarith
    have hs : x < s := lt_min hxy (by have : 0 < m/(2*(k+1)) := by positivity
                                      linarith)
    refine ⟨s, ⟨⟨hs.le, min_le_left _ _⟩, ?_⟩, hs⟩
    have h1 := rightCDF_le_leftCDF X hs
    have h2 := hx.2
    have h3 : k*(s-x) ≤ m/2 := by
      have h4 : s-x ≤ m/(2*(k+1)) := by have := min_le_right y (x + m/(2*(k+1))); linarith
      calc k*(s-x) ≤ (k+1)*(m/(2*(k+1))) :=
            mul_le_mul (by linarith) h4 (sub_pos.mpr hs).le hk1.le
        _ = m/2 := by field_simp
    simp only [z]; rw [hfit x s]; linarith
  obtain ⟨s₀, hs₀, hxs₀⟩ := hne
  let s := sSup S
  have hs0 : s₀ ≤ s := le_csSup hbd hs₀
  have hsy : s ≤ y := csSup_le ⟨_, hs₀⟩ fun t ht => ht.1.2
  have hzs : z s ≤ v := by
    apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨u, hu, hc⟩ := left_const X s
    have hk1 : 0 < k+1 := by linarith
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hs₀⟩
      (show max u (s - e/(k+1)) < sSup S from max_lt hu (sub_lt_self _ (by positivity)))
    have hts : t ≤ s := le_csSup hbd ht
    have h1 := hc t ((le_max_left _ _).trans_lt hlt) hts
    have h2 := ht.2
    have h3 : s-t ≤ e/(k+1) := by have := (le_max_right u (s-e/(k+1))).trans_lt hlt; linarith
    have h4 : k*(s-t) ≤ e := by
      calc k*(s-t) ≤ (k+1)*(e/(k+1)) := mul_le_mul (by linarith) h3 (by linarith) hk1.le
        _ = e := by field_simp
    simp only [z] at h2 ⊢; rw [hfit t s, ← h1]; linarith
  have hsy' : s < y := hsy.lt_of_ne fun e => by rw [e] at hzs; linarith
  have hzs' : v ≤ z s := by
    apply le_of_forall_pos_le_add
    intro e he
    have hk1 : 0 < k+1 := by linarith
    let t := min y (s + e/(k+1))
    have hst : s < t := lt_min hsy' (by have : 0 < e/(k+1) := by positivity
                                        linarith)
    have h1 : v < z t := by
      by_contra! hle
      exact (le_csSup hbd (show t ∈ S from
        ⟨⟨(hxs₀.le.trans hs0).trans hst.le, min_le_left _ _⟩, hle⟩)).not_gt hst
    have h2 := leftCDF_mono X hst.le
    have h3 : t-s ≤ e/(k+1) := by have := min_le_right y (s + e/(k+1)); linarith
    have h4 : k*(t-s) ≤ e := by
      calc k*(t-s) ≤ (k+1)*(e/(k+1)) := mul_le_mul (by linarith) h3 (by linarith) hk1.le
        _ = e := by field_simp
    simp only [z] at h1 ⊢; rw [hfit s t] at h1; linarith
  refine ⟨s, le_antisymm hzs hzs', ?_, ?_⟩
  · have h1 := hx.1
    have h2 : fittedCDF X l r x = leftCDF X l + k*(x-l) := by unfold fittedCDF k; ring
    have h3 := leftCDF_mono X hlx
    have h4 : k*(x-l) ≤ M*(x-l) := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hlx)
    have h5 : M*(x-l) ≤ M*(s-l) := mul_le_mul_of_nonneg_left (by linarith) hM.le
    rw [div_le_iff₀ hM]; linarith
  · have h2 : k*(y-s) ≥ m/2 := by
      have h3 := leftCDF_mono X hsy
      simp only [z] at zy hzs; rw [hfit s y] at zy; linarith
    have h4 : k*(y-s) ≤ M*(y-s) := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hsy)
    have h5 : M*(y-s) ≤ M*(r-s) := mul_le_mul_of_nonneg_left (by linarith) hM.le
    rw [div_le_iff₀ (by positivity)]; linarith

end OracleCount
