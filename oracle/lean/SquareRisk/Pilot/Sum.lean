module

public import SquareRisk.Pilot.Tail

/-! # The mean error in terms of S and F

`tr_cheap`: the sum over the dyadic parts in `lines_risk`, times m^(2/3), is at most the noise of
the long parts plus the integrals of S (`stepSum`) and F (`falseSum`) and the top of f². -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk GeneralPilot
variable {f : ℝ → ℝ} {m : ℕ} {a w G : ℝ} {k : ℕ}

theorem tr_ofReal (e b : ℝ → ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) : ∀ (d : ℕ) (a w : ℝ),
    ENNReal.ofReal (c * tr e b d a w) ≤ tr (fun a w => ENNReal.ofReal (c * e a w))
      (fun a w => ENNReal.ofReal (c * b a w)) d a w
  | 0, _, _ => le_rfl
  | d+1, a, w => by
      simp only [tr, mul_add]
      refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans ?_) ?_)
      · exact add_le_add le_rfl (tr_ofReal e b hc d _ _)
      · exact tr_ofReal e b hc d _ _

theorem lo_range {x : ℝ} (j : ℕ) (hx : x ∈ Ioc (0:ℝ) 1) :
    0 ≤ lo j x ∧ lo j x + (1/2) ^ j ≤ 1 := by
  have hp : (0:ℝ) < 2 ^ j := by positivity
  have h1 : 1 ≤ ⌈2 ^ j * x⌉ := Int.one_le_ceil_iff.mpr (mul_pos hp hx.1)
  have h2 : ⌈2 ^ j * x⌉ ≤ (2 ^ j : ℤ) := Int.ceil_le.mpr (by push_cast; nlinarith [hx.2])
  have h1' : (1:ℝ) ≤ ⌈2 ^ j * x⌉ := by exact_mod_cast h1
  have h2' : (⌈2 ^ j * x⌉ : ℝ) ≤ 2 ^ j := by exact_mod_cast h2
  unfold lo
  refine ⟨div_nonneg (by linarith) hp.le, ?_⟩
  rw [one_div_pow, ← add_div, div_le_one hp]; linarith

theorem unit_ae {p : ℝ → Prop} (h : ∀ x ∈ Ioc (0:ℝ) 1, p x) : ∀ᵐ x ∂unitVol, p x := by
  unfold unitVol; exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ h)

/-- The term of S at level j, without the condition on the level. -/
def sTerm (f : ℝ → ℝ) (k m j : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * 2^j *
  min (lineErr f (lo j x) (lo j x + (1/2)^j)) (toll f k m j x))

/-- The term of F at level j. -/
def fTerm (f : ℝ → ℝ) (m j : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (rel f m j x * min (cnt f m j x ^ 2) ((1 + rel f m j x) ^ (-3:ℤ)))

theorem toll_eq (f : ℝ → ℝ) (k m j : ℕ) (x : ℝ) : toll f k m j x =
    pr k (rate m ((1/2)^j)) (m * mo0 f (lo j x) ((1/2)^j)) / (m ^ 2 * (1/2)^j) := by
  unfold toll pr rel rate cnt mo0
  rw [one_div_mul_eq_div]

theorem rel_eq (f : ℝ → ℝ) (m j : ℕ) (x : ℝ) : rel f m j x =
    rate m ((1/2)^j) * (m * mo0 f (lo j x) ((1/2)^j)) := by
  unfold rel rate; rw [one_div_mul_eq_div]; rfl

theorem cnt_eq (f : ℝ → ℝ) (m j : ℕ) (x : ℝ) : cnt f m j x = m * mo0 f (lo j x) ((1/2)^j) := rfl

theorem sTerm_meas (f : ℝ → ℝ) (k m j : ℕ) : Measurable (sTerm f k m j) := by
  unfold sTerm
  simp only [toll_eq]
  exact lo_meas (fun l => ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * 2^j * min (lineErr f l (l + (1/2)^j))
    (pr k (rate m ((1/2)^j)) (m * mo0 f l ((1/2)^j)) / (m ^ 2 * (1/2)^j)))) j

theorem fTerm_meas (f : ℝ → ℝ) (m j : ℕ) : Measurable (fTerm f m j) := by
  unfold fTerm
  simp only [rel_eq, cnt_eq]
  exact lo_meas (fun l => ENNReal.ofReal (rate m ((1/2)^j) * (m * mo0 f l ((1/2)^j)) *
    min ((m * mo0 f l ((1/2)^j)) ^ 2)
      ((1 + rate m ((1/2)^j) * (m * mo0 f l ((1/2)^j))) ^ (-3:ℤ)))) j

theorem pow_half (j : ℕ) : (2:ℝ) ^ j * (1/2) ^ j = 1 := by rw [← mul_pow]; norm_num

/-- m^(2/3) = m²/m^(4/3). -/
theorem two_thirds (hm : 0 < m) : (m:ℝ) ^ (2/3:ℝ) * (m:ℝ) ^ (4/3:ℝ) = m ^ 2 := by
  rw [← Real.rpow_add (by exact_mod_cast hm)]; norm_num

/-- **A level of short parts.** -/
theorem short_level (h : QDens f) (hm : 0 < m) {j : ℕ} (hj : start k m ≤ j) (x : ℝ) :
    ENNReal.ofReal (2^j) * ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * bd f k m (lo j x) ((1/2)^j)) ≤
      600 * sTerm f k m j x + ENNReal.ofReal (3000000 / k) * fTerm f m j x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hw : (0:ℝ) < (1/2) ^ j := by positivity
  have c : ¬ (1/2:ℝ) ^ start k m < (1/2) ^ j :=
    not_lt.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
  have h0 := mul_nonneg hm'.le (mo0_nonneg (a := lo j x) h hw.le)
  have ha := rate_nonneg m ((1/2)^j)
  have h5 := two_thirds hm
  have h6 := pow_half j
  unfold sTerm fTerm bd
  rw [ite_eq_right c, toll_eq, rel_eq, cnt_eq]
  set N := (m:ℝ) * mo0 f (lo j x) ((1/2)^j)
  set w : ℝ := (1/2) ^ j
  have e1 : (2:ℝ)^j * (m:ℝ)^(2/3:ℝ) / (m ^ 2 * w) = rate m w := by
    rw [rate, div_eq_div_iff (by positivity) (by positivity), ← h5]
    linear_combination ((m:ℝ)^(2/3:ℝ) * (m:ℝ)^(4/3:ℝ) * w) * h6
  rw [show (600:ℝ≥0∞) = ENNReal.ofReal 600 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
  rw [← e1, tiny, e1, ← e1, dec, e1, ← e1]
  ring

/-- **A level of long parts.** -/
theorem long_level (h : QDens f) (hm : 0 < m) {j : ℕ} (hj : j < start k m) :
    ∫⁻ x, ENNReal.ofReal (2^j) * ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * bd f k m (lo j x) ((1/2)^j))
      ∂unitVol = ENNReal.ofReal (8 * (m:ℝ)^(-(1/3):ℝ) * 2^j) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have c : (1/2:ℝ) ^ start k m < (1/2) ^ j :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hj
  have e0 : (m:ℝ)^(2/3:ℝ) = (m:ℝ)^(-(1/3):ℝ) * m := by
    rw [← Real.rpow_add_one hm'.ne']; norm_num
  have h6 := pow_half j
  have e : ∀ x, ENNReal.ofReal (2^j) *
      ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * bd f k m (lo j x) ((1/2)^j)) =
      ENNReal.ofReal (8 * (m:ℝ)^(-(1/3):ℝ) * 2^j) *
        (ENNReal.ofReal (2^j) * ENNReal.ofReal (mo0 f (lo j x) ((1/2)^j))) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), bd, ite_eq_left c]
    refine congrArg ENNReal.ofReal ?_
    have hw : (1/2:ℝ) ^ j ≠ 0 := by positivity
    rw [e0, eq_div_of_mul_eq hw h6]
    generalize (1/2:ℝ) ^ j = w at hw
    field_simp
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    level_add (b := fun a w => ENNReal.ofReal (mo0 f a w)) (fun a w ha hw hb => by
      rw [← ENNReal.ofReal_add (mo0_nonneg h (by linarith)) (mo0_nonneg h (by linarith)),
        ← (moments h.nice ha hw hb).1])]
  have : mo0 f 0 1 = 1 := by rw [mo0, zero_add]; exact h.mass
  rw [this, ENNReal.ofReal_one, mul_one]

/-- **The last level.** -/
theorem last_level (h : QDens f) (hm : 0 < m) (hk : 1 ≤ k) (hG : 0 ≤ G) {d : ℕ}
    (hd : 2 * (G * (m * (1/2)^d)) ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (2^d) * ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * rss f (lo d x) ((1/2)^d))
      ∂unitVol ≤ ∫⁻ x, sTerm f k m d x ∂unitVol +
        ENNReal.ofReal (2 * ((m:ℝ)^(2/3:ℝ) * tl f G 0 1)) := by
  have hw : (0:ℝ) < (1/2) ^ d := by positivity
  have h1 : ∀ᵐ x ∂unitVol, ENNReal.ofReal (2^d) *
      ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * rss f (lo d x) ((1/2)^d)) ≤ sTerm f k m d x +
      ENNReal.ofReal (2 * (m:ℝ)^(2/3:ℝ)) *
        (ENNReal.ofReal (2^d) * ENNReal.ofReal (tl f G (lo d x) ((1/2)^d))) := unit_ae fun x hx => by
    obtain ⟨a1, a2⟩ := lo_range d hx
    have h2 := short_part (k := k) h hm hk a1 hw a2 hG hd
    have h3 := tl_nonneg (f := f) (G := G) (a := lo d x) hw.le
    rw [sTerm, toll_eq, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2:ℝ)^d * (m:ℝ)^(2/3:ℝ))
    linarith
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left (sTerm_meas f k m d), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    level_add (b := fun a w => ENNReal.ofReal (tl f G a w)) (fun a w ha hw hb => by
      rw [← ENNReal.ofReal_add (tl_nonneg (by linarith)) (tl_nonneg (by linarith)),
        tl_add h ha hw hb]), ← ENNReal.ofReal_mul (by positivity)]
  rw [mul_assoc]

/-- **The sum over all parts.** -/
theorem tr_cheap (h : QDens f) (hm : 0 < m) (hk : 1 ≤ k) (hG : 0 ≤ G) {d : ℕ}
    (hs : start k m ≤ d) (hd : 2 * (G * (m * (1/2)^d)) ≤ 1) :
    ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * tr (bd f k m) (rss f) d 0 1) ≤
      ENNReal.ofReal (8 * (m:ℝ)^(-(1/3):ℝ) * 2^start k m) +
      600 * ∫⁻ x, stepSum f k m x ∂unitVol +
      ENNReal.ofReal (3000000 / k) * ∫⁻ x, falseSum f m x ∂unitVol +
      ENNReal.ofReal (2 * ((m:ℝ)^(2/3:ℝ) * tl f G 0 1)) := by
  set c := ENNReal.ofReal (3000000 / (k:ℝ))
  set s0 := start k m with hs0
  let s : ℕ → ℝ≥0∞ := fun j => if s0 ≤ j then ∫⁻ x, sTerm f k m j x ∂unitVol else 0
  let t : ℕ → ℝ≥0∞ := fun j => ∫⁻ x, fTerm f m j x ∂unitVol
  let u : ℕ → ℝ≥0∞ := fun j => if j < s0 then ENNReal.ofReal (8 * (m:ℝ)^(-(1/3):ℝ) * 2^j) else 0
  have h1 : ∀ j, ∫⁻ x, ENNReal.ofReal (2^j) *
      ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * bd f k m (lo j x) ((1/2)^j)) ∂unitVol ≤
      u j + (600 * s j + c * t j) := fun j => by
    by_cases hj : j < s0
    · simp only [u, ite_eq_left hj]
      rw [long_level h hm hj]; exact le_self_add
    · simp only [u, s, t, ite_eq_right hj, ite_eq_left (not_lt.mp hj), zero_add]
      refine (lintegral_mono fun x => short_level h hm (not_lt.mp hj) x).trans_eq ?_
      rw [lintegral_add_left ((sTerm_meas f k m j).const_mul _),
        lintegral_const_mul _ (sTerm_meas f k m j), lintegral_const_mul _ (fTerm_meas f m j)]
  have hS : ∑ j ∈ Finset.range (d+1), s j ≤ ∫⁻ x, stepSum f k m x ∂unitVol := by
    have e : ∀ j, s j = ∫⁻ x, (if s0 ≤ j then sTerm f k m j x else 0) ∂unitVol := fun j => by
      by_cases hj : s0 ≤ j <;> simp [s, hj]
    simp only [e]
    rw [← lintegral_finsetSum _ fun j _ => by
      by_cases hj : s0 ≤ j
      · simpa only [ite_eq_left hj] using sTerm_meas f k m j
      · simp only [ite_eq_right hj]; exact measurable_const]
    exact lintegral_mono fun x => sum_le_tsum _
  have hF : ∑ j ∈ Finset.range d, t j ≤ ∫⁻ x, falseSum f m x ∂unitVol := by
    simp only [t]
    rw [← lintegral_finsetSum _ fun j _ => fTerm_meas f m j]
    exact lintegral_mono fun x => sum_le_tsum _
  have hU : ∑ j ∈ Finset.range d, u j ≤ ENNReal.ofReal (8 * (m:ℝ)^(-(1/3):ℝ) * 2^s0) := by
    have e : ∑ j ∈ Finset.range d, u j = ENNReal.ofReal (∑ j ∈ Finset.range d,
        if j < s0 then 8 * (m:ℝ)^(-(1/3):ℝ) * 2^j else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs <;> positivity]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [u]; split_ifs <;> simp
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : ∑ j ∈ Finset.range s0, (2:ℝ)^j ≤ 2^s0 := by
      rw [geom_sum_eq (by norm_num)]; norm_num
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      fun _ _ _ => by positivity).trans h2
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  refine (tr_ofReal (bd f k m) (rss f) (by positivity) d 0 1).trans ?_
  rw [tr_unit]
  have hl := last_level (k := k) h hm hk hG hd
  have hsd : s d = ∫⁻ x, sTerm f k m d x ∂unitVol := by simp only [s, ite_eq_left hs]
  rw [← hsd] at hl
  refine (add_le_add (Finset.sum_le_sum fun j _ => h1 j) hl).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_range_succ] at hS
  have h6 : s d ≤ 600 * s d := le_mul_of_one_le_left' (by norm_num)
  calc _ ≤ ENNReal.ofReal (8 * (m:ℝ)^(-(1/3):ℝ) * 2^s0) +
        (600 * ∑ j ∈ Finset.range d, s j + c * ∫⁻ x, falseSum f m x ∂unitVol) +
        (600 * s d + ENNReal.ofReal (2 * ((m:ℝ)^(2/3:ℝ) * tl f G 0 1))) := by gcongr
    _ = ENNReal.ofReal (8 * (m:ℝ)^(-(1/3):ℝ) * 2^s0) +
        600 * (∑ j ∈ Finset.range d, s j + s d) + c * ∫⁻ x, falseSum f m x ∂unitVol +
        ENNReal.ofReal (2 * ((m:ℝ)^(2/3:ℝ) * tl f G 0 1)) := by ring
    _ ≤ _ := by gcongr

end OracleCount.SquareRisk.Pilot
