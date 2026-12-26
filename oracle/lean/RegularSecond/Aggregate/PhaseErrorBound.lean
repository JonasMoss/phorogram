module

public import RegularSecond.Aggregate.PhaseFine
public import RegularSecond.Aggregate.PhaseDiag
public import RegularSecond.LineSpline.ErrorBound
public import RegularSecond.Select.Localize

/-! # Score error at the gap scale outside the exceptional counts -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (Ord ord_small below_gap)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases.Moving

open LineSpline
variable {b : ℕ → ℝ} {f v : ℝ → ℝ} {C c τ : ℝ} {m n : ℕ}

theorem exc_residual {d : ℝ → ℝ} (D : LineSpline.Dens univ f v C) {g : ℝ → ℝ} (E : Err univ (gap4 c n) f v g d) (hδ : 0 < gap4 c n)
    (hδ1 : gap4 c n ≤ 1) (hm : 0 < m) (hM : 0 < bestCount (LineSpline.pr v) n) (r : ℕ → ℝ) :
    |exc b f v d c (fun x => g x - f x) r n m| ≤
      2 * (rest (∫ x, v x ^ 2) C (gap4 c n) m (nrm d) * (m:ℝ)⁻¹ ^ 2) +
      2 * (|wave (b m) v (gap4 c n) m| * (m:ℝ)⁻¹ ^ 2) +
      √(∫ x, v x ^ 2) * (2 * (nrm d + √(2 * C * gap4 c n))) *
        (|(m:ℝ) - bestCount (LineSpline.pr v) n| * ((m:ℝ)⁻¹ * (bestCount (LineSpline.pr v) n)⁻¹ ^ 2 +
          (m:ℝ)⁻¹ ^ 2 * (bestCount (LineSpline.pr v) n)⁻¹)) + 2 * |r m| := by
  have h := exc_le (b m) D E hδ hδ1 hm hM
  unfold exc
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Fine.nrm_ord {g d : ℝ → ℝ} {r : ℕ → ℝ} (F : Fine b f v c τ n g d r) :
    Ord n (nrm d) 1 (-(1 / 8) + 1 / 200) := ⟨sqrt_nonneg _, by rw [one_mul]; exact F.slim⟩

/-- `exc_le` with orders. -/
theorem exc_ord (D : LineSpline.Dens univ f v C) {Kr Kw Ks Kd Kx k a q w d₀ x r₀ : ℝ} (O : Nums v c n)
    {g d : ℝ → ℝ} {r : ℕ → ℝ} (F : Fine b f v c τ n g d r) (hm : m ∈ menu n)
    (h1 : Ord n (rest (∫ x, v x ^ 2) C (gap4 c n) m (nrm d)) Kr (-(19 / 100)))
    (h2 : Ord n |wave (b m) v (gap4 c n) m| Kw w)
    (h3 : Ord n (√(∫ x, v x ^ 2) * (2 * (nrm d + √(2 * C * gap4 c n)))) Ks (-(12 / 100)))
    (h4 : Ord n |(m:ℝ) - bestCount (LineSpline.pr v) n| Kd d₀) (hi : Ord n (m:ℝ)⁻¹ k (-q)) (hq : q ≤ 1 / 3)
    (h5 : Ord n x Kx r₀)
    (ha : a = ((slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ))⁻¹)
    (r1 : -(19 / 100) - 2 * q ≤ r₀) (r2 : w - 2 * q ≤ r₀) (r3 : -(12 / 100) + d₀ - 2 * q - 1 / 3 ≤ r₀) :
    |exc b f v d c (fun x => g x - f x) r n m| ≤ (2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) +
      Ks * (Kd * (k * a ^ 2 + k ^ 2 * a)) + 2 * Kx) * (n:ℝ) ^ r₀ + (2 * |r m| - 2 * x) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hm0 := (O.menu m hm).1
  have two : Ord (n:ℝ) 2 2 0 := Ord.const (by norm_num)
  have hI := O.Mi
  rw [← ha] at hI
  have b1 := two.mul hn (h1.mul hn (hi.pow hn 2))
  have b2 := two.mul hn (h2.mul hn (hi.pow hn 2))
  have b3 := h3.mul hn (h4.mul hn ((hi.mul hn (hI.pow hn 2)).add hn1 ((hi.pow hn 2).mul hn hI)
    (c := -2 * q - 1 / 3) (by push_cast; linarith) (by push_cast; linarith)))
  have b4 := two.mul hn h5
  have := ((b1.add hn1 b2 (c := r₀) (by push_cast; linarith) (by push_cast; linarith)).add hn1 b3
    (c := r₀) le_rfl (by linarith)).add hn1 b4 (c := r₀) le_rfl (by linarith)
  have h6 := exc_residual (b := b) D F.err O.pos O.le hm0 O.Mpos r
  linarith [this.2]

section
variable (b : ℕ → ℝ) (D : LineSpline.Dens univ f v C) (hc : 0 < c)
include D hc

/-- Explicit uniform bound before imposing a tail hypothesis. -/
theorem exc_rate (hτ : τ ∈ Icc (0:ℝ) 1) (K₀ : ℝ) :
    ∃ L > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ g d r, Fine b f v c τ n g d r →
      ∀ m ∈ window (LineSpline.pr v) (1 / 20) n,
      |wave (b m) v (gap4 c n) m| ≤ K₀ * (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) →
        2 * |exc b f v d c (fun x => g x - f x) r n m| ≤
          2 * (n:ℝ)^(-(5/6 + 1/200):ℝ) +
          L * (n:ℝ)^(-(5/6):ℝ) * (τ * Shift.spread (b m) f (1/m)) := by
  have hA := D.energy_pos
  set a := (slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  obtain ⟨Kr, h1⟩ := rest_ord (c := c) D
  obtain ⟨Ks, h3⟩ := sg_ord (c := c) D
  set k := 2 * a⁻¹ with hk
  have hk0 : 0 < k := by positivity
  set Kf := 7 * k * c⁻¹ ^ 2 with hKf
  have hKf0 : 0 < Kf := by positivity
  refine ⟨4*Kf,by positivity,?_⟩
  filter_upwards [nums D hc, window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4),
    ord_small (2 * (Kr * k ^ 2) + 2 * (K₀ * k ^ 2) + Ks * (a ^ (4/5 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) +
      2 * 2) (a := -(5 / 6 + 1 / 100)) (b := -(5 / 6 + 1 / 200)) (ε := 1) (by norm_num) one_pos]
    with n O h4 h5 g d r F m hm hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hcl := h4 m hm
  obtain ⟨hmm, hmi⟩ := O.close m hcl
  obtain ⟨hm0, hmi1⟩ := O.menu m hmm
  have hd : Ord n |(m:ℝ) - bestCount (LineSpline.pr v) n| (a ^ (4/5 : ℝ)) (4 / 15) := by
    refine ⟨abs_nonneg _, (mem_window.mp hm).trans_eq ?_⟩
    rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num
  have b4 : Ord n (2 * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)) 2 (-(5 / 6 + 1 / 100)) := ⟨by positivity, le_rfl⟩
  have h8 := exc_ord D O F hmm (h1 O hmi1 F.nrm_ord)
    ⟨abs_nonneg _, hw⟩ (h3 O F.nrm_ord) hd hmi le_rfl b4 (a := a⁻¹) rfl
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := F.rand m hmm
  set S := (2 * (Kr * k ^ 2) + 2 * (K₀ * k ^ 2) + Ks * (a ^ (4/5 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) +
      2 * 2) * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)
  have h10 : S ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 200) : ℝ) := by
    rcases le_total 0 S with h | h
    · simpa using h5 S ⟨h, le_rfl⟩
    · exact h.trans (by positivity)
  have o := fac_ord O hmi
  rw [show (-(1 / 3) - 1 / 2 : ℝ) = -(5 / 6) by norm_num, ← hKf] at o
  have hb := mul_le_mul_of_nonneg_right o.2 (mul_nonneg hτ.1 (Shift.spread_nonneg (b m) f (1/m)))
  linarith only [h8,h9,h10,hb]

/-- **Where `wave` is small.** If $\tau\ne0$ the L¹ distances must be $o(1/\sqrt{\log n})$. -/
theorem exc_off (hτ : τ ∈ Icc (0:ℝ) 1) (K₀ : ℝ) (hL : ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    CloseTo (LineSpline.pr v) n m → τ * Shift.spread (b m) f (1 / m) ≤ η / √(log n)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ g d r, Fine b f v c τ n g d r → ∀ m ∈ window (LineSpline.pr v) (1 / 20) n,
      |wave (b m) v (gap4 c n) m| ≤ K₀ * (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) →
        2 * |exc b f v d c (fun x => g x - f x) r n m| ≤ η * Gap.gapScale (LineSpline.pr v) n := by
  have hA := D.energy_pos
  set a := (slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ)
  have ha : 0 < a := by positivity
  obtain ⟨L,hL0,hr⟩ := exc_rate b D hc hτ K₀
  filter_upwards [hr,below_gap hA (show 0 < η/2 by positivity),
    hL (η * √a / (2 * L)) (by positivity),
    window_near hA (by norm_num : (1/20:ℝ) < 1/4),eventually_ge_atTop 1]
    with n h1 h2 h3 h4 hn g d r F m hm hw
  have hsa : 0 < √a := sqrt_pos.mpr ha
  have e : Gap.gapScale (LineSpline.pr v) n = √a * (n:ℝ) ^ (-(5 / 6) : ℝ) / √(log n) := by
    rw [Spline.five_sixths hA hn, Gap.gapScale, ← mul_assoc, mul_inv_cancel₀ hsa.ne', one_mul, div_div]
  refine (h1 g d r F m hm hw).trans ((add_le_add h2
    (mul_le_mul_of_nonneg_left (h3 m (h4 m hm)) (by positivity))).trans ?_)
  rw [e]
  exact le_of_eq (by field_simp; ring)
end

end OracleCount.RegularSecond.Aggregate.Phases.Moving
