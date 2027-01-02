import TameRate.SteadySum
import TameRate.Cheap

/-! # From the sides of points to [0,1]

`Both f u v`: on [u,v] the loss is of order ∫ low from both sides, up to multiples of n^(-2/3). This holds on a small
interval on each side of each point, if the side is steady or the rate is integrable there (`Fine`). Adjacent intervals
can be joined, and [0,1] is compact (`both_unit`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {n : ℕ} {s : Bool} {p R r k u v w : ℝ}

/-- The loss on [u,v] is of order ∫ low, up to n^(-2/3). -/
def Both (f : ℝ → ℝ) (u v : ℝ) : Prop := ∃ c > 0, ∃ A ≥ 0, ∃ D ≥ 0, ∀ᶠ n : ℕ in atTop,
  Floor f n u v (c * (∫ x in u..v, low f n x) - D * (n:ℝ)^(-(2/3):ℝ)) ∧
  Costs f n u v (n * (A * (∫ x in u..v, low f n x) + D * (n:ℝ)^(-(2/3):ℝ)))

theorem Both.join (hf : SDens f) (h : Both f u v) (h' : Both f v w) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w)
    (hw : w ≤ 1) : Both f u w := by
  obtain ⟨c, hc, A, hA, D, hD, h⟩ := h
  obtain ⟨c', hc', A', hA', D', hD', h'⟩ := h'
  refine ⟨min c c', lt_min hc hc', max A A', le_max_of_le_left hA, D+D', by positivity, ?_⟩
  filter_upwards [h, h'] with n ⟨a1, a2⟩ ⟨b1, b2⟩
  have e := intervalIntegral.integral_add_adjacent_intervals (low_int hf n u v) (low_int hf n v w)
  have i1 := low_int_nonneg hf n huv
  have i2 := low_int_nonneg hf n hvw
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  rw [← e]
  constructor
  · refine (a1.join hf b1 hu huv hvw hw).mono ?_
    have h1 := mul_le_mul_of_nonneg_right (min_le_left c c') i1
    have h2 := mul_le_mul_of_nonneg_right (min_le_right c c') i2
    rw [mul_add, add_mul]; linarith
  · refine (a2.join b2 huv hvw).mono ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hn
    have h1 := mul_le_mul_of_nonneg_right (le_max_left A A') i1
    have h2 := mul_le_mul_of_nonneg_right (le_max_right A A') i2
    rw [mul_add, add_mul]; linarith

/-- One side of p, on which f² and its derivative are monotone and the rate is integrable. -/
structure Flat (f : ℝ → ℝ) (s : Bool) (p R : ℝ) : Prop where
  pos : 0 < R
  diff : DifferentiableOn ℝ f (Ioo (lft s p 0 R) (rgt s p 0 R))
  mono : Mono (SquareRisk.sq f) (Ioo (lft s p 0 R) (rgt s p 0 R))
  mono' : Mono (deriv (SquareRisk.sq f)) (Ioo (lft s p 0 R) (rgt s p 0 R))
  rate : IntervalIntegrable (TameRisk.rate f) volume (lft s p 0 R) (rgt s p 0 R)

/-- Near p, on one side, the rate is integrable or f is steady. -/
def Fine (f : ℝ → ℝ) (s : Bool) (p : ℝ) : Prop := ∃ R, Flat f s p R ∨ ∃ k, Steady f s p R k

theorem Flat.both (h : Flat f s p R) (hf : SDens f) (hr : 0 < r) (hrR : r ≤ R) :
    Both f (lft s p 0 r) (rgt s p 0 r) := by
  have hi := side_in (s := s) (p := p) le_rfl hrR
  have hs : Ioo (lft s p 0 r) (rgt s p 0 r) ⊆ Ioo (lft s p 0 R) (rgt s p 0 R) := Ioo_subset_Ioo hi.1 hi.2
  have hl := lft_le (s := s) (p := p) hr.le
  have e : rgt s p 0 r = lft s p 0 r + r := by have := rgt_sub_lft (s := s) (p := p) (a := 0) (b := r); linarith
  have hR : IntervalIntegrable (TameRisk.rate f) volume (lft s p 0 r) (rgt s p 0 r) := by
    refine h.rate.mono_set ?_
    rw [uIcc_of_le hl, uIcc_of_le (hi.1.trans (hl.trans hi.2))]
    exact Icc_subset_Icc hi.1 hi.2
  obtain ⟨D, hD, hc⟩ : ∃ D, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, Costs f n (lft s p 0 r) (rgt s p 0 r) ((n:ℝ)^(1/3:ℝ)*D) := by
    have h1 := h.diff.mono hs
    have h2 : Mono (SquareRisk.sq f) _ := h.mono.imp (·.mono hs) (·.mono hs)
    have h3 : Mono (deriv (SquareRisk.sq f)) _ := h.mono'.imp (·.mono hs) (·.mono hs)
    rw [e] at h1 h2 h3 hR ⊢
    exact cheap_costs hf hr h1 h2 h3 hR
  set I := ∫ x in lft s p 0 r..rgt s p 0 r, TameRisk.rate f x with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hl (rate_nonneg' hf.nonneg)
  refine ⟨1, one_pos, 0, le_rfl, D+I, by positivity, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hp : 0 < (n:ℝ)^(-(2/3):ℝ) := by positivity
  constructor
  · refine (Floor.zero hl).mono ?_
    have h1 : ∫ x in lft s p 0 r..rgt s p 0 r, low f n x ≤ (n:ℝ)^(-(2/3):ℝ)*I := by
      rw [hI, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hl (low_int hf _ _ _) (hR.const_mul _) fun x _ => min_le_right _ _
    nlinarith
  · refine hn.mono ?_
    have e : (n:ℝ)*(n:ℝ)^(-(2/3):ℝ) = (n:ℝ)^(1/3:ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (n:ℝ)]; rw [← Real.rpow_add hn']; norm_num
    rw [zero_mul, zero_add, ← mul_assoc, mul_comm (n:ℝ), mul_assoc, e]
    have : 0 ≤ (n:ℝ)^(1/3:ℝ)*I := by positivity
    linarith

theorem Steady.both (h : Steady f s p R k) (hf : SDens f) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → Both f (lft s p 0 r) (rgt s p 0 r) := by
  have h1 := (side_zero (s := s) (p := p) hf.int).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.mp h1
  obtain ⟨c, hc, H⟩ := steady_floor h.kpos h.kone
  have hk := h.kpos
  refine ⟨min e R, lt_min he h.pos, fun r hr hre => ?_⟩
  have hrR := hre.trans_le (min_le_right _ _)
  have h3 := h2 (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hre.trans_le (min_le_left _ _))
  rw [← hf.prim_sub] at h3
  have hf0 := h.fpos r ⟨hr, hrR⟩
  refine ⟨c, hc, 16*(4/k)^4, by positivity, 0, le_rfl, ?_⟩
  have h4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/2/(r*f (pt s p r)))
  filter_upwards [h4, eventually_ge_atTop 2] with n hn hn2
  rw [div_le_iff₀ (by positivity)] at hn
  rw [zero_mul, sub_zero, add_zero]
  exact ⟨H hf hn2 h hr hrR h3.le, steady_costs hf h hr hrR hn⟩

theorem Fine.both (h : Fine f s p) (hf : SDens f) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → Both f (lft s p 0 r) (rgt s p 0 r) := by
  obtain ⟨R, h | ⟨k, h⟩⟩ := h
  · exact ⟨R, h.pos, fun r hr hrR => h.both hf hr hrR.le⟩
  · exact h.both hf

/-- **From the points to [0,1].** -/
theorem both_unit (hf : SDens f) (h1 : ∀ p ∈ Ico (0:ℝ) 1, Fine f true p) (h2 : ∀ p ∈ Ioc (0:ℝ) 1, Fine f false p) :
    Both f 0 1 := by
  have hR (p) (hp : p ∈ Ico (0:ℝ) 1) : ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → Both f p (p+r) := by
    simpa [lft, rgt] using (h1 p hp).both hf
  have hL (p) (hp : p ∈ Ioc (0:ℝ) 1) : ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → Both f (p-r) p := by
    simpa [lft, rgt] using (h2 p hp).both hf
  let S : Set ℝ := {x | 0 < x ∧ x ≤ 1 ∧ Both f 0 x}
  have hb : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    obtain ⟨r, hr, h⟩ := hR 0 ⟨le_rfl, one_pos⟩
    have h3 : 0 < min r 1 := lt_min hr one_pos
    have h4 := min_le_left r 1
    have h5 := min_le_right r 1
    have := h (min r 1/2) (by linarith) (by linarith)
    rw [zero_add] at this
    exact ⟨_, by linarith, by linarith, this⟩
  set z := sSup S
  have hz0 : 0 < z := hx₀.1.trans_le (le_csSup hb hx₀)
  have hz1 : z ≤ 1 := csSup_le ⟨x₀, hx₀⟩ fun x hx => hx.2.1
  have hz : Both f 0 z := by
    obtain ⟨r, hr, h⟩ := hL z ⟨hz0, hz1⟩
    obtain ⟨y, hy, hyz⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ (by linarith : z - r < z)
    rcases (le_csSup hb hy).eq_or_lt with h3 | h3
    · rw [show z = y from h3.symm]; exact hy.2.2
    · have h3 : y < z := h3
      have := h (z-y) (by linarith) (by linarith)
      rw [sub_sub_cancel] at this
      exact hy.2.2.join hf this le_rfl hy.1.le h3.le hz1
  rcases hz1.eq_or_lt with h3 | h3
  · exact h3 ▸ hz
  · exfalso
    obtain ⟨r, hr, h⟩ := hR z ⟨hz0.le, h3⟩
    have h4 : 0 < min r (1-z) := lt_min hr (by linarith)
    have h5 := min_le_left r (1-z)
    have h6 := min_le_right r (1-z)
    have h7 := hz.join hf (h (min r (1-z)/2) (by linarith) (by linarith)) le_rfl hz0.le (by linarith) (by linarith)
    have h8 : z + min r (1-z)/2 ≤ z := le_csSup hb ⟨by linarith, by linarith, h7⟩
    linarith

end OracleCount.TameRate
