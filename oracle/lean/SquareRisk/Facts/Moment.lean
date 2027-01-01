module

public import SquareRisk.Facts.Shell

/-! # Fact (F4): more than four moments

If the roughness of g at x is at most B³, then g(x) is at most a constant times B. The increments of
the means of g on intervals that shrink to x are at most B³ |I| and at most a constant times
|I|^(1-1/p). The weights 1/3 and 2/3 give B |I|^(1-2/(3p)), which has a finite sum as p > 2/3. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f g : ℝ → ℝ} {p V B x l r : ℝ}

/-- One interval is a family. -/
theorem single (hV : RoughLE g p V) (hp : 0 < p) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    bias g l r ≤ V^(2/p) * (r-l)^(3-2/p) := by
  have h1 := hV {(l,r)} ⟨fun I hI => by rw [Finset.mem_singleton.mp hI]; exact ⟨hl, hlr, hr⟩,
    by simp⟩
  have hL := sub_pos.mpr hlr
  have hb := bias_nonneg (f := g) hlr.le
  rw [Finset.sum_singleton] at h1
  simp only at h1
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2/p)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hL.le, show p/2*(2/p) = 1 by field_simp, Real.rpow_one] at h2
  calc bias g l r = bias g l r/(r-l) * (r-l)^((1-p)*(2/p)) * (r-l)^(3-2/p) := by
        rw [mul_assoc, ← Real.rpow_add hL, show (1-p)*(2/p) + (3-2/p) = 1 by field_simp; ring,
          Real.rpow_one, div_mul_cancel₀ _ hL.ne']
    _ ≤ _ := by gcongr

/-- Both bounds together. -/
theorem single_flat (hV : RoughLE g p V) (hp : 0 < p) (hF : Flat g 0 1 (B^3) x)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (h1 : l ≤ x) (h2 : x ≤ r) :
    bias g l r ≤ B^2 * (V^(2/p))^(2/3:ℝ) * ((r-l)^(1-2/(3*p)))^2 * (r-l) := by
  have hL := sub_pos.mpr hlr
  have hb := bias_nonneg (f := g) hlr.le
  have hV0 : 0 ≤ V := by simpa using hV ∅ family_empty
  have a1 := Real.rpow_le_rpow hb (hF l r hl hlr hr h1 h2) (by norm_num : (0:ℝ) ≤ 1/3)
  have a2 := Real.rpow_le_rpow hb (single hV hp hl hlr hr) (by norm_num : (0:ℝ) ≤ 2/3)
  have e1 : ((B^3)^2*(r-l)^3)^(1/3:ℝ) = B^2*(r-l) := by
    rw [show (B^3)^2*(r-l)^3 = (B^2*(r-l))^3 by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [e1] at a1
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL.le] at a2
  calc bias g l r = bias g l r^(1/3:ℝ) * bias g l r^(2/3:ℝ) := by
        rw [← Real.rpow_add' hb (by norm_num)]; norm_num
    _ ≤ (B^2*(r-l)) * ((V^(2/p))^(2/3:ℝ) * (r-l)^((3-2/p)*(2/3))) := by gcongr
    _ = _ := by
      rw [show (3-2/p)*(2/3) = (1-2/(3*p))*(2:ℕ) by push_cast; field_simp,
        Real.rpow_mul hL.le, Real.rpow_natCast]
      ring

/-- **The value of g from its roughness.** -/
theorem value_le (h : Loc g) (hV : RoughLE g p V) (hp : 2/3 < p) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B x : ℝ), 1 ≤ B → x ∈ Ioo (0:ℝ) 1 → Leb g x → Flat g 0 1 (B^3) x → g x ≤ C*B := by
  have hp0 : 0 < p := by linarith
  have hV0 : 0 ≤ V := by simpa using hV ∅ family_empty
  set D := (V^(2/p))^(2/3:ℝ)
  have hD : 0 ≤ D := by positivity
  set q := (1/2:ℝ)^(1-2/(3*p))
  have hq1 : q < 1 := by
    refine Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr ?_)
    rw [div_lt_one (by positivity)]; linarith
  have hq0 : 0 ≤ q := by positivity
  have hS : 0 ≤ 2*√D/(1-q) := div_nonneg (by positivity) (by linarith)
  refine ⟨|avg g 0 1| + 2*√D/(1-q), by positivity, fun B x hB hx hL hF => ?_⟩
  have h1 := dist_le_of_le_geometric_of_tendsto₀ q (2*√D*B) hq1 (fun i : ℕ => ?_)
    (hL 0 1 one_pos hx.1.le hx.2.le)
  · rw [Real.dist_eq] at h1
    simp only [pow_zero, div_one, sub_zero, sub_self, add_sub_cancel] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : 2*√D*B/(1-q) = 2*√D/(1-q)*B := by ring
    rw [h3] at h2
    have h4 := le_abs_self (avg g 0 1)
    have h5 := le_mul_of_one_le_right (abs_nonneg (avg g 0 1)) hB
    linarith
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hp2 : (0:ℝ) < 2^i := by positivity
  rw [Real.dist_eq, abs_sub_comm]
  set a := x/2^i
  set b := (1-x)/2^i
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have ha1 : a ≤ x := div_le_self hx0.le (one_le_pow₀ (by norm_num))
  have hb1 : b ≤ 1-x := div_le_self hx1.le (one_le_pow₀ (by norm_num))
  have e1 : (x-0)/2^(i+1) = a/2 := by simp only [a]; rw [pow_succ]; field_simp; ring
  have e2 : (1-x)/2^(i+1) = b/2 := by simp only [b]; rw [pow_succ]; field_simp
  have e3 : a + b = (1/2)^i := by simp only [a, b]; rw [← add_div]; simp
  rw [e1, e2, sub_zero]
  have h7 := avg_sub_sq h (l := x-a) (a := x-a/2) (b := x+b/2) (r := x+b) (by linarith)
    (by linarith) (by linarith)
  have h8 := single_flat hV hp0 hF (l := x-a) (r := x+b) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  rw [show x+b-(x-a) = (1/2)^i by rw [← e3]; ring] at h8
  rw [show x+b/2-(x-a/2) = (1/2)^i/2 by rw [← e3]; ring] at h7
  have e4 : ((1/2:ℝ)^i)^(1-2/(3*p)) = q^i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  rw [e4] at h8
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h9 : (1/2:ℝ)^i/2 * (avg g (x-a/2) (x+b/2) - avg g (x-a) (x+b))^2 ≤
      (1/2:ℝ)^i/2 * (2*(B^2*D*(q^i)^2)) := (h7.trans h8).trans_eq (by ring)
  refine (le_of_mul_le_mul_left h9 (by positivity)).trans ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD]
  have : 0 ≤ B^2*D*(q^i)^2 := by positivity
  linarith

/-- **(F4).** -/
theorem moment (h : Nice f) (hV : RoughLE (sq f) p V) (hp : 2/3 < p) :
    ∃ δ : ℝ, 0 < δ ∧ Integrable (fun x => f x ^ (4+δ)) unitVol := by
  obtain ⟨C, hC, hv⟩ := value_le h.two hV hp
  set s := 2 + (3*p-2)/2
  have hs : 0 < s := by simp only [s]; linarith
  refine ⟨3*p-2, by linarith, ?_⟩
  have hq : (2:ℝ)^s * (8:ℝ)^(-p) < 1 := by
    rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp only [s]; linarith)
  obtain ⟨Φ, hm, hi, hb⟩ := shell hV (by linarith) (φ := fun k => C^s * ((2:ℝ)^s)^k)
    (fun k => by positivity) (by
      have := (summable_geometric_of_lt_one (by positivity) hq).mul_left (C^s*(2:ℝ)^s)
      refine this.congr fun k => ?_
      rw [mul_pow, pow_succ]; ring)
  refine ⟨(h.one.meas.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.rpow_nonneg (h.nonneg x) _)]
  refine (lintegral_mono_ae ?_).trans_lt hi.lt_top
  filter_upwards [hb, ae_Ioo, ae_restrict_of_ae (ae_leb h.two)] with x ⟨k, hk, hk'⟩ hx hL
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hk'
  have h1 := hv (2^k) x (one_le_pow₀ (by norm_num)) hx hL (by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact hk)
  calc f x^(4+(3*p-2)) = (sq f x)^s := by
        rw [sq, ← Real.rpow_natCast, ← Real.rpow_mul (h.nonneg x)]
        congr 1; simp only [s]; push_cast; ring
    _ ≤ (C*2^k)^s := Real.rpow_le_rpow (sq_nonneg _) h1 hs.le
    _ = _ := by
      rw [Real.mul_rpow hC (by positivity), ← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num),
        mul_comm (k:ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]

end OracleCount.SquareRisk.Facts
