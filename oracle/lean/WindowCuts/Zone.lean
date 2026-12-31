import WindowCuts.Rule
import WindowCuts.Tent
import WindowCuts.CartNode

/-! # The noise at the allowed cuts of one bin

The bin (a,c) lies within b of the fixed bin [s,s+r], and its allowed cuts within b of the middle. When `xi`
is drawn afresh as z, the noise at the fraction p is κ(p)(mz + α(p)). Here |m-1| and κ - 1 are of order b/r
and ε, and |α| is at most `move`, a movement of the path in three short windows, whose mean square is of order
b/r. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)
open Penalised.Extreme.Fast (WienerClock.amp WienerClock.point WienerClock.moment WienerClock.amp_avg WienerClock.amp_int)
open Penalised.Extreme.Fast.WienerClock (amp point)

variable {ε s r b a c p x y z : ℝ} {W : Path}

/-- A bin close to [s,s+r], with its allowed cuts. -/
structure Near (ε s r b a c : ℝ) : Prop where
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1/8
  s0 : 0 ≤ s
  b0 : 0 < b
  br : 64*b ≤ r
  a0 : 0 ≤ a
  ha : |a-s| ≤ b
  hc : |c-(s+r)| ≤ b
  hx : ∀ p ∈ win ε, |place a c p-(s+r/2)| ≤ b

/-- The scale of the noise. -/
def scl (r b a c : ℝ) : ℝ := √(r-4*b)/√(c-a)

/-- The effect of an uneven cut. -/
def kap (p : ℝ) : ℝ := (√(4*(p*(1-p))))⁻¹

/-- The noise at p that does not come from `xi`. -/
def off (s r b a c : ℝ) (W : ℝ → ℝ) (p : ℝ) : ℝ :=
  2*(W (place a c p) - xi s r b W*(√(r-4*b)/2) - (1-p)*W a - p*W c)/√(c-a)

/-- The movement of the path in the three windows. -/
def move (ε s r b : ℝ) (W : Path) : ℝ := 4/√r*(2*(amp (max (s-b) 0) (2*b) W + amp (s+r/2-b) (2*b) W + amp (s+r-b) (2*b) W) +
  ε*(|W (s+r/2-b) - W (s+b)| + |W (s+r-b) - W (s+r/2+b)|))

variable (H : Near ε s r b a c)
include H

theorem Near.r0 : 0 < r := by linarith [H.br, H.b0]

theorem Near.len : |c-a-r| ≤ 2*b ∧ r/2 ≤ c-a := by
  have h1 := abs_le.mp H.ha
  have h2 := abs_le.mp H.hc
  have := H.br
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith [H.b0]⟩

theorem Near.lt : a < c := by linarith [H.len.2, H.r0]

theorem Near.pin (hp : p ∈ win ε) : p ∈ Ioo (0:ℝ) 1 := win_sub (by linarith [H.ε1]) hp

theorem Near.redraw_at (z : ℝ) : redraw s r b (W, z) a = W a ∧ redraw s r b (W, z) c = W c ∧
    ∀ p ∈ win ε, redraw s r b (W, z) (place a c p) = W (place a c p) + (z - xi s r b W)*(√(r-4*b)/2) := by
  have h1 := abs_le.mp H.ha
  have h2 := abs_le.mp H.hc
  have br := H.br
  have b0 := H.b0
  have h4 : 4*b < r := by linarith
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · rw [redraw_apply, tent_out h4 (Or.inl (by linarith)) b0.le, mul_zero, add_zero]
  · rw [redraw_apply, tent_out h4 (Or.inr (by linarith)) b0.le, mul_zero, add_zero]
  · have h3 := abs_le.mp (H.hx p hp)
    rw [redraw_apply, tent_mid h4 b0.le (by linarith) (by linarith)]

theorem Near.noise (z : ℝ) (hp : p ∈ win ε) :
    noi (redraw s r b (W, z)) a c p = kap p*(scl r b a c*z + off s r b a c W p) := by
  have e := H.redraw_at (W := W) z
  have L0 := sub_pos.mpr H.lt
  have p0 := H.pin hp
  have q0 : 0 < p*(1-p) := mul_pos p0.1 (sub_pos.mpr p0.2)
  rw [noi_eq H.lt p0, e.1, e.2.1, e.2.2 p hp, Real.sqrt_mul L0.le, kap, scl, off, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq two_pos.le]
  have s1 := (Real.sqrt_pos.mpr L0).ne'
  have s2 := (Real.sqrt_pos.mpr q0).ne'
  field_simp
  ring

theorem Near.bias (hp : p ∈ win ε) : half (c-a) p = √((c-a)^3)/4/kap p := by
  have L0 := sub_pos.mpr H.lt
  have p0 := H.pin hp
  have q0 : 0 < p*(1-p) := mul_pos p0.1 (sub_pos.mpr p0.2)
  rw [half, Real.sqrt_mul (by positivity), kap, div_inv_eq_mul, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq two_pos.le]
  ring

theorem Near.kap_mem (hp : p ∈ win ε) : 1 ≤ kap p ∧ kap p ≤ 1+4*ε := by
  have p0 := H.pin hp
  have q0 : 0 < p*(1-p) := mul_pos p0.1 (sub_pos.mpr p0.2)
  have e0 := H.ε0
  have e1 := H.ε1
  have r0 : 0 < √(4*(p*(1-p))) := Real.sqrt_pos.mpr (by positivity)
  have r1 : √(4*(p*(1-p))) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (2*p-1)])
  refine ⟨(one_le_inv₀ r0).mpr r1, ?_⟩
  rw [kap, inv_le_iff_one_le_mul₀ r0, mul_comm]
  have hq : (2*p-1)^2 ≤ (2*ε)^2 := by
    rw [sq_le_sq, abs_of_nonneg (by linarith : 0 ≤ 2*ε), abs_le]; constructor <;> linarith [hp.1, hp.2]
  have : (1+4*ε)⁻¹ ≤ √(4*(p*(1-p))) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    have : 1-4*ε^2 ≤ 4*(p*(1-p)) := by nlinarith
    have : (1-4*ε^2)*(1+4*ε)^2 ≤ 4*(p*(1-p))*(1+4*ε)^2 := by gcongr
    have : 1 ≤ (1-4*ε^2)*(1+4*ε)^2 := by
      have : (1-4*ε^2)*(1+4*ε)^2 - 1 = ε*(8+12*ε-32*ε^2-64*ε^3) := by ring
      have : 0 ≤ 8+12*ε-32*ε^2-64*ε^3 := by nlinarith [mul_nonneg e0 e0, mul_nonneg (mul_nonneg e0 e0) e0]
      nlinarith [mul_nonneg e0 this]
    linarith
  rwa [inv_le_iff_one_le_mul₀ (by linarith)] at this

theorem Near.scl_mem : |scl r b a c-1| ≤ 12*b/r := by
  have L := H.len
  have L1 := abs_le.mp L.1
  have r0 := H.r0
  have b0 := H.b0
  have br := H.br
  have L0 := sub_pos.mpr H.lt
  have q0 : 0 < r-4*b := by linarith
  set m := scl r b a c
  have m0 : 0 ≤ m := by simp only [m, scl]; positivity
  have m2 : m^2 = (r-4*b)/(c-a) := by simp only [m, scl]; rw [div_pow, Real.sq_sqrt q0.le, Real.sq_sqrt L0.le]
  have h1 : |m-1| ≤ |m^2-1| := by
    rw [show m^2-1 = (m-1)*(m+1) by ring, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
  refine h1.trans ?_
  have : m^2-1 = (r-4*b-(c-a))/(c-a) := by rw [m2]; field_simp
  rw [this, abs_div, abs_of_pos L0, div_le_div_iff₀ L0 r0]
  have : |r-4*b-(c-a)| ≤ 6*b := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |r-4*b-(c-a)| * r ≤ 6*b*r := by gcongr
    _ = 12*b*(r/2) := by ring
    _ ≤ _ := by gcongr; exact L.2

theorem Near.off_le (hp : p ∈ win ε) : |off s r b a c W p| ≤ move ε s r b W := by
  have L := H.len
  have h1 := abs_le.mp H.ha
  have h2 := abs_le.mp H.hc
  have h3 := abs_le.mp (H.hx p hp)
  have b0 := H.b0
  have br := H.br
  have r0 := H.r0
  have e0 := H.ε0
  have L0 := sub_pos.mpr H.lt
  have d0 : 0 < 2*b := by linarith
  have p0 := H.pin hp
  have m1 := le_max_left (s-b) 0
  have m2 : max (s-b) 0 ≤ a := max_le (by linarith) H.a0
  have m3 : max (s-b) 0 ≤ s+b := max_le (by linarith) (by linarith [H.s0])
  have k1 := abs_le.mp (point W d0 (a := max (s-b) 0) (x := a) ⟨m2, by linarith⟩)
  have k2 := abs_le.mp (point W d0 (a := max (s-b) 0) (x := s+b) ⟨m3, by linarith⟩)
  have k3 := abs_le.mp (point W d0 (a := s+r/2-b) (x := place a c p) ⟨by linarith, by linarith⟩)
  have k4 := abs_le.mp (point W d0 (a := s+r/2-b) (x := s+r/2+b) ⟨by linarith, by linarith⟩)
  have k5 := abs_le.mp (point W d0 (a := s+r-b) (x := c) ⟨by linarith, by linarith⟩)
  set M1 := amp (max (s-b) 0) (2*b) W
  set M2 := amp (s+r/2-b) (2*b) W
  set M3 := amp (s+r-b) (2*b) W
  set D1 := W (s+r/2-b) - W (s+b)
  set D2 := W (s+r-b) - W (s+r/2+b)
  have q0 : 0 < √(r-4*b) := Real.sqrt_pos.mpr (by linarith)
  have hxi : xi s r b W*(√(r-4*b)/2) = (D1-D2)/2 := by
    have : xi s r b W = (D1-D2)/√(r-4*b) := rfl
    rw [this, div_mul_div_comm, mul_comm (√(r-4*b)) 2, mul_div_mul_right _ _ q0.ne']
  set e1 := (W (place a c p) - W (s+r/2-b)) + (W (s+b) - W a)
  set e2 := (W c - W (s+r-b)) + (W (s+r/2+b) - W (place a c p))
  have eq : W (place a c p) - xi s r b W*(√(r-4*b)/2) - (1-p)*W a - p*W c =
      (1-p)*e1 - p*e2 + (1-2*p)*((D1+D2)/2) := by rw [hxi]; simp only [e1, e2, D1, D2]; ring
  have a1 : |e1| ≤ 2*(M1+M2+M3) := by rw [abs_le]; constructor <;> simp only [e1] <;> linarith
  have a2 : |e2| ≤ 2*(M1+M2+M3) := by rw [abs_le]; constructor <;> simp only [e2] <;> linarith
  have a3 : |(1-2*p)*((D1+D2)/2)| ≤ ε*(|D1|+|D2|) := by
    rw [abs_mul]
    have : |1-2*p| ≤ 2*ε := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have : |(D1+D2)/2| ≤ (|D1|+|D2|)/2 := by rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
    calc _ ≤ 2*ε*((|D1|+|D2|)/2) := by gcongr
      _ = _ := by ring
  have hN : |(1-p)*e1 - p*e2 + (1-2*p)*((D1+D2)/2)| ≤ 2*(M1+M2+M3) + ε*(|D1|+|D2|) := by
    have c1 : |(1-p)*e1| ≤ (1-p)*(2*(M1+M2+M3)) := by
      rw [abs_mul, abs_of_pos (sub_pos.mpr p0.2)]; exact mul_le_mul_of_nonneg_left a1 (sub_pos.mpr p0.2).le
    have c2 : |p*e2| ≤ p*(2*(M1+M2+M3)) := by
      rw [abs_mul, abs_of_pos p0.1]; exact mul_le_mul_of_nonneg_left a2 p0.1.le
    have := abs_add_le ((1-p)*e1 - p*e2) ((1-2*p)*((D1+D2)/2))
    have := abs_sub ((1-p)*e1) (p*e2)
    linarith
  have s0 := Real.sqrt_pos.mpr r0
  have s1 : √r ≤ 2*√(c-a) := by
    rw [show 2*√(c-a) = √(4*(c-a)) by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq two_pos.le]]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [off, eq, abs_div, abs_mul, abs_two, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr L0)]
  change _ ≤ 4/√r*(2*(M1+M2+M3) + ε*(|D1|+|D2|))*√(c-a)
  set T := 2*(M1+M2+M3) + ε*(|D1|+|D2|)
  have T0 : 0 ≤ T := (abs_nonneg _).trans hN
  have : 2 ≤ 4/√r*√(c-a) := by rw [div_mul_eq_mul_div, le_div_iff₀ s0]; linarith
  calc _ ≤ 2*T := by gcongr
    _ ≤ 4/√r*√(c-a)*T := by gcongr
    _ = _ := by ring

/-- **One bin for a fixed path outside.** -/
theorem Near.node (W : Path) : Node (scl r b a c) (√((c-a)^3)/4) (move ε s r b W) (4*ε)
    (sInf (off s r b a c W '' win ε)) kap (off s r b a c W) (win ε) := by
  have hm : (1/2:ℝ) ∈ win ε := by constructor <;> linarith [H.ε0]
  have b1 : 12*b/r ≤ 1/2 := by rw [div_le_iff₀ H.r0]; linarith [H.br, H.b0]
  refine ⟨H.scl_mem.trans b1, by positivity, (abs_nonneg _).trans (H.off_le hm), by linarith [H.ε0], by linarith [H.ε1],
    fun p hp => (H.kap_mem hp).1, fun p hp => (H.kap_mem hp).2, fun p hp => H.off_le hp, ?_, ⟨_, hm⟩⟩
  refine isGLB_csInf (Set.Nonempty.image _ ⟨_, hm⟩) ⟨-move ε s r b W, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (abs_le.mp (H.off_le hp)).1

omit H in
theorem kap_half : kap (1/2) = 1 := by unfold kap; norm_num

end OracleCount.RandomCuts.WindowCuts
