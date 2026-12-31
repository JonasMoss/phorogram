import RandomCuts.Steps
import Halving.Profile

/-! # The midpoint rule has a wave

Greedy splitting that may only cut at the middle has no limiting cost per unit of length in the
Brownian model. Along the lengths 16·2^j and 21·2^j the limits differ by at least 0.0035. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
variable {t l L : ℝ}

/-- The mean cost per unit of length. -/
def midRate (l : ℝ) : ℝ := midCost l / l

theorem prob_tail (ht : 0 ≤ t) : 1 - prob t ≤ 2*Real.exp (-(3*t^2/8)) := by
  obtain ⟨i, e⟩ := Halving.exp_sq
  rw [prob, ← probReal_compl_eq_one_sub measurableSet_Icc]
  have h := setIntegral_mono_set (s := (Icc (-t) t)ᶜ) (t := univ) i.integrableOn
    (ae_of_all _ fun z => (Real.exp_pos _).le) (ae_of_all _ fun z _ => trivial)
  rw [Measure.restrict_univ, e] at h
  have h2 := setIntegral_mono_on (s := (Icc (-t) t)ᶜ) (μ := nor) (f := fun _ => Real.exp (3*t^2/8))
    (integrable_const _).integrableOn i.integrableOn measurableSet_Icc.compl fun z hz => by
      have : t^2 ≤ z^2 := by
        by_contra hc
        push Not at hc
        exact hz (abs_le.mp (abs_le_of_sq_le_sq hc.le ht))
      gcongr
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 := h2.trans h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h3

theorem dens_tail (ht : 0 ≤ t) : 2*t*dens t ≤ t*Real.exp (-(t^2/2)) := by
  have hq := root_pi
  have h : (√(2*Real.pi))⁻¹ ≤ 1/2 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [dens_eq]
  have := mul_le_mul_of_nonneg_right h (mul_nonneg ht (Real.exp_pos (-(t^2/2))).le)
  linarith

/-- In a long interval the cut is made almost always. -/
theorem double (hL : 4 ≤ L) : 2*midCost (L/2) - √(L^3/16)*Real.exp (-(L^3/32)) ≤ midCost L ∧
    midCost L ≤ 2*midCost (L/2) + L^3/6*Real.exp (-(3*L^3/128)) := by
  have h0 : 0 < L := by linarith
  have h3 : 64 ≤ L^3 := by have := pow_le_pow_left₀ (by norm_num) hL 3; linarith
  have hx : 0 ≤ L^3/16 := by positivity
  have hs := Real.sq_sqrt hx
  have h := mid_step h0 (Real.sqrt_nonneg _) hs.symm
  have h1 := prob_tail (Real.sqrt_nonneg (L^3/16))
  have h2 := dens_tail (Real.sqrt_nonneg (L^3/16))
  have h4 : prob √(L^3/16) ≤ 1 := measureReal_le_one
  have h5 : 0 ≤ 2*√(L^3/16)*dens √(L^3/16) :=
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)
  obtain ⟨m1, m2⟩ := mid_mem (half_pos h0)
  rw [hs] at h1 h2
  rw [show L^3/16/2 = L^3/32 by ring] at h2
  rw [show 3*(L^3/16)/8 = 3*L^3/128 by ring] at h1
  have e : midCost L = 2*midCost (L/2) + (1 - prob √(L^3/16))*(L^3/12 - 1 - 2*(midCost (L/2)-1)) -
      2*√(L^3/16)*dens √(L^3/16) := by rw [h]; ring
  have p0 : 0 ≤ 1 - prob √(L^3/16) := by linarith
  have m3 : (L/2)^3 = L^3/8 := by ring
  constructor
  · have := mul_nonneg p0 (show 0 ≤ L^3/12 - 1 - 2*(midCost (L/2)-1) by linarith)
    linarith
  · have h6 := mul_le_mul_of_nonneg_left (show L^3/12 - 1 - 2*(midCost (L/2)-1) ≤ L^3/12 by linarith) p0
    have h7 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ L^3/12 by positivity)
    linarith

theorem rate_near (hL : 10 ≤ L) : |midRate (L/2) - midRate L| ≤ Real.exp (-(1.3*L)) := by
  have h0 : 0 < L := by linarith
  obtain ⟨h1, h2⟩ := double (by linarith : 4 ≤ L)
  have h3 : 1000 ≤ L^3 := by have := pow_le_pow_left₀ (by norm_num) hL 3; linarith
  have e : midRate (L/2) - midRate L = (2*midCost (L/2) - midCost L)/L := by
    unfold midRate; field_simp
  have hE := Real.exp_pos (-(3*L^3/128))
  have a1 : √(L^3/16)*Real.exp (-(L^3/32)) ≤ L^3/6*Real.exp (-(3*L^3/128)) := by
    have s1 : √(L^3/16) ≤ L^3/6 := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
    have s2 : Real.exp (-(L^3/32)) ≤ Real.exp (-(3*L^3/128)) := Real.exp_le_exp.mpr (by linarith)
    gcongr
  have a2 : L^3/6 ≤ Real.exp L := by
    have := Real.pow_div_factorial_le_exp L h0.le 3
    norm_num [Nat.factorial] at this; exact this
  have a3 : Real.exp (-(3*L^3/128)) ≤ Real.exp (-(2.3*L)) := by
    refine Real.exp_le_exp.mpr ?_
    have : 100*L ≤ L^3 := by nlinarith [mul_nonneg h0.le (show 0 ≤ L^2-100 by nlinarith)]
    linarith
  have a4 : L^3/6*Real.exp (-(3*L^3/128)) ≤ Real.exp (-(1.3*L)) := by
    calc _ ≤ Real.exp L * Real.exp (-(2.3*L)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have a5 : Real.exp (-(1.3*L)) ≤ Real.exp (-(1.3*L))*L := le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- The limit along the lengths L·2^j, and its distance from one early value. -/
theorem rate_limit (hL : 10 ≤ L) : ∃ A, Tendsto (fun j : ℕ => midRate (L*2^j)) atTop (𝓝 A) ∧
    |midRate (L/2) - A| ≤ 2*Real.exp (-(1.3*L)) := by
  have h (j : ℕ) : dist (midRate (L/2*2^j)) (midRate (L/2*2^(j+1))) ≤ 2*Real.exp (-(1.3*L))/2/2^j := by
    have h1 : (1:ℝ) + j ≤ 2^j := by
      have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) j
      norm_num at this; linarith
    have h2 := rate_near (L := L*2^j) (by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    rw [Real.dist_eq, show L/2*2^j = L*2^j/2 by ring, show L/2*2^(j+1) = L*2^j by rw [pow_succ]; ring]
    refine h2.trans ?_
    rw [mul_div_cancel_left₀ _ (two_ne_zero), le_div_iff₀ (by positivity)]
    have h3 : (2:ℝ)^j ≤ Real.exp j := by
      have := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) j
      rwa [← Real.exp_natCast_mul, mul_one] at this
    calc _ ≤ Real.exp (-(1.3*(L*2^j)))*Real.exp j := by gcongr
      _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two h)
  refine ⟨A, ((tendsto_add_atTop_iff_nat 1).mpr hA).congr fun j => ?_, ?_⟩
  · rw [show L/2*2^(j+1) = L*2^j by rw [pow_succ]; ring]
  · have := dist_le_of_le_geometric_two_of_tendsto₀ h hA
    simpa [Real.dist_eq] using this

theorem exp_far : Real.exp (-(1.3*16)) ≤ 1/10^8 ∧ Real.exp (-(1.3*10.5)) ≤ 1.22/10^6 ∧ Real.exp (-16) ≤ 1/10^6 := by
  have h1 := Real.exp_one_gt_d9.le
  have p (n : ℕ) : (2.7182818283:ℝ)^n ≤ Real.exp n := by
    have := pow_le_pow_left₀ (by norm_num) h1 n
    rwa [← Real.exp_natCast_mul, mul_one] at this
  have p13 := p 13
  have p16 := p 16
  have p20 := p 20
  have q := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.65 by norm_num)
  have key {y b : ℝ} (hb : 0 < b) (h : 1/b ≤ Real.exp y) : Real.exp (-y) ≤ b := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ hb (by rwa [← one_div])
  refine ⟨key (by norm_num) ?_, key (by norm_num) ?_, key (by norm_num) ?_⟩
  · have : Real.exp ((20:ℕ):ℝ) ≤ Real.exp (1.3*16) := Real.exp_le_exp.mpr (by norm_num)
    refine le_trans ?_ (p20.trans this)
    norm_num
  · rw [show (1.3*10.5:ℝ) = ((13:ℕ):ℝ) + 0.65 by norm_num, Real.exp_add]
    refine le_trans ?_ (mul_le_mul p13 q (by norm_num) (Real.exp_pos _).le)
    norm_num
  · refine le_trans ?_ (p16.trans_eq (by norm_num))
    norm_num

/-- **The midpoint rule has a wave.** In the Brownian model, cut an interval at its middle if that
lowers the cost, and go on in the two halves. The mean cost per unit of length converges along the
lengths 16·2^j and along 21·2^j, and the two limits differ by at least 0.0035. -/
theorem midpoint_wave : ∃ A B, Tendsto (fun j : ℕ => midCost (16*2^j)/(16*2^j)) atTop (𝓝 A) ∧
    Tendsto (fun j : ℕ => midCost (21*2^j)/(21*2^j)) atTop (𝓝 B) ∧
    0.72379 ≤ A ∧ B ≤ 0.7203 ∧ B + 0.0035 ≤ A := by
  obtain ⟨A, hA, dA⟩ := rate_limit (L := 16) (by norm_num)
  obtain ⟨B, hB, dB⟩ := rate_limit (L := 10.5) (by norm_num)
  obtain ⟨x1, x2, x3⟩ := exp_far
  have a1 := (double (L := 8) (by norm_num)).1
  have a2 := low4
  have b1 := up4
  have a3 : √((8:ℝ)^3/16) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have a4 : √((8:ℝ)^3/16)*Real.exp (-(8^3/32)) ≤ 6*(1/10^6) := by
    rw [show ((8:ℝ)^3/32) = 16 by norm_num]
    exact mul_le_mul a3 x3 (Real.exp_pos _).le (by norm_num)
  have dA' := abs_le.mp dA
  have dB' := abs_le.mp dB
  have rA : midRate (16/2) = midCost 8/8 := by unfold midRate; norm_num
  have rB : midRate (10.5/2) = midCost (21/4)/(21/4) := by unfold midRate; norm_num
  rw [rA] at dA'
  rw [rB] at dB'
  have hB' : Tendsto (fun j : ℕ => midCost (21*2^j)/(21*2^j)) atTop (𝓝 B) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr hB).congr fun j => ?_
    rw [show (10.5:ℝ)*2^(j+1) = 21*2^j by rw [pow_succ]; ring]; rfl
  norm_num at a1 a2 a4 b1 dA' dB' x1 x2
  refine ⟨A, B, hA, hB', ?_, ?_, ?_⟩ <;> norm_num <;> linarith [dA'.1, dA'.2, dB'.1, dB'.2]

/-- So the mean cost per unit of length has no limit. -/
theorem midpoint_no_limit : ¬∃ C, Tendsto (fun l => midCost l / l) atTop (𝓝 C) := by
  rintro ⟨C, hC⟩
  obtain ⟨A, B, hA, hB, -, -, h⟩ := midpoint_wave
  have far (a : ℝ) (ha : 0 < a) : Tendsto (fun j : ℕ => a*2^j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop ha
  have h1 := tendsto_nhds_unique hA (hC.comp (far 16 (by norm_num)))
  have h2 := tendsto_nhds_unique hB (hC.comp (far 21 (by norm_num)))
  rw [h1, h2] at h; norm_num at h

end OracleCount.RandomCuts
