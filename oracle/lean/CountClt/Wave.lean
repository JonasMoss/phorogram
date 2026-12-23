module

public import CountClt.WaveLaw
public import CountClt.WaveHalfMean
import Mathlib.Tactic

/-! # Few bins for a square wave

Step 2 of the lower bound for the variance, section 7 of `oracle/notes/clt-lean.md`. The sample is a
Poisson sample with density f(1+h), where h is the square wave with height R¹⁶ n^{-1/3} on L cells.
The density in the loss is f. Then the number of bins in the window is at most C (L/R) n^{1/3} in
the mean, plus a term for the part of the interval outside the window (`wave_few`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

variable {f : ℝ → ℝ} {q : ℕ → ℝ} {L n i j : ℕ} {m κ l r x z T b lo hi Λ : ℝ}

/-! ### Facts about the wave -/

theorem HalfCells.wave_sq_inner (h : HalfCells f q L m) (hi : i < 2*L) (h1 : q i ≤ l)
    (hlr : l ≤ r) (h2 : r ≤ q (i+1)) :
    ∫ x in l..r, (f x * wave q L κ x)^2 = ((-1)^i*κ)^2*∫ x in l..r, f x ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume r] with x hx hx'
  rw [uIoc_of_le hlr] at hx'
  rw [h.wave_eq hi ⟨h1.trans hx'.1.le, (hx'.2.lt_of_ne hx).trans_le h2⟩]; ring

theorem HalfCells.wave_sq_side (h : HalfCells f q L m) (hlr : l ≤ r)
    (h1 : r ≤ q 0 ∨ q (2*L) ≤ l) : ∫ x in l..r, (f x * wave q L κ x)^2 = 0 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
  filter_upwards [Measure.ae_ne volume r] with x hx hx'
  rw [uIoc_of_le hlr] at hx'
  rw [h.wave_out fun h2 => ?_, mul_zero, zero_pow two_ne_zero]
  rcases h1 with h1 | h1
  · exact ((hx'.2.lt_of_ne hx).trans_le h1).not_ge h2.1
  · exact (h2.2.trans_le h1).not_gt hx'.1

/-- The cost of a bin with length between B/T and B'/T. -/
theorem bin_cost {w : Batch} {B B' U : ℝ} (h : Bounds f lo hi Λ) (hf : Continuous f) (hB : 0 < B)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hl : 0 ≤ l) (hr : r ≤ 1) (h1 : B/T ≤ r-l) (h2 : r-l ≤ B'/T)
    (hU : |(cnt w l r : ℝ) - n * ∫ x in l..r, f x| ≤ T*(2*U+1)) :
    binCost f n w (l,r) ≤ Λ^2*B'^3 + 2/B + 8/B*U^2 := by
  have h3 : 0 < r-l := lt_of_lt_of_le (by positivity) h1
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  rw [binCost_eq hf hn0 w (sub_pos.mp h3), prim_sub hf]
  have h4 : (n:ℝ) * (Λ^2*(r-l)^3) ≤ Λ^2*B'^3 := by
    have h5 := pow_le_pow_left₀ h3.le h2 3
    calc (n:ℝ) * (Λ^2*(r-l)^3) ≤ T^3*(Λ^2*(B'/T)^3) := by rw [hn]; gcongr
      _ = _ := by field_simp
  have h5 : ((cnt w l r : ℝ) - n * ∫ x in l..r, f x)^2 / (n*(r-l)) ≤ 2/B + 8/B*U^2 := by
    rw [div_le_iff₀ (by rw [hn]; positivity), ← sq_abs]
    have h6 := pow_le_pow_left₀ (abs_nonneg _) hU 2
    have h7 : T^2*B ≤ n*(r-l) := by
      calc T^2*B = T^3*(B/T) := by field_simp
        _ ≤ _ := by rw [hn]; gcongr
    calc _ ≤ (T*(2*U+1))^2 := h6
      _ ≤ T^2*(2 + 8*U^2) := by nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg (2*U-1))]
      _ = (2/B + 8/B*U^2)*(T^2*B) := by field_simp
      _ ≤ _ := by gcongr
  have h6 := h.free_le (n := n) hf hl (sub_pos.mp h3).le hr
  linarith

/-! ### The constants -/

/-- Factor of the energy, for all parts of the interval. -/
def energyC (lo hi b : ℝ) : ℝ := waveB lo hi + 2*(60*√(2*b*hi)/lo)

/-- The mean cost of one cell of the window. -/
def innerCost (lo hi Λ : ℝ) : ℝ :=
  Λ^2*(2/lo)^3 + 2/(1/hi) + 8/(1/hi)*Tube.momentBound 2 3 2

/-- The constant of the main term. -/
def waveC (lo hi Λ b : ℝ) : ℝ :=
  2*(waveA lo hi*thetaMean) + energyC lo hi b*innerCost lo hi Λ

/-- Moment bounds for the part outside the window. -/
def waveOut (lo hi Λ b R : ℝ) (k : ℕ) : ℝ :=
  2^(k-1)*(2^(k-1)*(sideBound hi Λ b R k + sideBound hi Λ b R k) +
    energyC lo hi b^k*(2^(k-1)*(sideBound hi Λ b R k + sideBound hi Λ b R k)))

/-! ### One sample size -/

theorem wave_few_at (h : Bounds f lo hi Λ) (hf : Continuous f) (hd : H1Density f) (hb : 0 < b)
    {R : ℕ} (hR : 1 ≤ R) (hT : 2*(R:ℝ)^16 ≤ T) (hn : (n:ℝ) = T^3)
    (hlarge : 1 ≤ lo*(b/(R:ℝ)^2)*T^2) (hL : 0 < L) (hq : HalfCells f q L m) (hm1 : 1/2 ≤ T*m)
    (hm2 : T*m ≤ 1) (hκ : κ = (R:ℝ)^16/T) :
    let P := poissonSample (waveLaw (densLaw f) (wave q L κ)) n
    ∃ Yin : Batch → ℝ, Integrable Yin P ∧ (∀ w, 0 ≤ Yin w) ∧
      ∫ w, Yin w ∂P ≤ waveC lo hi Λ b*(L/R)*T ∧
      ∀ x z, 0 ≤ x → x ≤ q 0 → q (2*L) ≤ z → z ≤ 1 → ∃ Yout : Batch → ℝ,
        Moments P Yout (fun k => waveOut lo hi Λ b R k * (T^2*((q 0-x) + (z-q (2*L))))^k) ∧
        ∀ᵐ w ∂P, ∀ a c, x ≤ a → a ≤ q 0 → (a = q 0 ∨ b/T ≤ q 0-a) →
          q (2*L) ≤ c → c ≤ z → (q (2*L) = c ∨ b/T ≤ c-q (2*L)) →
          ∀ m ∈ winCounts f n a c w, (m:ℝ) ≤ Yin w + Yout w := by
  intro P
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := by linarith
  have hρ16 : 1 ≤ (R:ℝ)^16 := one_le_pow₀ hR'
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlo := h.lo_pos
  have hhi : 0 < hi := hlo.trans_le ((h.low 0 (by simp)).trans (h.high 0 (by simp)))
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : |κ| ≤ 1/2 := by rw [abs_of_nonneg hκ0, hκ, div_le_iff₀ hT0]; linarith
  have hκ2 : |κ| ≤ 1 := by linarith
  have := hq.waveLaw_prob hf hd hκ2
  have := hd.prob
  set ν := waveLaw (densLaw f) (wave q L κ) with hνd
  have hS := hq.waveLaw_slope h hf hd hκ1
  rw [← hνd] at hS
  have hG {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      lawTime ν r - lawTime ν l = (∫ x in l..r, f x) + ∫ x in l..r, f x * wave q L κ x :=
    hq.waveLaw_time hf hd hκ2 hl hlr hr
  have hwI := wave_int_mul hf q L κ
  have hwI2 := hq.wave_sq_int hf κ
  have hsgn (i : ℕ) : |(-1)^i*κ| = (R:ℝ)^16/T := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hκ0, hκ]
  -- the half waves
  have hhalf (i : ℕ) (hi : i < 2*L) := half_wave (n := n) (u := q i) (v := q (i+1)) h hf hR hT hn ν
    hS (hq.mem hi.le).1 (hq.lt i hi) (hq.mem hi).2 (hq.mass i hi) hm1 hm2 (hsgn i)
    fun l r hl hlr hr => by
      rw [hG ((hq.mem hi.le).1.trans hl) hlr (hr.trans (hq.mem hi).2), hq.wave_inner hi hl hlr hr]
      ring
  choose! Θ hΘi hΘ0 hΘm hΘw using hhalf
  -- the cost of the cells
  let t (j : ℕ) : ℝ := q (2*min j L)
  have htm : Monotone t := fun i j hij => hq.mono (by omega) (by omega)
  have hte {j : ℕ} (hj : j ≤ L) : t j = q (2*j) := by simp only [t]; rw [min_eq_left hj]
  have hcellI {j : ℕ} (hj : j < L) : ∫ x in q (2*j)..q (2*j+2), f x = 2*m := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ (q (2*j+1)))
      (hf.intervalIntegrable _ _), hq.mass _ (by omega), hq.mass (2*j+1) (by omega)]
    ring
  have hcellG {j : ℕ} (hj : j < L) : lawTime ν (q (2*j+2)) - lawTime ν (q (2*j)) = 2*m := by
    rw [hG (hq.mem (by omega)).1 (hq.mono (by omega) (by omega)) (hq.mem (by omega)).2,
      hcellI hj, hq.wave_cell hf hj, add_zero]
  have hcell (j : ℕ) (hj : j < L) := exists_noise ν (A := 3) (p := q (2*j)) (q := q (2*j+2)) hT1 hn
    (hS.lt (hq.mem (by omega)).1 ((hq.lt _ (by omega)).trans (hq.lt (2*j+1) (by omega)))
      (hq.mem (by omega)).2) (by
      rw [hcellG hj]
      have : √(2*(T*(2*m))) ≤ 2 := by
        rw [Real.sqrt_le_left zero_le_two]; linarith
      linarith)
  choose! U hU hUw using hcell
  let W (j : ℕ) (w : Batch) : ℝ := Λ^2*(2/lo)^3 + 2/(1/hi) + 8/(1/hi)*U j w ^ 2
  have hW0 (j w) : 0 ≤ W j w := by simp only [W]; positivity
  have hA0 : 0 ≤ waveA lo hi := by unfold waveA; positivity
  have hE0 : 0 ≤ energyC lo hi b := by unfold energyC waveB; positivity
  have iΘ : Integrable (fun w => ∑ i ∈ Finset.range (2*L), Θ i w) P :=
    integrable_finsetSum _ fun i hi => hΘi i (Finset.mem_range.mp hi)
  have iW0 (j) (hj : j < L) : Integrable (W j) P :=
    (integrable_const _).add (((hU j hj).int 2).const_mul _)
  have iW : Integrable (fun w => ∑ j ∈ Finset.range L, W j w) P :=
    integrable_finsetSum _ fun j hj => iW0 j (Finset.mem_range.mp hj)
  refine ⟨fun w => T/R*(waveA lo hi*∑ i ∈ Finset.range (2*L), Θ i w +
      energyC lo hi b*∑ j ∈ Finset.range L, W j w),
    ((iΘ.const_mul _).add (iW.const_mul _)).const_mul _, fun w => ?_, ?_, ?_⟩
  · have h1 : 0 ≤ ∑ i ∈ Finset.range (2*L), Θ i w :=
      Finset.sum_nonneg fun i hi => hΘ0 i (Finset.mem_range.mp hi) w
    have h2 : 0 ≤ ∑ j ∈ Finset.range L, W j w := Finset.sum_nonneg fun j _ => hW0 j w
    positivity
  · rw [integral_const_mul, integral_add (iΘ.const_mul _) (iW.const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i hi => hΘi i (Finset.mem_range.mp hi),
      integral_finsetSum _ fun j hj => iW0 j (Finset.mem_range.mp hj)]
    have h1 : ∑ i ∈ Finset.range (2*L), ∫ w, Θ i w ∂P ≤ 2*L*thetaMean := by
      refine (Finset.sum_le_sum fun i hi => hΘm i (Finset.mem_range.mp hi)).trans ?_
      simp
    have h2 : ∑ j ∈ Finset.range L, ∫ w, W j w ∂P ≤ L*innerCost lo hi Λ := by
      refine (Finset.sum_le_sum (g := fun _ => innerCost lo hi Λ) fun j hj => ?_).trans (by simp)
      have hj := Finset.mem_range.mp hj
      simp only [W]
      rw [integral_add (integrable_const _) (((hU j hj).int 2).const_mul _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      unfold innerCost
      gcongr
      exact (hU j hj).le 2
    calc _ ≤ T/R*(waveA lo hi*(2*L*thetaMean) + energyC lo hi b*(L*innerCost lo hi Λ)) := by gcongr
      _ = _ := by unfold waveC; ring
  intro x z hx hxq hqz hz
  have hq01 : q 0 < q (2*L) := (hq.lt 0 (by omega)).trans_le (hq.mono (by omega) le_rfl)
  obtain ⟨Yc1, Yn1, hc1, hn1, hw1⟩ := side_bounds h hf hb hR' hT1 hn hlarge ν hS hx hxq
    (hq.mem (Nat.zero_le _)).2 fun l r hl hlr hr => by
      rw [hG (hx.trans hl) hlr (hr.trans (hq.mem (Nat.zero_le _)).2), hq.wave_side hlr (.inl hr),
        add_zero]
  obtain ⟨Yc2, Yn2, hc2, hn2, hw2⟩ := side_bounds h hf hb hR' hT1 hn hlarge ν hS
    (hq.mem le_rfl).1 hqz hz fun l r hl hlr hr => by
      rw [hG ((hq.mem le_rfl).1.trans hl) hlr (hr.trans hz), hq.wave_side hlr (.inr hl), add_zero]
  set τ := (q 0-x) + (z-q (2*L)) with hτ
  have hτ1 : q 0-x ≤ τ := by rw [hτ]; linarith
  have hτ2 : z-q (2*L) ≤ τ := by rw [hτ]; linarith
  have s1 : 0 ≤ q 0-x := sub_nonneg.mpr hxq
  have s2 : 0 ≤ z-q (2*L) := sub_nonneg.mpr hqz
  have hB0 (k) : 0 ≤ sideBound hi Λ b R k := sideBound_nonneg hb hR0.le k
  have wk {X : Batch → ℝ} {a a' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a')
      (hX : Moments P X fun k => sideBound hi Λ b R k*a^k) :
      Moments P X fun k => sideBound hi Λ b R k*a'^k :=
    hX.weaken fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haa k) (hB0 k)
  have hn1' := wk (by positivity) (by gcongr : T^2*(q 0-x) ≤ T^2*τ) hn1
  have hn2' := wk (by positivity) (by gcongr : T^2*(z-q (2*L)) ≤ T^2*τ) hn2
  have hc1' := wk (by positivity) (by gcongr : T*(q 0-x) ≤ T*τ) hc1
  have hc2' := wk (by positivity) (by gcongr : T*(z-q (2*L)) ≤ T*τ) hc2
  have hτ0 : 0 ≤ τ := s1.trans hτ1
  refine ⟨fun w => (Yn1 w + Yn2 w) + T/R*energyC lo hi b*(Yc1 w + Yc2 w),
    ((hn1'.add hn2').add ((hc1'.add hc2').const_mul (by positivity))).weaken fun k => ?_, ?_⟩
  · have e1 : (T/R*energyC lo hi b)^k*(2^(k-1)*(sideBound hi Λ b R k*(T*τ)^k +
        sideBound hi Λ b R k*(T*τ)^k)) = energyC lo hi b^k*(2^(k-1)*(sideBound hi Λ b R k +
          sideBound hi Λ b R k))*(T/R*(T*τ))^k := by rw [mul_pow, mul_pow (T/R)]; ring
    have e2 : T/R*(T*τ) ≤ T^2*τ := by
      have : T/R ≤ T := div_le_self hT0.le hR'
      calc _ ≤ T*(T*τ) := by gcongr
        _ = _ := by ring
    have e3 := pow_le_pow_left₀ (by positivity) e2 k
    have e4 : 0 ≤ energyC lo hi b^k*(2^(k-1)*(sideBound hi Λ b R k + sideBound hi Λ b R k)) := by
      have := hB0 k; positivity
    have e5 := mul_le_mul_of_nonneg_left e3 e4
    rw [e1]
    unfold waveOut
    calc _ ≤ 2^(k-1)*(2^(k-1)*(sideBound hi Λ b R k*(T^2*τ)^k + sideBound hi Λ b R k*(T^2*τ)^k) +
          energyC lo hi b^k*(2^(k-1)*(sideBound hi Λ b R k + sideBound hi Λ b R k))*(T^2*τ)^k) := by
          gcongr
      _ = _ := by ring
  have hΘw' := (ae_ball_iff (to_countable (Iio (2*L)))).mpr hΘw
  have hUw' := (ae_ball_iff (to_countable (Iio L))).mpr hUw
  filter_upwards [hw1, hw2, hΘw', hUw'] with w v1 v2 v3 v4 a c hxa haq hla hqc hcz hlc mm hmm
  have hac : a < c := haq.trans_lt (hq01.trans_le hqc)
  obtain ⟨σ, Q, hQ, rfl⟩ := (mem_winCounts hf hn0 hac).mp hmm
  obtain ⟨⟨Q1, hQ1, hQ1c⟩, g1⟩ := v1 a (q 0) hxa haq le_rfl hla
  obtain ⟨⟨Q2, hQ2, hQ2c⟩, g2⟩ := v2 (q (2*L)) c le_rfl hqc hcz hlc
  have ha0 : 0 ≤ a := hx.trans hxa
  have hc1 : c ≤ 1 := hcz.trans hz
  -- the cost of the minimizer
  have hcost : markCost f n w σ Q ≤ Yc1 w + Yc2 w + ∑ j ∈ Finset.range L, W j w := by
    have p0 : PartOn (q 0) (q (2*L)) (seqBins t L) :=
      seqBins_partOn htm (by simp [t]) (by simp [t])
    have p1 := hQ1.union p0 haq hq01.le
    have p2 := p1.union hQ2 (haq.trans hq01.le) hqc
    refine (hQ.best _ p2).trans ?_
    rw [winCost, Finset.sum_union (p1.disjoint hQ2), Finset.sum_union (hQ1.disjoint p0),
      seqBins_sum htm _ fun x => by simp [binCost]]
    have c3 : ∑ j ∈ Finset.range L, binCost f n w (t j, t (j+1)) ≤
        ∑ j ∈ Finset.range L, W j w := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [hte hj.le, hte (Nat.succ_le_of_lt hj), show 2*(j+1) = 2*j+2 by ring]
      have m1 := hq.mem (i := 2*j) (by omega)
      have m2 := hq.mem (i := 2*j+2) (by omega)
      have m3 : q (2*j) ≤ q (2*j+2) := hq.mono (by omega) (by omega)
      have m4 := h.mass hf m1.1 m3 m2.2
      rw [hcellI hj] at m4
      refine bin_cost h hf (by positivity) hT0 hn m1.1 m2.2 ?_ ?_ ?_
      · rw [div_le_iff₀ hT0, div_le_iff₀ hhi]
        calc 1 ≤ T*(2*m) := by linarith
          _ ≤ T*(hi*(q (2*j+2) - q (2*j))) := mul_le_mul_of_nonneg_left m4.2 hT0.le
          _ = _ := by ring
      · rw [le_div_iff₀ hT0, le_div_iff₀ hlo]
        calc _ = T*(lo*(q (2*j+2) - q (2*j))) := by ring
          _ ≤ T*(2*m) := mul_le_mul_of_nonneg_left m4.1 hT0.le
          _ ≤ 2 := by linarith
      · have := v4 j hj _ _ le_rfl m3 le_rfl
        rwa [hcellG hj, ← hcellI hj] at this
    unfold winCost at hQ1c hQ2c
    linarith
  -- the curve
  set e := markErr f n w σ Q with he
  let g (y : ℝ) : ℝ := e y - f y * wave q L κ y
  have ie : Integrable e := markErr_int hf
  have ie2 : Integrable fun y => e y ^ 2 := markErr_sq_int hf hQ.part
  have ig : Integrable g := ie.sub hwI
  have im : Integrable fun y => 2*e y ^ 2 + 2*(f y * wave q L κ y)^2 :=
    (ie2.const_mul 2).add (hwI2.const_mul 2)
  have gle (y : ℝ) : g y ^ 2 ≤ 2*e y ^ 2 + 2*(f y * wave q L κ y)^2 := by
    simp only [g]; nlinarith [sq_nonneg (e y + f y * wave q L κ y)]
  have ig2 : Integrable fun y => g y ^ 2 := im.mono' (ig.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact gle y)
  have gint (l r : ℝ) (hlr : l ≤ r) : ∫ y in l..r, g y ^ 2 ≤
      2*(∫ y in l..r, e y ^ 2) + 2*∫ y in l..r, (f y * wave q L κ y)^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ie2.const_mul 2).intervalIntegrable
        (hwI2.const_mul 2).intervalIntegrable]
    exact intervalIntegral.integral_mono_on hlr ig2.intervalIntegrable im.intervalIntegrable
      fun y _ => gle y
  have gsub (l r : ℝ) : ∫ y in l..r, g y =
      (∫ y in l..r, e y) - ∫ y in l..r, f y * wave q L κ y :=
    intervalIntegral.integral_sub ie.intervalIntegrable hwI.intervalIntegrable
  obtain ⟨s, k, C, hs, hsI, -, hU2⟩ := exists_upSet_of (g := g) hS hQ.part hQ.right ha0 hc1
    fun d hd' => by
      have h1 := hQ.part.proper d hd'
      have h2 := hwI.intervalIntegrable (a := 0) (b := a)
      rw [gsub, mul_sub, markErr_knot hf hn0 hQ.part ha0 hd', hG ha0 h1.1 (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals h2 hwI.intervalIntegrable,
        hq.wave_side ha0 (.inl haq)]
      ring
  -- the three parts
  have hE (l r : ℝ) (hlr : l ≤ r) : 0 ≤ n * ∫ y in l..r, e y ^ 2 :=
    mul_nonneg (Nat.cast_nonneg n)
      (intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _)
  have b1 := g1 g s k C ig ig2 hU2 fun u hu hu' => ⟨(hsI u hu).1, hu'.2⟩
  have b2 := g2 g s k C ig ig2 hU2 fun u hu hu' => ⟨hu'.1, (hsI u hu).2⟩
  have b3 (i : ℕ) (hi : i < 2*L) := v3 i hi g e s k C ig ig2 ie ie2
    (fun l r hl hlr hr => by rw [gsub, hq.wave_inner hi hl hlr hr])
    (fun l r hl hlr hr => by
      have := gint l r hlr
      rw [hq.wave_sq_inner hi hl hlr hr] at this
      linarith) hU2
  have d1 := mul_le_mul_of_nonneg_left (gint x (q 0) hxq) (Nat.cast_nonneg (α := ℝ) n)
  have d2 := mul_le_mul_of_nonneg_left (gint (q (2*L)) z hqz) (Nat.cast_nonneg (α := ℝ) n)
  rw [hq.wave_sq_side hxq (.inl le_rfl)] at d1
  rw [hq.wave_sq_side hqz (.inr le_rfl)] at d2
  have hall : (s.card:ℝ) ≤ ((s.filter fun u => u ∈ Ico x (q 0)).card:ℝ) +
      ((s.filter fun u => u ∈ Ico (q 0) (q (2*L))).card:ℝ) +
        ((s.filter fun u => u ∈ Ico (q (2*L)) z).card:ℝ) := by
    classical
    have h1 : s ⊆ (s.filter fun u => u ∈ Ico x (q 0)) ∪
        (s.filter fun u => u ∈ Ico (q 0) (q (2*L))) ∪ s.filter fun u => u ∈ Ico (q (2*L)) z := by
      intro u hu
      have h2 := hsI u hu
      simp only [Finset.mem_union, Finset.mem_filter, mem_Ico]
      rcases lt_or_ge u (q 0) with h3 | h3
      · exact .inl (.inl ⟨hu, hxa.trans h2.1, h3⟩)
      rcases lt_or_ge u (q (2*L)) with h4 | h4
      · exact .inl (.inr ⟨hu, h3, h4⟩)
      · exact .inr ⟨hu, h4, h2.2.trans_le hcz⟩
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (add_le_add_left (Finset.card_union_le _ _) _))
    exact_mod_cast h2
  have hmid := (filter_cells s (y := q) (K := 2*L) rfl rfl).trans
    (Finset.sum_le_sum fun i hi => b3 i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals fun i _ =>
      ie2.intervalIntegrable] at hmid
  have htot : n * (∫ y in x..q 0, e y ^ 2) + n * (∫ y in q 0..q (2*L), e y ^ 2) +
      n * (∫ y in q (2*L)..z, e y ^ 2) ≤ markCost f n w σ Q := by
    have h1 := markErr_cost (w := w) (n := n) (σ := σ) hf hQ.part
      (hxq.trans (hq01.le.trans hqz))
    rw [← he, ← intervalIntegral.integral_add_adjacent_intervals (b := q (2*L))
      ie2.intervalIntegrable ie2.intervalIntegrable,
      ← intervalIntegral.integral_add_adjacent_intervals (a := x) (b := q 0)
      ie2.intervalIntegrable ie2.intervalIntegrable] at h1
    linarith
  have f1 := hE x (q 0) hxq
  have f2 := hE (q 0) (q (2*L)) hq01.le
  have f3 := hE (q (2*L)) z hqz
  set E1 := n * ∫ y in x..q 0, e y ^ 2
  set E2 := n * ∫ y in q 0..q (2*L), e y ^ 2
  set E3 := n * ∫ y in q (2*L)..z, e y ^ 2
  set D := 60*√(2*b*hi)/lo with hD
  have hD0 : 0 ≤ D := by positivity
  have hB' : 0 ≤ waveB lo hi := by unfold waveB; positivity
  have b1' : ((s.filter fun u => u ∈ Ico x (q 0)).card:ℝ) ≤ Yn1 w + T/R*(2*D*E1) := by
    refine b1.trans (add_le_add_right ?_ _)
    calc _ ≤ T*(D/R)*(n*(2*(∫ y in x..q 0, e y ^ 2) + 2*0)) := by gcongr
      _ = _ := by simp only [E1]; ring
  have b2' : ((s.filter fun u => u ∈ Ico (q (2*L)) z).card:ℝ) ≤ Yn2 w + T/R*(2*D*E3) := by
    refine b2.trans (add_le_add_right ?_ _)
    calc _ ≤ T*(D/R)*(n*(2*(∫ y in q (2*L)..z, e y ^ 2) + 2*0)) := by gcongr
      _ = _ := by simp only [E3]; ring
  have hfin : T/R*(2*D*E1) + T/R*(waveB lo hi*E2) + T/R*(2*D*E3) ≤
      T/R*(energyC lo hi b*(Yc1 w + Yc2 w + ∑ j ∈ Finset.range L, W j w)) := by
    have h1 : 2*D*E1 + waveB lo hi*E2 + 2*D*E3 ≤ energyC lo hi b*(E1+E2+E3) := by
      have k1 := mul_nonneg hB' f1
      have k2 := mul_nonneg hD0 f2
      have k3 := mul_nonneg hB' f3
      unfold energyC; rw [← hD]; linarith
    have h2 := mul_le_mul_of_nonneg_left (htot.trans hcost) hE0
    calc _ = T/R*(2*D*E1 + waveB lo hi*E2 + 2*D*E3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  rw [← hs]
  linarith

/-! ### All large sample sizes -/

/-- **Few bins for the wave.** The constant C depends on f and b only. The number R is the size of
the wave, L is the number of cells, and T m is between 1/2 and 1, where T = n^{1/3} and m is the
mass of a half cell. The sample has the density f(1+h) with the wave h of height R¹⁶/T on [q 0, q
(2L)), and the loss has the density f. The variable Yin does not depend on the interval [a,c). Its
mean is at most C (L/R) T. The variable Yout is for the part of [x,z) outside the window. The order
of the choices is b, then R, then n, then L. -/
theorem wave_few (hf : Continuous f) (hd : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hlip : ∃ Λ : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ Λ*(y - x)) (hb : 0 < b) :
    ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∃ M : ℕ → ℝ, ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ) (q : ℕ → ℝ) (m : ℝ),
      0 < L → HalfCells f q L m → 1/2 ≤ (n:ℝ)^(1/3:ℝ)*m → (n:ℝ)^(1/3:ℝ)*m ≤ 1 →
      let P := poissonSample (waveLaw (densLaw f) (wave q L ((R:ℝ)^16/(n:ℝ)^(1/3:ℝ)))) n
      ∃ Yin : Batch → ℝ, Integrable Yin P ∧ (∀ w, 0 ≤ Yin w) ∧
        ∫ w, Yin w ∂P ≤ C*(L/R)*(n:ℝ)^(1/3:ℝ) ∧
        ∀ x z, 0 ≤ x → x ≤ q 0 → q (2*L) ≤ z → z ≤ 1 → ∃ Yout : Batch → ℝ,
          Moments P Yout (fun k => M k * ((n:ℝ)^(2/3:ℝ)*((q 0-x) + (z-q (2*L))))^k) ∧
          ∀ᵐ w ∂P, ∀ a c, x ≤ a → a ≤ q 0 → (a = q 0 ∨ b*(n:ℝ)^(-(1/3):ℝ) ≤ q 0-a) →
            q (2*L) ≤ c → c ≤ z → (q (2*L) = c ∨ b*(n:ℝ)^(-(1/3):ℝ) ≤ c-q (2*L)) →
            ∀ win, IsWin win → win f n a c w ≤ Yin w + Yout w := by
  obtain ⟨lo, hi, Λ, h⟩ := exists_bounds hf hpos hlip
  have hlo := h.lo_pos
  refine ⟨waveC lo hi Λ b, fun R hR => ⟨waveOut lo hi Λ b R, ?_⟩⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop 1, h1.eventually_ge_atTop (2*(R:ℝ)^16),
    h1.eventually_ge_atTop (1/(lo*(b/(R:ℝ)^2))), eventually_gt_atTop 0] with n hT1 hT2 hT3 hn0
    L q m hL hq hm1 hm2
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hT0 : 0 < T := by linarith
  have e1 : (n:ℝ) = T^3 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e2 : (n:ℝ)^(2/3:ℝ) = T^2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e3 : b*(n:ℝ)^(-(1/3):ℝ) = b/T := by rw [Real.rpow_neg hn'.le, hT]; rfl
  rw [e2, e3]
  have h2 : 1 ≤ lo*(b/(R:ℝ)^2)*T^2 := by
    rw [div_le_iff₀ (by positivity)] at hT3
    have h3 : T ≤ T^2 := le_self_pow₀ hT1 two_ne_zero
    calc 1 ≤ T*(lo*(b/(R:ℝ)^2)) := hT3
      _ ≤ T^2*(lo*(b/(R:ℝ)^2)) := by gcongr
      _ = _ := by ring
  obtain ⟨Yin, i1, i2, i3, i4⟩ := wave_few_at h hf hd hb hR hT2 e1 h2 hL hq hm1 hm2 rfl
  refine ⟨Yin, i1, i2, i3, fun x z hx hxq hqz hz => ?_⟩
  obtain ⟨Yout, o1, o2⟩ := i4 x z hx hxq hqz hz
  refine ⟨Yout, o1, ?_⟩
  filter_upwards [o2] with w hw a c ha haq hla hqc hc hlc win hwin
  have hac : a < c := haq.trans_lt
    (((hq.lt 0 (by omega)).trans_le (hq.mono (by omega) le_rfl)).trans_le hqc)
  have h3 := win_mem hf hn0 hac w
  rcases hwin with rfl | rfl
  · exact hw a c ha haq hla hqc hc hlc _ h3.1
  · exact hw a c ha haq hla hqc hc hlc _ h3.2

/-! ### What the covariance bound needs -/

/-- The exponent in the second moment of the likelihood ratio. -/
theorem HalfCells.wave_energy (h : HalfCells f q L m) (hf : Continuous f) (hd : H1Density f)
    {S : ℝ} (hT : 0 < T) (hn : (n:ℝ) = T^3) (hm : T*m ≤ 1) :
    n * ∫ x, wave q L (S/T) x ^ 2 ∂densLaw f ≤ 2*L*S^2 := by
  have := hd.prob
  have hw : Measurable (wave q L (S/T)) := wave_meas _ _ _
  have h1 : ∀ x, wave q L (S/T) x ^ 2 ≤ (Ico (q 0) (q (2*L))).indicator (fun _ => (S/T)^2) x := by
    intro x
    by_cases hx : x ∈ Ico (q 0) (q (2*L))
    · rw [indicator_of_mem hx]; exact sq_le_sq.mpr (h.wave_abs x)
    · rw [indicator_of_notMem hx, h.wave_out hx]; simp
  have h2 : ∫ x, wave q L (S/T) x ^ 2 ∂densLaw f ≤ (2*L*m)*(S/T)^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ h1)).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      densLaw_mass hd h.left (h.mono (Nat.zero_le _) le_rfl) h.right,
      ← intervalIntegral.sum_integral_adjacent_intervals fun i _ => hf.intervalIntegrable _ _,
      Finset.sum_congr rfl fun i hi => h.mass i (Finset.mem_range.mp hi)]
    simp
  calc _ ≤ T^3*((2*L*m)*(S/T)^2) := by rw [hn]; gcongr
    _ = 2*L*S^2*(T*m) := by field_simp
    _ ≤ 2*L*S^2*1 := by gcongr
    _ = _ := by ring

/-- **The windows.** K windows of mass 1/K with L cells each, from one grid of [0,1]. Window a has
the ends p (2La) and p (2L(a+1)). -/
theorem exists_windows (h : Bounds f lo hi Λ) (hf : Continuous f) (hd : H1Density f) {K : ℕ}
    (hK : 0 < K) (hL : 0 < L) : ∃ p : ℕ → ℝ, Monotone p ∧ p 0 = 0 ∧ p (2*L*K) = 1 ∧
      ∀ a < K, HalfCells f (fun i => p (2*L*a+i)) L (1/(2*L*K)) := by
  have hJ : 0 < 2*L*K := by positivity
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := mass_grid h hf le_rfl zero_lt_one le_rfl hd.mass hJ
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hJ' : (0:ℝ) < 2*L*K := by exact_mod_cast hJ
  have hstep (j : ℕ) (hj : j < 2*L*K) : ∫ x in p j..p (j+1), f x = 1/(2*L*K) := by
    rw [← intervalIntegral.integral_interval_sub_left (hI 0 _) (hI 0 _), p5 j hj.le, p5 (j+1) hj]
    push_cast; ring
  refine ⟨p, p1, p2, p3 _ le_rfl, fun a ha => ?_⟩
  have hle : 2*L*a + 2*L ≤ 2*L*K := by nlinarith
  refine ⟨(p4 _).1, (p4 _).2, fun i hi => ?_, fun i hi => hstep _ (by omega)⟩
  refine (p1 (Nat.le_succ _)).lt_of_ne fun h1 => ?_
  have h2 := hstep (2*L*a+i) (by omega)
  have h3 : p (2*L*a+i) = p (2*L*a+i+1) := h1
  rw [← h3, intervalIntegral.integral_same] at h2
  exact (div_pos one_pos hJ').ne h2

end OracleCount.CLT
