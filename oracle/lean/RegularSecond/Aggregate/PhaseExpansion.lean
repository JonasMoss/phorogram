module

public import RegularSecond.Aggregate.PhaseWave

/-! # The population term for a shifted histogram and a fixed spline -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

namespace Moving
open Spline (cs wav wav_abs mul_bdd_memLp int_mul_bdd_sq_le measurable_wav_mul wav_interval saw)
variable {f v g d e : ℝ → ℝ} {C c δ h : ℝ} {m n : ℕ}

/-- Translating the histogram changes its integration cells, leaving the
pilot as a function evaluated at translated arguments. -/
def crossAt (b : ℝ) (f : ℝ → ℝ) (h : ℝ) (e : ℝ → ℝ) :=
  ∫ x, f x * Shift.dev b e h x

theorem cross_translate (hh : 0 < h) (hf : MemLp f 2 volume) (he : MemLp e 2 volume) (b : ℝ) :
    crossAt b f h e = cross (fun x => f (x+b)) h (fun x => e (x+b)) := by
  have hb (x : ℝ) : bin h b (x+b) = bin h 0 x := by unfold bin; simp
  have hm (j : ℤ) : mass e h b j = mass (fun x => e (x+b)) h 0 j := by
    unfold mass cell
    rw [← intervalIntegral.integral_of_le (by nlinarith),
      ← intervalIntegral.integral_of_le (by nlinarith),
      intervalIntegral.integral_comp_add_right (f := e) b]
    congr 1 <;> ring
  rw [cross_eq hh (shift_memLp hf b) (shift_memLp he b), crossAt, ← integral_add_right_eq_self _ b]
  simp only [Shift.dev, dev, avg, hb, hm]

section
variable (D : LineSpline.Dens univ f v C) (E : Err univ δ f v g d) (hδ : 0 < δ) (h1 : δ ≤ 1)
include D E hδ h1

/-- **Expansion of the cross term.** -/
theorem cross_exp (b : ℝ) (hm : 0 < m) : |crossAt b f (1 / m) (fun x => g x - f x) - sig v d δ / (12 * m ^ 2)| ≤
    1 / m ^ 2 * (rest (∫ x, v x ^ 2) C δ m (nrm d) + |wave b v δ m|) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hh : (0:ℝ) < 1 / m := by positivity
  have hm1 : (1:ℝ) / m ≤ 1 := by rw [div_le_one hm']; exact_mod_cast hm
  have hv := D.mod.sq
  have hr := dev_memLp hδ hv
  have hw := E.h1.slope
  obtain ⟨G, hG⟩ := E.step
  have h2 := bil (h1_shift D.h1 b) (h1_shift E.h1 b) D.dom hm
  rw [show (∫ x, dev (fun x => f (x+b)) (1/m) x *
      dev (fun x => g (x+b) - f (x+b)) (1/m) x) =
      crossAt b f (1/m) (fun x => g x - f x) from
        (cross_translate hh D.h1.sq E.h1.sq b).symm,
    ← change_var v (fun x => d x - dev v δ x) saw m b,
    shift_sq (fun x => d x - dev v δ x) b] at h2
  have h3 := wave_step (G := G) D.mod hδ h1 hm b (hG ▸ E.sq)
  have eG : (fun x => G (bin δ 0 x)) = d := hG.symm
  have h3 : |∫ x, v x * d x * wav (m * (x-b))| ≤ (√(2 * C * δ) + 1 / m / δ * √(∫ x, v x ^ 2)) * nrm d := by
    rw [nrm, ← eG]; exact h3
  have i1 := int3 b hv E.sq m
  have i2 := int3 b hv hr m
  have i3 : Integrable (fun x => v x * (d x - dev v δ x) / 12) := (hv.integrable_mul hw).div_const 12
  have i4 : Integrable (fun x => v x * d x * wav (m * (x-b)) - v x * dev v δ x * wav (m * (x-b))) := i1.sub i2
  have e : ∫ x, v x * (d x - dev v δ x) * saw (m * (x-b)) =
      (∫ x, v x * d x * wav (m * (x-b))) - wave b v δ m + sig v d δ / 12 := by
    rw [wave, sig, ← integral_div, ← integral_sub i1 i2, ← integral_add i4 i3]
    congr 1; ext x; simp only [wav]; ring
  rw [e] at h2
  have h5 : 2 / (m:ℝ) ^ 2 * (√(∫ x, dev (fun x => v (x+b)) (1 / m) x ^ 2) * √(∫ x, (d x - dev v δ x) ^ 2)) ≤
      2 / (m:ℝ) ^ 2 * (√(2 * C * (1 / m)) * (2 * (nrm d + √(2 * C * δ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (dev_norm (mod_shift D.mod b) D.dom hh hm1) (slope_norm D E hδ h1)
      (sqrt_nonneg _) (sqrt_nonneg _)) (by positivity)
  have h6 := h2.trans h5
  set a := ∫ x, v x * d x * wav (m * (x-b))
  set X := crossAt b f (1 / m) (fun x => g x - f x) with hX
  change |X - 1 / m ^ 2 * (a - wave b v δ m + sig v d δ / 12)| ≤ _ at h6
  have e2 : X - sig v d δ / (12 * m ^ 2) =
      (X - 1 / m ^ 2 * (a - wave b v δ m + sig v d δ / 12)) + 1 / m ^ 2 * (a - wave b v δ m) := by
    field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have h7 : |1 / (m:ℝ) ^ 2 * (a - wave b v δ m)| ≤
      1 / m ^ 2 * ((√(2 * C * δ) + 1 / m / δ * √(∫ x, v x ^ 2)) * nrm d + |wave b v δ m|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (m:ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr)) (by positivity)
  refine (add_le_add h6 h7).trans_eq ?_
  rw [rest]; ring

end

open Spline (Ord ord_small)
theorem exc_le (b : ℝ) (D : LineSpline.Dens univ f v C) {g : ℝ → ℝ} (E : Err univ (gap4 c n) f v g d) (hδ : 0 < gap4 c n)
    (hδ1 : gap4 c n ≤ 1) (hm : 0 < m) (hM : 0 < bestCount (LineSpline.pr v) n) :
    |2 * crossAt b f (1/m) (fun x => g x - f x) - sig v d (gap4 c n) / (6 * bestCount (LineSpline.pr v) n ^ 2)| ≤
      2 * (rest (∫ x, v x ^ 2) C (gap4 c n) m (nrm d) * (m:ℝ)⁻¹ ^ 2) +
      2 * (|wave b v (gap4 c n) m| * (m:ℝ)⁻¹ ^ 2) +
      √(∫ x, v x ^ 2) * (2 * (nrm d + √(2 * C * gap4 c n))) *
        (|(m:ℝ) - bestCount (LineSpline.pr v) n| * ((m:ℝ)⁻¹ * (bestCount (LineSpline.pr v) n)⁻¹ ^ 2 +
          (m:ℝ)⁻¹ ^ 2 * (bestCount (LineSpline.pr v) n)⁻¹)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := cross_exp D E hδ hδ1 b hm
  have h2 := sig_le D E hδ hδ1
  set M := bestCount (LineSpline.pr v) n
  set a := crossAt b f (1 / m) fun x => g x - f x
  set s := sig v d (gap4 c n)
  have e : 2 * a - s / (6 * M ^ 2) = 2 * (a - s / (12 * m ^ 2)) +
      s / 6 * ((M - m) * ((m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹)) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    ring
  · have hq : 0 ≤ (m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹ := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_sub_comm M]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := abs_nonneg s
    linarith

theorem wave_ord (D : LineSpline.Dens univ f v C) (k : ℝ) {p : ℝ} (hp' : p ≤ 1 / 3) :
    ∃ K, ∀ {n m : ℕ}, Nums v c n → m ∈ menu n →
      Ord n (m:ℝ)⁻¹ k (-p) → ∀ b, Ord n |wave b v (gap4 c n) m| K (-(p / 2)) := by
  have hC := D.mod.pos
  refine ⟨2 * √(2 * C * k) * √(∫ x, v x ^ 2) + C * c, fun {n m} O hm hmi b => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have h1 := wave_uniform D.mod O.pos O.le (O.menu m hm).1 b (O.fits m hm)
  rw [one_div] at h1
  have a1 := ((k 2 (by norm_num)).mul hn (((k (2 * C) (by positivity)).mul hn hmi).sqrt hn)).mul hn
    (k √(∫ x, v x ^ 2) (sqrt_nonneg _))
  have a2 := (k C hC).mul hn O.d
  have := a1.add hn1 a2 (c := -(p / 2)) (by linarith) (by linarith)
  exact ⟨abs_nonneg _, h1.trans this.2⟩

/-- The deterministic oscillatory term has the target order near the
optimum. Away from it a small fraction of the bias suffices. -/
theorem wave_gap {η : ℝ} (D : LineSpline.Dens univ f v C)
    (hc : 0 < c) (he : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ b,
      2 * (|wave b v (gap4 c n) m| * (m:ℝ)⁻¹^2) ≤
        η/2 * gap (LineSpline.pr v) n m + K * (n:ℝ)^(-(5/6):ℝ) := by
  have hA := D.energy_pos
  let a := (slopeEnergy (LineSpline.pr v)/6)^(1/3:ℝ)
  obtain ⟨B,hb⟩ := wave_ord (c := c) D (2*a⁻¹) (p := 1/3) le_rfl
  obtain ⟨L,hl⟩ := wave_ord (c := c) D 1 (p := 1/3-1/100) (by norm_num)
  let K := 2 * |B * (2*a⁻¹)^2|
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [nums D hc,ord_small L (a := -((1/3-1/100)/2)) (b := 0)
    (ε := η*slopeEnergy (LineSpline.pr v)/480) (by norm_num) (by positivity)] with n O hs m hm b
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  obtain ⟨hm0,hi⟩ := O.menu m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hg := gap_nonneg hA O.one hm'
  by_cases hnear : CloseTo (LineSpline.pr v) n m
  · have hu := (O.close m hnear).2
    have hw := ((hb O hm hu b).mul hn (hu.pow hn 2)).2
    norm_num at hw
    rw [← inv_pow] at hw
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) hg))
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (by positivity))) (by norm_num)
  · have hw := hs _ (hl O hm hi b)
    rw [rpow_zero, mul_one] at hw
    have hf := gap_far hA O.one hm' (not_le.mp hnear)
    have hu : slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2) ≤ 10 * gap (LineSpline.pr v) n m := by
      unfold smoothRisk at hf
      linarith [show 0 ≤ (m:ℝ)/n by positivity]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hk (by positivity)))
    calc
      _ ≤ 2 * (η*slopeEnergy (LineSpline.pr v)/480 * (m:ℝ)⁻¹^2) := by gcongr
      _ = η/20 * (slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2)) := by field_simp; ring
      _ ≤ η/20 * (10 * gap (LineSpline.pr v) n m) := by gcongr
      _ = _ := by ring

end Moving
end Phases
end OracleCount.RegularSecond.Aggregate
