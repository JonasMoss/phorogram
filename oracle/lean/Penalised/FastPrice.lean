module

public import Penalised.Price
public import Penalised.TiltConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! Stability of the aggregate price problem for fast shrinking widths.
The empirical bounds are inputs. Counts are weighted, and the local reward
has been normalised to one. No distributional result is assumed in the proof. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Price

open Filter Topology

def shortTarget (p u : ℝ) := if p < 1 then u else 0

/-- Single-bin control suffices above the transition. -/
def noiseCap (p u y : ℝ) := if 1 < p then y else min y ((u+y)/2)

def benchmark (A p : ℝ) := 3 * effective 1 p * root A (effective 1 p) / 2

/-- Bounds on a single outcome. B and N are scaled bias and noise.
The last field compares to the appropriate branch of the limiting model. -/
structure NearFit (A p e u y B N : ℝ) : Prop where
  err_nonneg : 0 ≤ e
  long_pos : 0 < u
  short_nonneg : 0 ≤ y
  bias : A/u^2 - e ≤ B
  noise : N ≤ noiseCap p u y + e
  comparison : B - N + p*(u+y) ≤ benchmark A p + e

variable {A p e u y B N : ℝ}

/-- Allocation error has a linear cost on either side of the transition. -/
theorem allocation_gap (hp : 3/4 ≤ p) (hy : 0 ≤ y) :
    effective 1 p*u + |p-1| * |y-shortTarget p u| ≤
      p*(u+y) - noiseCap p u y := by
  unfold effective shortTarget
  split
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr h), noiseCap, ite_eq_right (not_lt.mpr h.le)]
    rcases le_total y u with h'|h'
    · rw [abs_of_nonpos (sub_nonpos.mpr h'), min_eq_left (by linarith : y ≤ (u+y)/2)]
      exact le_of_eq (by ring)
    · rw [abs_of_nonneg (sub_nonneg.mpr h'), min_eq_right (by linarith : (u+y)/2 ≤ y)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h')]
  · rename_i h
    rw [sub_zero, abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
    have hcap : noiseCap p u y ≤ y := by
      unfold noiseCap
      split
      · exact le_rfl
      · exact min_le_left _ _
    linarith

theorem long_gap (hA : 0 < A) {t : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t*(u-root A t)^2/u ≤ A/u^2 + t*u - 3*t*root A t/2 := by
  rw [excess hA ht hu]
  have hr := root_pos hA ht
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (u-root A t)) hr.le]

/-- Simultaneous control of count, allocation, bias and noise saturation.
The inequality also holds at the tie, where the allocation coefficient vanishes. -/
theorem NearFit.stability (h : NearFit A p e u y B N) (hA : 0 < A) (hp : 3/4 ≤ p) :
    effective 1 p*(u-root A (effective 1 p))^2/u +
      |p-1| * |y-shortTarget p u| +
      |B-A/u^2| + |N-noiseCap p u y| ≤ 5*e := by
  have ht := effective_pos (v := 1) (by norm_num) (show (1:ℝ)/2 < p by linarith)
  have hb : |B-A/u^2| ≤ B-A/u^2+2*e := by
    rw [abs_le]; constructor <;> linarith [h.bias,h.err_nonneg]
  have hc := h.comparison
  unfold benchmark at hc
  have hn : |N-noiseCap p u y| ≤ noiseCap p u y-N+2*e := by
    rw [abs_le]; constructor <;> linarith [h.noise, h.err_nonneg]
  linarith [long_gap hA ht h.long_pos, allocation_gap (u := u) hp h.short_nonneg]

/-- Bounds requiring no a priori upper bound on the long count. -/
theorem NearFit.bounds (h : NearFit A p e u y B N) (hA : 0 < A) (hp : 3/4 ≤ p) :
    (u-root A (effective 1 p))^2 ≤ 20*e*(benchmark A p+3*e) ∧
    |p-1| * |y-shortTarget p u| ≤ 5*e ∧
    |B-A/u^2| ≤ 5*e ∧ |N-noiseCap p u y| ≤ 5*e := by
  have ht : 1/2 ≤ effective 1 p := by unfold effective; split <;> linarith
  have hpos : 0 < effective 1 p := by linarith
  have hu := h.long_pos
  have he := h.err_nonneg
  have h1 : 0 ≤ effective 1 p*(u-root A (effective 1 p))^2/u := by positivity
  have h2 := mul_nonneg (abs_nonneg (p-1)) (abs_nonneg (y-shortTarget p u))
  have h3 := abs_nonneg (B-A/u^2)
  have h4 := abs_nonneg (N-noiseCap p u y)
  have hs := h.stability hA hp
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  have hcount : u ≤ 2*(benchmark A p+3*e) := by
    linarith [allocation_gap (u := u) hp h.short_nonneg, h.comparison, h.bias, h.noise,
      show 0 ≤ A/u^2 by positivity, mul_le_mul_of_nonneg_right ht hu.le]
  have hsq : effective 1 p*(u-root A (effective 1 p))^2/u ≤ 5*e := by linarith
  linarith [(div_le_iff₀ hu).mp hsq,
    mul_le_mul_of_nonneg_right ht (sq_nonneg (u-root A (effective 1 p))),
    mul_le_mul_of_nonneg_left hcount he]

/-- At the tie the bounds determine the noise given the short mass,
and confine that mass to the tie interval up to the error. -/
theorem NearFit.tie (h : NearFit A 1 e u y B N) (hA : 0 < A) :
    |N-y| ≤ 2*e ∧ y ≤ u+6*e := by
  have hlow := long_gap hA one_pos h.long_pos
  have hpos : 0 ≤ 1*(u-root A 1)^2/u :=
    div_nonneg (mul_nonneg zero_le_one (sq_nonneg _)) h.long_pos.le
  have hc := h.comparison
  simp only [benchmark,effective,lt_self_iff_false,↓reduceIte] at hc
  have hn := h.noise
  simp only [noiseCap,lt_self_iff_false,↓reduceIte] at hn
  have hmin := min_le_left y ((u+y)/2)
  have hmax := min_le_right y ((u+y)/2)
  have hb := h.bias
  have he := h.err_nonneg
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith

/-- The price margin is sharp for this deterministic comparison: a saturated
short count can cost just the margin times the optimal long count. -/
theorem saturated_above (hA : 0 < A) (hp : 1 ≤ p) :
    let r := root A p
    NearFit A p ((p-1)*r) r r (A/r^2) r := by
  have ht : 0 < p := by linarith
  have hr := root_pos hA ht
  have he := mul_nonneg (sub_nonneg.mpr hp) hr.le
  have hx := excess hA ht hr
  rw [sub_self, zero_pow (by decide : 2 ≠ 0)] at hx
  simp only [mul_zero, zero_mul, zero_div] at hx
  refine ⟨he,hr,hr.le,by linarith,?_,?_⟩
  · have hcap : noiseCap p (root A p) (root A p) = root A p := by
      unfold noiseCap
      rw [min_eq_left (by linarith : root A p ≤ (root A p + root A p)/2)]
      simp
    rw [hcap]
    linarith
  · simp only [benchmark,effective,not_lt.mpr hp,↓reduceIte]
    linarith

variable {ι : Type*} {l : Filter ι}

private theorem close_limit {f g z : ι → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (hz : Tendsto z l (𝓝 0))
    (h : ∀ᶠ n in l, |f n-g n| ≤ z n) : Tendsto f l (𝓝 a) := by
  have hd : Tendsto (fun n => f n-g n) l (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h hz)
  simpa using hd.add hg

/-- Conditional limit at the two sides of the upper transition. Use c=0
from above and c=1 from below. The comparison errors must be smaller
than the price margin. The limiting matched loss is r/2 or 3r/2. -/
theorem transition_limit {p e u y B N : ι → ℝ} {c : ℝ}
    (hA : 0 < A) (hp : Tendsto p l (𝓝 1))
    (he : Tendsto e l (𝓝 0))
    (hm : Tendsto (fun n => e n / |p n-1|) l (𝓝 0))
    (side : ∀ᶠ n in l, (1 < p n ∧ c = 0) ∨ (p n < 1 ∧ c = 1))
    (fit : ∀ᶠ n in l, NearFit A (p n) (e n) (u n) (y n) (B n) (N n)) :
    let r := root A 1
    Tendsto u l (𝓝 r) ∧ Tendsto y l (𝓝 (c*r)) ∧
    Tendsto B l (𝓝 (r/2)) ∧ Tendsto N l (𝓝 (c*r)) ∧
    Tendsto (fun n => u n + y n) l (𝓝 ((1+c)*r)) ∧
    Tendsto (fun n => B n + N n) l (𝓝 ((1+2*c)*(r/2))) := by
  rcases eq_or_ne l ⊥ with hbot|hbot
  · simp [hbot]
  have : NeBot l := ⟨hbot⟩
  let r := root A 1
  have hr : 0 < r := root_pos hA one_pos
  have ht : Tendsto (fun n => effective 1 (p n)) l (𝓝 1) := by
    have hl := ((hp.const_mul 2).sub_const 1).min hp
    have eq : (fun n => effective 1 (p n)) = fun n => min (2*p n-1) (p n) := by
      funext n
      unfold effective
      split
      · exact (min_eq_left (by linarith)).symm
      · exact (min_eq_right (by linarith)).symm
    rw [eq]
    norm_num at hl
    exact hl
  have hroot : Tendsto (fun n => root A (effective 1 (p n))) l (𝓝 r) := by
    exact ((tendsto_const_nhds (x := 2*A)).div ht one_ne_zero).rpow_const
      (Or.inr (by positivity))
  have hbench : Tendsto (fun n => benchmark A (p n)) l (𝓝 (3*1*r/2)) :=
    ((ht.const_mul 3).mul hroot).div_const 2
  have hnear := (hp.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)))
  have hb := (fit.and hnear).mono fun n h => h.1.bounds hA h.2.le
  have hu : Tendsto u l (𝓝 r) := by
    have hz := ((he.const_mul 20).mul (hbench.add (he.const_mul 3))).sqrt
    simp only [mul_zero,zero_mul,Real.sqrt_zero] at hz
    refine close_limit hroot hz ?_
    filter_upwards [hb] with n h
    exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h.1)
  have hy : Tendsto y l (𝓝 (c*r)) := by
    have hz := hm.const_mul 5
    rw [mul_zero] at hz
    refine close_limit (hu.const_mul c) hz ?_
    filter_upwards [hb,side] with n h hs
    have hd : 0 < |p n-1| := abs_pos.mpr (sub_ne_zero.mpr (by rcases hs with h|h <;> linarith [h.1]))
    have eq : c*u n = shortTarget (p n) (u n) := by
      rcases hs with ⟨h,rfl⟩|⟨h,rfl⟩
      · simp [shortTarget,not_lt.mpr h.le]
      · simp [shortTarget,h]
    rw [eq,← mul_div_assoc,le_div_iff₀ hd,mul_comm]
    exact h.2.1
  have hz := he.const_mul 5
  rw [mul_zero] at hz
  have hB : Tendsto B l (𝓝 (r/2)) := by
    have hr3 : r^3 = 2*A := by simpa using root_cube hA one_pos
    have eq : A/r^2 = r/2 := by field_simp; nlinarith
    rw [← eq]
    exact close_limit (tendsto_const_nhds.div (hu.pow 2) (by positivity)) hz
      (hb.mono fun _ h => h.2.2.1)
  have hN : Tendsto N l (𝓝 (c*r)) := by
    have hc : c=0 ∨ c=1 := side.exists.elim fun _ h => h.imp And.right And.right
    have hlim := hy.min ((hu.add hy).div_const 2)
    rw [min_eq_left (by rcases hc with rfl|rfl <;> linarith : c*r ≤ (r+c*r)/2)] at hlim
    have hcap : Tendsto (fun n => noiseCap (p n) (u n) (y n)) l (𝓝 (c*r)) := by
      rcases hc with rfl | rfl
      · apply hy.congr'
        filter_upwards [side] with n hn
        have hlt : 1 < p n := by rcases hn with h|h; exact h.1; linarith [h.2]
        simp [noiseCap,hlt]
      · apply hlim.congr'
        filter_upwards [side] with n hn
        have hlt : p n < 1 := by rcases hn with h|h; linarith [h.2]; exact h.1
        simp [noiseCap,not_lt.mpr hlt.le]
    exact close_limit hcap hz (hb.mono fun _ h => h.2.2.2)
  refine ⟨hu,hy,hB,hN,?_,?_⟩
  · rw [add_mul,one_mul]
    exact hu.add hy
  · rw [show (1+2*c)*(root A 1/2) = r/2+c*r by unfold r; ring]
    exact hB.add hN

open MeasureTheory

/-- Transfer to convergence in probability on varying sample spaces.
Both the comparison error and the event on which it applies may be random. -/
theorem transition_prob {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p : ℕ → ℝ} {e u y B N : ∀ n, Ω n → ℝ} {c : ℝ}
    (hA : 0 < A) (hp : Tendsto p atTop (𝓝 1))
    (he : ConvergesProb μ e 0)
    (hm : ConvergesProb μ (fun n x => e n x / |p n-1|) 0)
    (side : ∀ᶠ n in atTop, (1 < p n ∧ c = 0) ∨ (p n < 1 ∧ c = 1))
    (fit : ∀ᶠ z in probFilter μ, NearFit A (p z.1) (e z.1 z.2)
      (u z.1 z.2) (y z.1 z.2) (B z.1 z.2) (N z.1 z.2)) :
    let r := root A 1
    ConvergesProb μ u r ∧ ConvergesProb μ y (c*r) ∧
    ConvergesProb μ B (r/2) ∧ ConvergesProb μ N (c*r) ∧
    ConvergesProb μ (fun n x => u n x + y n x) ((1+c)*r) ∧
    ConvergesProb μ (fun n x => B n x + N n x) ((1+2*c)*(r/2)) := by
  simp only [convergesProb_iff] at he hm ⊢
  exact transition_limit (l := probFilter μ) (p := fun z => p z.1) (c := c)
    (e := fun z => e z.1 z.2) (u := fun z => u z.1 z.2) (y := fun z => y z.1 z.2)
    (B := fun z => B z.1 z.2) (N := fun z => N z.1 z.2)
    hA (hp.comp (probFilter_fst μ)) he hm ((probFilter_fst μ).eventually side) fit

end OracleCount.Penalised.Price
