module
public import HaarRisk.CartDepth
public import HaarRisk.CartEqual
import Mathlib.Tactic

/-! Two generations suffice if the three expectation bounds in the
computer-assisted argument hold. This file does not verify the integration. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Two
open MeasureTheory Depth

/-- A child with bias b can save at most (b - z²)₊ relative to stopping. -/
def save (b z : ℝ) := max 0 (b - z^2)

def fraction (B x : ℝ) := min 1 (max 0 ((4-x)/B))

/-- The fractional charge matters at large root noise. This is the chord
of the positive part over the interval of possible child savings. -/
theorem chord {B x t : ℝ} (hb : 0 < B) (ht : 0 ≤ t) (ht' : t ≤ B) :
    max 0 (4 - x - B + t) ≤ max 0 (4 - x - B) + fraction B x * t := by
  unfold fraction
  by_cases h : 4-x ≤ 0
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hb.le)]
    simp only [min_eq_right zero_le_one,zero_mul,add_zero]
    exact max_le (le_max_left _ _) (by linarith [le_max_left (0:ℝ) (4-x-B)])
  rw [max_eq_right (div_nonneg (le_of_not_ge h) hb.le)]
  rcases le_total B (4-x) with h' | h'
  · rw [min_eq_left ((le_div_iff₀ hb).2 (by linarith))]
    exact max_le (by linarith [le_max_left (0:ℝ) (4-x-B)])
      (by linarith [le_max_right (0:ℝ) (4-x-B)])
  rw [min_eq_right ((div_le_iff₀ hb).2 (by linarith)),max_eq_left
    (show 4-x-B ≤ 0 by linarith),zero_add,div_mul_eq_mul_div]
  exact max_le (div_nonneg (mul_nonneg (le_of_not_ge h) ht) hb.le)
    ((le_div_iff₀ hb).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr ht')]))

theorem two_steps {α : Type*} (G : Growth α) {i : α} (hi : G.bias i = 4)
    (hb : 0 < G.bias (G.left i) + G.bias (G.right i)) {c : ℝ} (hc : Pays G i c) :
    let B := G.bias (G.left i) + G.bias (G.right i)
    let x := G.noise i ^ 2
    4 - c ≤ max 0 (4 - x - B) + fraction B x *
      (save (G.bias (G.left i)) (G.noise (G.left i)) +
       save (G.bias (G.right i)) (G.noise (G.right i))) := by
  have bounds (j : α) : 0 ≤ save (G.bias j) (G.noise j) ∧
      save (G.bias j) (G.noise j) ≤ G.bias j :=
    ⟨le_max_left _ _, max_le (G.nonneg j) (sub_le_self _ (sq_nonneg _))⟩
  refine le_trans ?_ (chord hb (add_nonneg (bounds _).1 (bounds _).1)
    (add_le_add (bounds _).2 (bounds _).2))
  have h := any_pruning G hc 2
  have hid (j : α) : lower G 1 j = G.bias j - save (G.bias j) (G.noise j) := by
    simp only [lower,add_zero,save]
    rcases le_total (G.bias j) (G.noise j ^ 2) with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h),sub_sub_cancel]
  rw [lower,hi,hid,hid] at h
  rcases min_le_iff.mp h with h|h
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact le_trans (by linarith) (le_max_right _ _)

/-- A negative winner when the signed maximum is at least half. -/
theorem negative {a z m : ℝ} (ha : 1.5 ≤ a) (hw : a+z ≤ -m) (hm : 0.5 ≤ m) :
    4 ≤ z^2 := by nlinarith

theorem exceptional {a z : ℝ} (ha : 1.5 ≤ a) (hw : a+z ≤ 0.5) :
    1 ≤ z^2 := by nlinarith

/-- Charge each child saving to simultaneous bounds on all its scores.
The index j = 0,...,K-1 represents the right endpoint (j+1)/K. -/
theorem tubes {b a s z : ℝ} {K : ℕ} (hK : 0 < K) (hs : |s| ≤ a)
    {ι : Type*} (score : ι → ℝ) (hw : ∀ i, |score i| ≤ |s+z|)
    (t : ℕ → ℝ) (ht : ∀ j < K, (∀ i, |score i| ≤
      a + Real.sqrt (((j:ℝ)+1)*(b/K))) → b/K ≤ t j)
    (hn : ∀ j < K, 0 ≤ t j) :
    save b z ≤ ∑ j ∈ Finset.range K, t j := by
  let w := b/(K:ℝ)
  have aux (m : ℕ) (hm : m ≤ K) :
      (m:ℝ)*w - z^2 ≤ ∑ j ∈ Finset.range m, t j := by
    induction m with
    | zero => simp; nlinarith [sq_nonneg z]
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      by_cases hl : z^2 ≤ ((m:ℝ)+1)*w
      · have hz := Real.sqrt_le_sqrt hl
        rw [Real.sqrt_sq_eq_abs] at hz
        have htm : w ≤ t m := ht m hm (fun i => (hw i).trans
          ((abs_add_le s z).trans (add_le_add hs hz)))
        linarith [ih (by omega)]
      · have htm := Finset.sum_nonneg (s := Finset.range (m+1)) (f := t)
          (fun j hj => hn j ((Finset.mem_range.mp hj).trans_le hm))
        rw [Finset.sum_range_succ] at htm
        linarith
  have hi := aux K le_rfl
  rw [show (K:ℝ)*w = b by unfold w; field_simp] at hi
  exact max_le (Finset.sum_nonneg fun j hj => hn j (Finset.mem_range.mp hj)) hi

/-- Integrating the exceptional event and the two parts of the chord.
The bounds on their expectations are external inputs. -/
theorem compare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X C small root children : Ω → ℝ)
    (hx : Integrable X μ) (hc : Integrable C μ) (hs : Integrable small μ)
    (hr : Integrable root μ) (hk : Integrable children μ)
    (hX : (∫ ω, X ω ∂μ) = 1)
    (h : ∀ᵐ ω ∂μ, 4-C ω ≤ small ω + root ω + children ω)
    (hsmall : (∫ ω, small ω ∂μ) ≤ 0.024)
    (hroot : (∫ ω, root ω ∂μ) ≤ 1.371) (hchild : (∫ ω, children ω ∂μ) ≤ 0.585)
    {w : ℝ} (hw : 0 < w) (hh : w^3 = 6) :
    1.006 * equalRisk w < (∫ ω, X ω + C ω ∂μ) / (2*w) := by
  have h' := integral_mono_ae ((integrable_const (4:ℝ)).sub hc) ((hs.add hr).add hk) h
  have a : Integrable (fun ω => small ω + root ω) μ := hs.add hr
  simp only [Pi.add_apply,Pi.sub_apply] at h'
  rw [integral_sub (integrable_const _) hc,integral_const,probReal_univ,one_smul,
    integral_add a hk,integral_add hs hr] at h'
  rw [integral_add hx hc,lt_div_iff₀ (by positivity)]
  linarith [(equal_best hw hh).1]

end OracleCount.Cart.Two
