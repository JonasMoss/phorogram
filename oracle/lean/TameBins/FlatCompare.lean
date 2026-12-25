module

public import TameBins.FlatErr
public import TameBins.FlatScale
public import TameBins.FlatEdge
import Mathlib.Tactic

/-!
# The comparison on flat intervals

`flat_compare`: Theorem B of `oracle/notes/flat-rayleigh.md`, in the form `Rest.FlatCompare`. For
most samples the up-crossings are stable, the lines of best histograms in the interval are close to
the diagonal, and the error is a small multiple of √n plus a constant (`good_upper`, `good_lower`).
For the other samples the variables `W` and `q` of `tube_all` and `err_moment` bound all numbers.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (IsBest knots)
open OracleCount (iidLaw draw)

variable {n K : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {α β c e η ε : ℝ}

theorem meet_le {k : ℕ} {Y : Fin k → ℝ} (hY : Nice Y) :
    meetNo Y ≤ ups (line 0 k) Y (Ioc 0 1) + 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := meetNo_le Y; omega
  have h1 := meet_le_ups hY.inj (fun i => Ioo_subset_Ico_self (hY.mem i)) (fun i => (hY.mem i).1.ne') hk
  have h2 := hY.grid 0 k (by positivity)
  omega

/-- The upper bound for good samples. -/
theorem good_upper (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (hY : Nice (smp α β X))
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    (hK : 0 < K) (hε : 0 ≤ ε) (hT : Stable K η ε (smp α β X)) (hη : 4*e ≤ η * √(num' α β X))
    (hk : 0 < num' α β X) (h : IsBest f D X s) :
    (Rest.inside (Icc α β) s : ℝ) ≤ meetNo (smp α β X) + ε * √(num' α β X) + 3 := by
  set k := num' α β X
  set Y := smp α β X
  rcases inside_le hf hn hD hS hY he h with h0 | ⟨r, d, h1, h2, h3⟩
  · rw [h0]; push_cast; positivity
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hKw : (K:ℝ)*(1/K) = 1 := by field_simp
  have close {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |line r d x - k*x| ≤ η*√k := by
    have := line_close (c := r) (d := d - k) (p := 0) (h := 1) hx (e := 4*e)
      (by simpa [line] using h1) (by convert h2 using 2; unfold line; ring)
    refine le_trans (le_of_eq ?_) (this.trans hη)
    congr 1; unfold line; ring
  have key : ∀ i ∈ Finset.range K, (ups (line r d) Y (cellAt (1/K) i) : ℝ) ≤
      ups (line 0 k) Y (cellAt (1/K) i) + ε*√k/K := by
    intro i hi
    have hi : ((i:ℝ)+1) ≤ K := by exact_mod_cast Finset.mem_range.1 hi
    have a1 : (0:ℝ) ≤ i*(1/K) := by positivity
    have a2 : (i:ℝ)*(1/K) + 1/K ≤ 1 := by
      calc (i:ℝ)*(1/K) + 1/K = (i+1)*(1/K) := by ring
        _ ≤ K*(1/K) := by gcongr
        _ = 1 := hKw
    have a3 : (0:ℝ) < 1/K := by positivity
    have := (hT i (by exact_mod_cast hi)).2 r d (close ⟨a1, by linarith⟩) (close ⟨by linarith, a2⟩)
    linarith [(abs_le.1 this).2]
  have s1 := ups_sum (line r d) Y (h := 1/K) (by positivity) K
  have s2 := ups_sum (line 0 k) Y (h := 1/K) (by positivity) K
  rw [hKw] at s1 s2
  have s3 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hK0.ne'] at s3
  have s4 : (ups (line r d) Y (Ioc 0 1) : ℝ) ≤ ups (line 0 k) Y (Ioc 0 1) + ε*√k := by
    rw [s1, s2]; push_cast; exact s3
  have s5 : (ups (line 0 k) Y (Ioc 0 1) : ℝ) ≤ meetNo Y + 1 := by
    exact_mod_cast ups_le_meet hY.inj (fun i => Ioo_subset_Ico_self (hY.mem i)) hk
  have s6 : (Rest.inside (Icc α β) s : ℝ) ≤ ups (line r d) Y (Ioc 0 1) + 2 := by exact_mod_cast h3
  linarith

/-- From fourth powers to the error, for samples that are not good. -/
theorem tail_sq {u R N W θ : ℝ} (hR : 1 ≤ R) (hN : 1 ≤ N) (hW : 0 ≤ W) (hθ : 0 < θ)
    (h : u^4 ≤ (2*R)^5 * N^2 * W) :
    (u+3)^2 ≤ N * (θ*W + θ*(2*R)^12 + (18 + 1/(4*θ^3))) := by
  set t := (2*R)^3 with ht
  have ht0 : 0 < t := by positivity
  have h1 : u^4 ≤ t^2 * N^2 * W := by
    refine h.trans ?_
    have : (2*R)^5 ≤ t^2 := by
      rw [ht, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr
  have h2 : 2*u^2 ≤ N*(θ*W + t^2/θ) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have h3 : 4*(t^2*W) ≤ (θ*W + t^2/θ)^2 := by
      have e : θ*W * (t^2/θ) = t^2*W := by field_simp
      nlinarith [sq_nonneg (θ*W - t^2/θ)]
    calc (2*u^2)^2 = 4*u^4 := by ring
      _ ≤ 4*(t^2*N^2*W) := by linarith
      _ = N^2*(4*(t^2*W)) := by ring
      _ ≤ N^2*(θ*W + t^2/θ)^2 := by gcongr
      _ = _ := by ring
  have h4 : t^2/θ ≤ θ*(2*R)^12 + 1/(4*θ^3) := by
    have e : (2*R)^12 = (t^2)^2 := by rw [ht]; ring
    rw [e]
    have e1 : θ*(t^2)^2 + 1/(4*θ^3) - t^2/θ = θ*(t^2 - 1/(2*θ^2))^2 := by field_simp; ring
    have : 0 ≤ θ*(t^2 - 1/(2*θ^2))^2 := by positivity
    linarith
  have h5 : N*(θ*W + t^2/θ) ≤ N*(θ*W + (θ*(2*R)^12 + 1/(4*θ^3))) := by gcongr
  nlinarith [sq_nonneg (u-3)]

theorem pow_twelve {q : ℝ} (hq : 0 ≤ q) : (2*(5+4*q))^12 ≤ 18^12*(1+q^32) := by
  rcases le_total q 1 with h | h
  · calc (2*(5+4*q))^12 ≤ 18^12 := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · calc (2*(5+4*q))^12 ≤ (18*q)^12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
      _ = 18^12*q^12 := by ring
      _ ≤ 18^12*(1+q^32) := by
        have : q^12 ≤ q^32 := pow_le_pow_right₀ h (by norm_num)
        gcongr; linarith

/-- For all samples: the number of bins and the count of the uniform problem. -/
theorem all_bound (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (hY : Nice (smp α β X))
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    {R W θ : ℝ} (hR : 1 ≤ R) (hR' : 4*e ≤ R*√n) (hW : 0 ≤ W) (hθ : 0 < θ)
    (H : ∀ r d R : ℝ, 1 ≤ R → |r| ≤ R*√n → |r+d-num' α β X| ≤ R*√n →
      (ups (line r d) (smp α β X) (Ioc 0 1) : ℝ)^4 ≤ (2*R)^5 * n^2 * W) :
    (∀ s, IsBest f D X s → (Rest.inside (Icc α β) s : ℝ) ≤
      √(n * (θ*W + θ*(2*R)^12 + (18 + 1/(4*θ^3))))) ∧
    (meetNo (smp α β X) : ℝ) ≤ √(n * (θ*W + θ*(2*R)^12 + (18 + 1/(4*θ^3)))) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have key {r d : ℝ} (h1 : |r| ≤ R*√n) (h2 : |r+d-num' α β X| ≤ R*√n) :
      (ups (line r d) (smp α β X) (Ioc 0 1) : ℝ) + 3 ≤
        √(n * (θ*W + θ*(2*R)^12 + (18 + 1/(4*θ^3)))) :=
    Real.le_sqrt_of_sq_le (tail_sq hR hn' hW hθ (H r d R hR h1 h2))
  constructor
  · intro s h
    rcases inside_le hf hn hD hS hY he h with h0 | ⟨r, d, h1, h2, h3⟩
    · rw [h0, Nat.cast_zero]; exact Real.sqrt_nonneg _
    · have h3 : (Rest.inside (Icc α β) s : ℝ) ≤ ups (line r d) (smp α β X) (Ioc 0 1) + 2 := by
        exact_mod_cast h3
      linarith [key (h1.trans hR') (h2.trans hR')]
  · have h3 : (meetNo (smp α β X) : ℝ) ≤ ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) + 3 := by
      exact_mod_cast meet_le hY
    exact h3.trans (key (by simp; positivity) (by simp; positivity))

end TameBins.FlatPiece
