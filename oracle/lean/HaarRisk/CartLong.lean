module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # CART from one long root

Deterministic parts of the coupling and the reduction to a compact
octave. The two bounds on changes in mean cost are hypotheses.
See oracle/notes/cart-long.md for the Brownian argument. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Long
open Filter Set
open scoped Topology

/-- Clear the denominator against the winning height H. The signed score
is a*s + (w-c)/s with chord c. -/
theorem score_le {a s w c H : ℝ} (hs : 0 < s) :
    a*s + (w-c)/s ≤ H ↔ w + (-c + a*s^2 - H*s) ≤ 0 := by
  rw [← le_sub_iff_add_le', div_le_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- If both tilted parabolas pick x, so does the CART objective W+G.
Here the derivative estimate on the comparison segment is given in
secant form for the residual G(z)+z²/4. -/
theorem same_cut {x y η : ℝ} {W G : ℝ → ℝ}
    (hlo : W y - (y+η)^2/4 ≤ W x - (x+η)^2/4)
    (hhi : W y - (y-η)^2/4 ≤ W x - (x-η)^2/4)
    (hwin : W x + G x ≤ W y + G y)
    (hsec : y ≠ x → G y + y^2/4 - (G x + x^2/4) < η/2 * |y-x|) :
    y = x := by
  by_contra h
  specialize hsec h
  rcases lt_or_gt_of_ne h with hl|hr
  · rw [abs_of_neg (sub_neg.mpr hl)] at hsec
    linarith
  · rw [abs_of_pos (sub_pos.mpr hr)] at hsec
    linarith

/-- The signed offsets include the choice of left or right. -/
def descend (l : ℝ) : List ℝ → ℝ
  | [] => l
  | u :: us => descend (l/2 + u) us

theorem matching_offsets (l r : ℝ) (us : List ℝ) :
    descend l us - descend r us = (l-r)/2^us.length := by
  induction us generalizing l r with
  | nil => simp [descend]
  | cons u us ih =>
    rw [descend, descend, ih, List.length_cons, pow_succ]
    ring

/-- At a later step both trees take the same cut in translated
coordinates. The Boolean records whether we keep the left child. -/
def follow (a b : ℝ) : List (Bool × ℝ) → ℝ × ℝ
  | [] => (a, b)
  | (true, x) :: xs => follow a x xs
  | (false, x) :: xs => follow x b xs

theorem both_turns {xs : List (Bool × ℝ)}
    (hl : ∃ x, (true, x) ∈ xs) (hr : ∃ x, (false, x) ∈ xs)
    (a b c d : ℝ) : follow a b xs = follow c d xs := by
  suffices ∀ (ys : List (Bool × ℝ)) (i j k l : ℝ),
      (i = k ∨ ∃ x, (false, x) ∈ ys) → (j = l ∨ ∃ x, (true, x) ∈ ys) →
      follow i j ys = follow k l ys from this xs a b c d (.inr hr) (.inr hl)
  intro ys
  induction ys with
  | nil => simp [follow]
  | cons y ys ih =>
    obtain ⟨z, x⟩ := y
    intro i j k l hf ht
    cases z
    · exact ih x j x l (.inl rfl) (by simpa using ht)
    · exact ih i x k x (by simpa using hf) (.inl rfl)

abbrev Phase := Set.Icc (0 : ℝ) 1

/-- For CART take C n s = L times the mean cost per length at
L * 2^(N+n+s). The starting N can be chosen arbitrarily large. -/
structure Estimates (C : ℕ → Phase → ℝ) (B r : ℝ) : Prop where
  nonneg : 0 ≤ r
  lt_one : r < 1
  step : ∀ s n, dist (C n s) (C (n+1) s) ≤ B * r^n
  nearby : ∀ n, ∃ δ > 0, ∀ s t, dist s t < δ → dist (C n s) (C n t) ≤ B * r^n
  seam : ∀ n, C n 1 = C (n+1) 0

def profile (C : ℕ → Phase → ℝ) (s : Phase) : ℝ :=
  limUnder atTop fun n => C n s

namespace Estimates
variable {C : ℕ → Phase → ℝ} {B r : ℝ} (h : Estimates C B r)
include h

theorem converges (s : Phase) :
    Tendsto (fun n => C n s) atTop (𝓝 (profile C s)) :=
  (cauchySeq_of_le_geometric r B h.lt_one (h.step s)).tendsto_limUnder

theorem tail (s : Phase) (n : ℕ) :
    dist (C n s) (profile C s) ≤ B*r^n/(1-r) :=
  dist_le_of_le_geometric_of_tendsto r B h.lt_one (h.step s) (h.converges s) n

theorem endpoints : profile C 1 = profile C 0 :=
  tendsto_nhds_unique_of_eventuallyEq (h.converges 1)
    ((h.converges 0).comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall h.seam)

theorem continuous : Continuous (profile C) := by
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one
  have hlim : Tendsto (fun n : ℕ => B*r^n/(1-r) + B*r^n/(1-r) + B*r^n) atTop (𝓝 0) := by
    have ha := hp.const_mul B
    have hb := ha.div_const (1-r)
    simpa using (hb.add hb).add ha
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨δ, hd, he⟩ := h.nearby n
  refine ⟨δ, hd, fun s hs => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4_right _ _ (C n s) (C n t))
  rw [dist_comm (profile C s), dist_comm (profile C t)]
  exact lt_of_le_of_lt (add_le_add (add_le_add (h.tail s n) (h.tail t n)) (he s t hs)) hn

/-- Strict separation at each phase is equivalent to one positive
margin valid for every sufficiently large octave and all its phases. -/
theorem gap_iff (c : ℝ) :
    (∀ s, c < profile C s) ↔
      ∃ ε > 0, ∀ᶠ n in atTop, ∀ s, c + ε ≤ C n s := by
  constructor
  · intro hg
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set Phase).Nonempty) h.continuous.continuousOn
    let ε := (profile C t - c)/2
    have he : 0 < ε := half_pos (sub_pos.mpr (hg t))
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one
    have hh : Tendsto (fun n : ℕ => B*r^n/(1-r)) atTop (𝓝 0) := by
      simpa using (hp.const_mul B).div_const (1-r)
    refine ⟨ε, he, ?_⟩
    filter_upwards [hh.eventually_lt_const he] with n hn
    intro s
    have hm : profile C t ≤ profile C s := ht (Set.mem_univ s)
    have hd := (h.tail s n).trans_lt hn
    rw [Real.dist_eq] at hd
    unfold ε at *
    linarith [(abs_lt.mp hd).1]
  · rintro ⟨ε, he, hε⟩ s
    exact lt_of_lt_of_le (lt_add_of_pos_right c he)
      (ge_of_tendsto (h.converges s) (hε.mono fun _ hn => hn s))

end Estimates

/-- Only *downward* changes need a numerical bound to certify a gap.
The initial octave is covered by finitely many certified lower bounds.
The sets may overlap and the lower bounds can vary between sets. -/
theorem finite_certificate {C : ℕ → Phase → ℝ} {D q c : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hq' : q < 1)
    (hdrop : ∀ n s, C n s - C (n+1) s ≤ D*q^n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (cover : ι → Set Phase) (cost : ι → ℝ)
    (hc : ∀ s, ∃ i, s ∈ cover i)
    (hl : ∀ i, ∀ s ∈ cover i, cost i ≤ C 0 s)
    (hgap : ∀ i, c + D/(1-q) < cost i) :
    ∃ ε > 0, ∀ n s, c + ε ≤ C n s := by
  have hd : 0 < 1-q := sub_pos.mpr hq'
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  refine ⟨cost j - (c + D/(1-q)), sub_pos.mpr (hgap j), ?_⟩
  intro n s
  have hb : C 0 s - D/(1-q) + D*q^n/(1-q) ≤ C n s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hid : D*q^n/(1-q) - D*q^(n+1)/(1-q) = D*q^n := by
        rw [pow_succ]
        field_simp
      linarith [hdrop n s]
  obtain ⟨i, hi⟩ := hc s
  have hj' := (hj i (Finset.mem_univ i)).trans (hl i s hi)
  have he : 0 ≤ D*q^n/(1-q) := by positivity
  linarith

/-- The very large cutoff in cart-tail.md. For C n s in units per
matched block, a starting octave above 3.15 leaves a gap of 0.148.
The Brownian estimate and the starting lower bound are inputs. -/
theorem cutoff_gap {C : ℕ → Phase → ℝ} (hstart : ∀ s, 3.15 ≤ C 0 s)
    (hdrop : ∀ n s, C n s - C (n+1) s ≤
      (2*10^14*356^8/2^128 : ℝ) * (0.85*(1+1/354)^8)^n) :
    ∃ ε > 0, ∀ n s, 3.148 + ε ≤ C n s := by
  refine finite_certificate (by norm_num) (by norm_num) (by norm_num) hdrop
    (fun _ : Unit => Set.univ) (fun _ => 3.15)
    (fun s => ⟨(), Set.mem_univ s⟩) (fun _ s _ => hstart s) ?_
  intro i
  norm_num

end OracleCount.Cart.Long
