module

public import TameBins.EdgeInterface
public import TameBins.EnvelopeZone
import Mathlib.Tactic

/-!
# A sample whose size is not tied to the intensity

The Gap library treats `n` observations with the intensity `n f`. Here a sample of any size `m`, with
the mass `n f`, is padded with `n` more points to the right of a place `b`, and the density is changed
to `n f / (m+n)` to the left of `b` (`exists_pad`). Then size and intensity agree, and to the left of
`b` nothing changes: the best lists (`Pad.opt_iff`), the costs (`Pad.cost`), and the counts of the
windows (`Pad.winCounts`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge
open OracleCount (Batch Bins draw countIn)
open OracleCount.CLT (winCost winCounts)
open OracleCount.AlmostSure (PartOn occ binCost cnt)
open FreeCuts (Knot below upto)
open Envelope (NearBest)

variable {f g : ℝ → ℝ} {n m k : ℕ} {X : Fin m → ℝ} {Y : Fin k → ℝ} {I : Set ℝ} {p q z : Knot}
  {s : List Knot} {a b c ε : ℝ} {P : Bins}

/-- To the left of `b` the sample `Y` is the sample `X`, and the intensity `k g` is `n f`. The size of
`Y` is `k`. -/
structure Pad (f : ℝ → ℝ) (n : ℕ) (X : Fin m → ℝ) (b : ℝ) (g : ℝ → ℝ) (Y : Fin k → ℝ) : Prop where
  size : 0 < n
  size' : 0 < k
  dens : Density f
  dens' : Density g
  inj : Function.Injective Y
  eq : ∀ x ≤ b, k * g x = n * f x
  count : ∀ S ⊆ Iic b, countIn S (draw k Y) = countIn S (draw m X)

theorem below_count (X : Fin m → ℝ) (t : ℝ) : countIn (Iio t) (draw m X) = below X t := by
  have key (w : Batch) : countIn (Iio t) w = below w.2 t := by
    simp only [countIn, below, mem_Iio, Finset.sum_boole, Nat.cast_id]
  exact key ⟨m, X⟩

theorem upto_count (X : Fin m → ℝ) (t : ℝ) : countIn (Iic t) (draw m X) = upto X t := by
  have key (w : Batch) : countIn (Iic t) w = upto w.2 t := by
    simp only [countIn, upto, mem_Iic, Finset.sum_boole, Nat.cast_id]
  exact key ⟨m, X⟩

/-- **The padding.** -/
theorem exists_pad (hf : Density f) (hn : 0 < n) (hX : Function.Injective X) (b : ℝ) :
    ∃ (g : ℝ → ℝ) (Y : Fin (m + n) → ℝ), Pad f n X b g Y := by
  classical
  have hk : (0 : ℝ) < (m + n : ℕ) := by exact_mod_cast (by omega : 0 < m + n)
  set c : ℝ := n / (m + n : ℕ) with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := by rw [hc, div_le_one hk]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  set J := ∫ x in Iic b, f x with hJ
  have j0 : 0 ≤ J := integral_nonneg hf.nonneg
  have j1 : J ≤ 1 := by
    rw [← hf.total]
    exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
  have hr : 0 ≤ 1 - c * J := by nlinarith
  obtain ⟨K, hK⟩ := (finite_range X).bddAbove
  let u (j : Fin n) : ℝ := max K b + 1 + j
  have hu (j) : K < u j ∧ b < u j := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    constructor
    · linarith [le_max_left K b]
    · linarith [le_max_right K b]
  refine ⟨fun x => (Iic b).indicator (fun x => c * f x) x +
    (Ioc b (b + 1)).indicator (fun _ => 1 - c * J) x, Fin.append X u, hn, by omega, hf,
    ⟨?_, fun x => ?_, ?_, ?_⟩, ?_, fun x hx => ?_, fun S hS => ?_⟩
  · exact ((hf.meas.const_mul c).indicator measurableSet_Iic).add
      (measurable_const.indicator measurableSet_Ioc)
  · exact add_nonneg (indicator_nonneg (fun x _ => mul_nonneg c0 (hf.nonneg x)) x)
      (indicator_nonneg (fun _ _ => hr) x)
  · exact ((hf.integrable.const_mul c).indicator measurableSet_Iic).add
      ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)))
  · rw [integral_add ((hf.integrable.const_mul c).indicator measurableSet_Iic)
      ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioc,
      integral_const_mul, setIntegral_const]
    simp [hJ]
  · refine Fin.append_injective_iff.2 ⟨hX, fun i j h => ?_, fun i j h => ?_⟩
    · have : (i : ℝ) = j := by simpa [u] using h
      exact Fin.ext (by exact_mod_cast this)
    · exact absurd (hK ⟨i, rfl⟩) (not_le.2 (h ▸ (hu j).1))
  · rw [indicator_of_mem (show x ∈ Iic b from hx),
      indicator_of_notMem (fun h : x ∈ Ioc b (b + 1) => not_le.2 h.1 hx), add_zero, hc]
    field_simp
  · change (∑ i : Fin (m + n), if Fin.append X u i ∈ S then 1 else 0) =
      ∑ i : Fin m, if X i ∈ S then 1 else 0
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin n)) fun j _ =>
      ite_eq_right fun h => not_le.2 (hu j).2 (hS h), add_zero]

namespace Pad

theorem below (h : Pad f n X b g Y) {t : ℝ} (ht : t ≤ b) :
    FreeCuts.below Y t = FreeCuts.below X t := by
  rw [← below_count, ← below_count]; exact h.count _ fun x hx => (le_of_lt hx).trans ht

theorem upto (h : Pad f n X b g Y) {t : ℝ} (ht : t ≤ b) : FreeCuts.upto Y t = FreeCuts.upto X t := by
  rw [← upto_count, ← upto_count]; exact h.count _ fun x hx => le_trans hx ht

theorem knots (h : Pad f n X b g Y) (hz : z.1 ≤ b) :
    z ∈ Gap.knots I Y ↔ z ∈ Gap.knots I X := by
  simp only [Gap.knots, Rigid.allowed, mem_inter_iff, mem_ofPred_eq, h.below hz, h.upto hz]

theorem mass (h : Pad f n X b g Y) {x y : ℝ} (hx : x ≤ b) (hy : y ≤ b) :
    Edge.mass g k y - Edge.mass g k x = Edge.mass f n y - Edge.mass f n x := by
  rw [mass_sub h.dens, mass_sub h.dens', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => h.eq t ?_
  exact ht.2.trans (max_le hx hy)

theorem total (h : Pad f n X b g Y) : ∀ s : List Knot, (∀ z ∈ s, z.1 ≤ b) →
    Edge.total (Edge.mass g k) s = Edge.total (Edge.mass f n) s
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: s, hs => by
    rw [Edge.total, Edge.total, h.total (q :: s) fun z hz => hs z (List.mem_cons_of_mem _ hz),
      price, price, h.mass (hs p (by simp)) (hs q (by simp))]

theorem places {X : Fin m → ℝ} (hs : IsPart I X p (some q) s) : ∀ z ∈ s, z.1 ∈ Icc p.1 q.1 :=
  Rest.seg_places (A := Gap.knots I X) ⟨hs.chain, hs.first, hs.last q rfl, hs.mem⟩

theorem isPart (h : Pad f n X b g Y) (hq : q.1 ≤ b) :
    IsPart I Y p (some q) s ↔ IsPart I X p (some q) s :=
  ⟨fun hs => ⟨hs.chain, hs.first, hs.last, fun z hz =>
      (h.knots ((places hs z hz).2.trans hq)).1 (hs.mem z hz)⟩,
    fun hs => ⟨hs.chain, hs.first, hs.last, fun z hz =>
      (h.knots ((places hs z hz).2.trans hq)).2 (hs.mem z hz)⟩⟩

/-- **The best lists are the best parts of histograms** for the padded sample. -/
theorem opt_iff (h : Pad f n X b g Y) (hq : q.1 ≤ b) :
    Opt (Edge.mass f n) I X p (some q) s ↔ Rigid.IsBest g k (Gap.knots I Y) p q s := by
  rw [← Edge.opt_iff h.dens'.integrable h.size']
  have e {s} (hs : IsPart I X p (some q) s) := h.total s fun z hz => (places hs z hz).2.trans hq
  simp only [Opt, h.isPart hq]
  exact and_congr_right fun hs => forall₂_congr fun s' hs' => by rw [e hs, e hs']

/-! ### Partitions -/

theorem occ_eq (h : Pad f n X b g Y) (hP : PartOn a c P) (hc : c ≤ b) :
    occ (draw k Y) P = occ (draw m X) P := by
  refine Finset.filter_congr fun e he => ?_
  rw [cnt, cnt, h.count (Ico e.1 e.2) fun x hx => hx.2.le.trans ((hP.proper e he).2.2.trans hc)]

theorem cost (h : Pad f n X b g Y) (hP : PartOn a c P) (hc : c ≤ b) :
    winCost g k (draw k Y) P = n / k * winCost f n (draw m X) P := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast h.size.ne'
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast h.size'.ne'
  rw [winCost, winCost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨-, h2, h3⟩ := hP.proper e he
  have h4 : e.2 - e.1 ≠ 0 := (sub_pos.2 h2).ne'
  rw [binCost, binCost, cnt, cnt, h.count (Ico e.1 e.2) fun x hx => hx.2.le.trans (h3.trans hc)]
  set N : ℝ := (countIn (Ico e.1 e.2) (draw m X) : ℝ)
  have e1 : ∫ x in e.1..e.2, (g x - N / (k * (e.2 - e.1))) ^ 2 =
      ∫ x in e.1..e.2, (n / k : ℝ) ^ 2 * (f x - N / (n * (e.2 - e.1))) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h2.le] at hx
    have h5 := h.eq x (hx.2.trans (h3.trans hc))
    have h6 : g x = n * f x / k := by rw [← h5]; field_simp
    simp only [h6]
    field_simp
  rw [e1, intervalIntegral.integral_const_mul]
  generalize (∫ x in e.1..e.2, (f x - N / (n * (e.2 - e.1))) ^ 2) = A
  field_simp

/-- Near-best partitions. -/
theorem nearBest (h : Pad f n X b g Y) (hc : c ≤ b) :
    NearBest g k (draw k Y) a c (n / k * ε) P ↔ NearBest f n (draw m X) a c ε P := by
  have hκ : (0 : ℝ) < n / k := div_pos (by exact_mod_cast h.size) (by exact_mod_cast h.size')
  have key {Q} (hP : PartOn a c P) (hQ : PartOn a c Q) :
      winCost g k (draw k Y) P ≤ winCost g k (draw k Y) Q + n / k * ε ↔
        winCost f n (draw m X) P ≤ winCost f n (draw m X) Q + ε := by
    rw [h.cost hP hc, h.cost hQ hc, ← mul_add, mul_le_mul_iff_right₀ hκ]
  exact ⟨fun H => ⟨H.part, fun Q hQ => (key H.part hQ).1 (H.best Q hQ)⟩,
    fun H => ⟨H.part, fun Q hQ => (key H.part hQ).2 (H.best Q hQ)⟩⟩

/-- **The counts of a window.** -/
theorem winCounts (h : Pad f n X b g Y) (hc : c ≤ b) :
    winCounts g k a c (draw k Y) = winCounts f n a c (draw m X) := by
  have hκ : (0 : ℝ) < n / k := div_pos (by exact_mod_cast h.size) (by exact_mod_cast h.size')
  ext j
  constructor
  · intro hj ε hε
    obtain ⟨P, h1, h2, h3⟩ := hj (n / k * ε) (by positivity)
    have h4 := (h.nearBest (a := a) hc).1 ⟨h1, h2⟩
    exact ⟨P, h4.part, h4.best, by rw [← h.occ_eq h1 hc]; exact h3⟩
  · intro hj ε hε
    obtain ⟨P, h1, h2, h3⟩ := hj (ε / (n / k)) (by positivity)
    have h4 := (h.nearBest (a := a) (ε := ε / (n / k)) hc).2 ⟨h1, h2⟩
    rw [mul_div_cancel₀ _ hκ.ne'] at h4
    exact ⟨P, h4.part, h4.best, by rw [h.occ_eq h1 hc]; exact h3⟩

theorem contOn (h : Pad f n X b g Y) (hf : ContinuousOn f (Icc a b)) : ContinuousOn g (Icc a b) := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast h.size'.ne'
  refine (hf.const_mul ((n : ℝ) / k)).congr fun x hx => ?_
  have := h.eq x hx.2
  field_simp; linarith

end Pad

end TameBins.Edge
