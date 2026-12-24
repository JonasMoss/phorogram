module

public import FrequencyRule.Basic
public import SharpRisk.BlockLimit
public import SharpRisk.Window
import Mathlib.Algebra.Order.Chebyshev

/-! # Count errors of short intervals

For a density in H¹ and w ≥ 1/n the largest count error of the intervals within w of x has a
square integral over x of order w/n. This is step 5 of the plan. The unit interval is cut into
cells of length of order w and probability at most 1/2, and `window_pairs` is used on each cell. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ}

/-- D X x bounds the count errors of all intervals within w of x, for almost every sample X.
The square integral of D X is at most V X, and V has second moment at most C (w/n)². -/
structure WindowBound {n : ℕ} (f : ℝ → ℝ) (w C : ℝ) (V : (Fin n → ℝ) → ℝ)
    (D : (Fin n → ℝ) → ℝ → ℝ) : Prop where
  meas_V : Measurable V
  V_nonneg : ∀ X, 0 ≤ V X
  int : Integrable (fun X => V X ^ 2) (sampleLaw f n)
  mean : ∫ X, V X ^ 2 ∂sampleLaw f n ≤ C * (w/n)^2
  meas_D : Measurable (Function.uncurry D)
  D_nonneg : ∀ X x, 0 ≤ D X x
  memLp : ∀ X, MemLp (D X) 2 unitVol
  sq_le : ∀ X, ∫ x in (0:ℝ)..1, D X x ^ 2 ≤ V X
  slope_le : ∀ X, 2 * ∫ x in (0:ℝ)..1, |deriv f x| * D X x ≤ C * √(V X)
  near : ∀ᵐ X ∂sampleLaw f n, ∀ x l r, 0 ≤ l → l ≤ r → r ≤ 1 → |l - x| ≤ w → |r - x| ≤ w →
    |massErr (ext f) X l r| ≤ D X x

/-- The points within v of c. -/
def ball01 (c v : ℝ) : ℝ → ℝ := (Icc (c - v) (c + v)).indicator 1

theorem ball01_meas (c v : ℝ) : Measurable (ball01 c v) :=
  measurable_one.indicator measurableSet_Icc

theorem ball01_cases (c v x : ℝ) : ball01 c v x = 0 ∨ ball01 c v x = 1 := by
  unfold ball01; by_cases h : x ∈ Icc (c - v) (c + v) <;> simp [h]

theorem ball01_nonneg (c v x : ℝ) : 0 ≤ ball01 c v x := by
  rcases ball01_cases c v x with h | h <;> simp [h]

theorem ball01_int (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    IntervalIntegrable (ball01 c v) volume 0 1 ∧ ∫ x in (0:ℝ)..1, ball01 c v x ≤ 2*v := by
  have h1 : Integrable (ball01 c v) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  refine ⟨h1.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_le_integral h1 (ae_of_all _ (ball01_nonneg c v))).trans_eq ?_
  rw [ball01, integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- At most 2vN + 1 of the points j/N are within v of x. -/
theorem ball01_count {N : ℕ} (hN : 0 < N) {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    ∑ j ∈ Finset.range N, ball01 ((j:ℝ)/N) v x ≤ 2*v*N + 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h0 : ∑ j ∈ Finset.range N, ball01 ((j:ℝ)/N) v x =
      ((Finset.range N).filter fun j : ℕ => x ∈ Icc ((j:ℝ)/N - v) ((j:ℝ)/N + v)).card := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ball01, indicator_apply]
  rw [h0]
  rcases lt_or_ge ((x+v)*N) 0 with h | h
  · rw [Finset.filter_eq_empty_iff.mpr]
    · simp; positivity
    · intro j _ hj
      have h2 : (j:ℝ)/N ≤ x + v := by linarith [hj.1]
      rw [div_le_iff₀ hN'] at h2
      linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  · have hs : ((Finset.range N).filter fun j : ℕ => x ∈ Icc ((j:ℝ)/N - v) ((j:ℝ)/N + v)) ⊆
        Finset.Icc ⌈(x-v)*N⌉₊ ⌊(x+v)*N⌋₊ := by
      intro j hj
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hj
      have h3 : (j:ℝ)/N ≤ x + v := by linarith
      have h4 : x - v ≤ (j:ℝ)/N := by linarith
      rw [div_le_iff₀ hN'] at h3
      rw [le_div_iff₀ hN'] at h4
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h4, Nat.le_floor h3⟩
    have h1 := Finset.card_le_card hs
    rw [Nat.card_Icc] at h1
    have h2 : (((⌊(x+v)*N⌋₊ + 1 - ⌈(x-v)*N⌉₊ : ℕ)):ℝ) ≤ 2*v*N + 1 := by
      rcases le_total ⌈(x-v)*N⌉₊ (⌊(x+v)*N⌋₊ + 1) with h3 | h3
      · rw [Nat.cast_sub h3]; push_cast
        linarith [Nat.floor_le h, Nat.le_ceil ((x-v)*N)]
      · rw [Nat.sub_eq_zero_of_le h3]; push_cast; positivity
    exact (by exact_mod_cast h1 : _ ≤ (((⌊(x+v)*N⌋₊ + 1 - ⌈(x-v)*N⌉₊ : ℕ)):ℝ)).trans h2

/-- A sum over cells near x. -/
def cellSum (N : ℕ) (v : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, a j * ball01 ((j:ℝ)/N) v x

theorem cellSum_sq {N : ℕ} (hN : 0 < N) {v : ℝ} (hv : 0 ≤ v) (a : ℕ → ℝ) (x : ℝ) :
    cellSum N v a x ^ 2 ≤ (2*v*N+1) * ∑ j ∈ Finset.range N, a j ^ 2 * ball01 ((j:ℝ)/N) v x := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun j => a j * ball01 ((j:ℝ)/N) v x) (fun j => ball01 ((j:ℝ)/N) v x)
  have h2 (j : ℕ) : ball01 ((j:ℝ)/N) v x ^ 2 = ball01 ((j:ℝ)/N) v x := by
    rcases ball01_cases ((j:ℝ)/N) v x with h | h <;> simp [h]
  have h3 (j : ℕ) : a j * ball01 ((j:ℝ)/N) v x * ball01 ((j:ℝ)/N) v x =
      a j * ball01 ((j:ℝ)/N) v x := by rw [mul_assoc, ← pow_two, h2]
  simp only [h3, mul_pow, h2] at h1
  rw [mul_comm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (ball01_count hN hv x) ?_)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (ball01_nonneg _ _ _)

theorem cellSum_meas (N : ℕ) (v : ℝ) (a : ℕ → ℝ) : Measurable (cellSum N v a) :=
  Finset.measurable_sum _ fun _ _ => (ball01_meas _ _).const_mul _

theorem cellSum_memLp (N : ℕ) (v : ℝ) (a : ℕ → ℝ) : MemLp (cellSum N v a) 2 unitVol := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  refine MemLp.of_bound (cellSum_meas N v a).aestronglyMeasurable (∑ j ∈ Finset.range N, |a j|)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rcases ball01_cases ((j:ℝ)/N) v x with h | h <;> simp [h]

theorem memLp_sq_int {u : ℝ → ℝ} (h : MemLp u 2 unitVol) :
    IntervalIntegrable (fun x => u x ^ 2) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h.integrable_sq

theorem cellSum_int {N : ℕ} (hN : 0 < N) {v : ℝ} (hv : 0 ≤ v) (a : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, cellSum N v a x ^ 2 ≤
      (2*v*N+1) * (2*v) * ∑ j ∈ Finset.range N, a j ^ 2 := by
  have hi (j : ℕ) := (ball01_int ((j:ℝ)/N) hv).1.const_mul (a j ^ 2)
  refine (intervalIntegral.integral_mono_on zero_le_one (memLp_sq_int (cellSum_memLp N v a))
    ((IntervalIntegrable.sum (Finset.range N) fun j _ => hi j).const_mul (2*v*N+1))
    fun x _ => ?_).trans ?_
  · simpa only [Finset.sum_apply] using cellSum_sq hN hv a x
  · rw [intervalIntegral.integral_const_mul, mul_assoc (2*v*N+1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum fun j _ => hi j, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ball01_int _ hv).2 (sq_nonneg _)

/-- An interval near x is cut by the cells into intervals inside single cells near x. -/
theorem massErr_cells (f : ℝ → ℝ) (X : Fin n → ℝ) {N : ℕ} (hN : 0 < N) {w : ℝ} (a : ℕ → ℝ)
    (hw : 1/(N:ℝ) ≤ w) (ha : ∀ j < N, 0 ≤ a j ∧ ∀ l r, (j:ℝ)/N ≤ l → l ≤ r → r ≤ ((j:ℝ)+1)/N →
      |massErr f X l r| ≤ a j) {x l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hlx : |l - x| ≤ w) (hrx : |r - x| ≤ w) : |massErr f X l r| ≤ cellSum N (2*w) a x := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let z (j : ℕ) : ℝ := max l (min r ((j:ℝ)/N))
  have hz : Monotone z := fun i j h => max_le_max le_rfl (min_le_min le_rfl (by gcongr))
  have z0 : z 0 = l := by simp [z, hl, hl.trans hlr]
  have z1 : z N = r := by simp [z, div_self hN'.ne', hr, hlr]
  have hs := massErr_sum f X hz hN
  rw [z0, z1] at hs
  rw [← hs, ← Finset.range_eq_Ico, cellSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj := Finset.mem_range.mp hj
  obtain ⟨ha0, ha1⟩ := ha j hj
  have hstep : ((j+1:ℕ):ℝ)/N = (j:ℝ)/N + 1/N := by push_cast; ring
  have h0 : massErr f X (z j) (z j) = 0 := by
    have := massErr_add f X (le_refl (z j)) (le_refl (z j)); linarith
  have hzero (h : z (j+1) = z j) :
      |massErr f X (z j) (z (j+1))| ≤ a j * ball01 ((j:ℝ)/N) (2*w) x := by
    rw [h, h0, abs_zero]; exact mul_nonneg ha0 (ball01_nonneg _ _ _)
  have hp : 0 < 1/(N:ℝ) := by positivity
  rcases le_or_gt r ((j:ℝ)/N) with h1 | h1
  · refine hzero ?_
    simp only [z]; rw [min_eq_left h1, min_eq_left (by rw [hstep]; linarith)]
  rcases le_or_gt (((j+1:ℕ):ℝ)/N) l with h2 | h2
  · refine hzero ?_
    simp only [z]
    rw [max_eq_left ((min_le_right _ _).trans h2),
      max_eq_left ((min_le_right _ _).trans (by rw [hstep] at h2; linarith))]
  have h3 : ball01 ((j:ℝ)/N) (2*w) x = 1 := by
    rw [abs_le] at hlx hrx
    rw [hstep] at h2
    exact indicator_of_mem (show x ∈ Icc _ _ from ⟨by linarith, by linarith⟩) _
  rw [h3, mul_one]
  refine ha1 _ _ ?_ (hz (Nat.le_succ j)) ?_
  · exact le_max_of_le_right (le_min h1.le le_rfl)
  · exact max_le (h2.le.trans_eq (by push_cast; rfl))
      ((min_le_right _ _).trans_eq (by push_cast; rfl))

/-- Cauchy's inequality on [0,1]. -/
theorem unit_cauchy {u v : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol) :
    ∫ x in (0:ℝ)..1, |u x| * |v x| ≤
      √(∫ x in (0:ℝ)..1, u x ^ 2) * √(∫ x in (0:ℝ)..1, v x ^ 2) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := unitVol) (f := fun x => |u x|)
    (g := fun x => |v x|) (Real.HolderConjugate.two_two) (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ => abs_nonneg _) (by rw [h2]; exact hu.abs) (by rw [h2]; exact hv.abs)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  simpa only [intervalIntegral.integral_of_le zero_le_one, unitVol] using h

/-- The window bound for a density on the line. -/
theorem dens_window (hD : Dens f g) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ w : ℝ,
    1/(n:ℝ) ≤ w → w ≤ 1 → ∃ (V : (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ → ℝ),
      Measurable V ∧ (∀ X, 0 ≤ V X) ∧ Integrable (fun X => V X ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ X, V X ^ 2 ∂iidLaw (densLaw f) n) ≤ C * (w/n)^2 ∧
      Measurable (Function.uncurry D) ∧ (∀ X x, 0 ≤ D X x) ∧ (∀ X, MemLp (D X) 2 unitVol) ∧
      (∀ X, ∫ x in (0:ℝ)..1, D X x ^ 2 ≤ V X) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ x l r, 0 ≤ l → l ≤ r → r ≤ 1 → |l - x| ≤ w → |r - x| ≤ w →
        |massErr f X l r| ≤ D X x := by
  obtain ⟨M, hM1, hM⟩ := window_pairs
  obtain ⟨F₀, hF₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hD.cont.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_ge (max (2*F₀) 1)
  have hm1 : (1:ℝ) ≤ m := (le_max_right _ _).trans hm
  have hmF : F₀ ≤ m/2 := by linarith [(le_max_left (2*F₀) 1).trans hm]
  have hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ m/2 := fun x hx => (hF₀ ⟨x, hx, rfl⟩).trans hmF
  have hm0 : 0 < m := by exact_mod_cast zero_lt_one.trans_le hm1
  let c : ℝ := 8*m+1
  refine ⟨(4*c)^2*M*(3*m)^2, by positivity, fun n hn w hw hw1 => ?_⟩
  have := hD.prob
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hw0 : 0 < w := (by positivity : (0:ℝ) < 1/n).trans_le hw
  let N := ⌈1/w⌉₊ * m
  have hq0 : 0 < ⌈1/w⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hN : 0 < N := Nat.mul_pos hq0 hm0
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hq1 : 1/w ≤ ⌈1/w⌉₊ := Nat.le_ceil _
  have h1w : 1 ≤ 1/w := (one_le_div hw0).mpr hw1
  have hq2 : (⌈1/w⌉₊:ℝ) ≤ 2/w := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1/w by positivity)
    calc (⌈1/w⌉₊:ℝ) ≤ 1/w+1/w := by linarith
      _ = 2/w := by ring
  have hNc : (N:ℝ) = ⌈1/w⌉₊ * m := by simp [N]
  have hNw : 1/(N:ℝ) ≤ w := by
    rw [div_le_iff₀ hN', hNc]
    rw [div_le_iff₀ hw0] at hq1
    nlinarith
  have hNm : (m:ℝ) ≤ N := by
    rw [hNc]; exact le_mul_of_one_le_left (by positivity) (h1w.trans hq1)
  have hN2 : (N:ℝ)*w ≤ 2*m := by
    rw [le_div_iff₀ hw0] at hq2
    rw [hNc]; nlinarith
  have hNn : (N:ℝ) ≤ 2*m*n := by
    have h1 : 1 ≤ w*n := by rwa [div_le_iff₀ hn0] at hw
    nlinarith
  have hcell (j : ℕ) (hj : j < N) : 0 ≤ (j:ℝ)/N ∧ (j:ℝ)/N ≤ ((j:ℝ)+1)/N ∧ ((j:ℝ)+1)/N ≤ 1 :=
    ⟨by positivity, by gcongr; linarith, block_end_le hj⟩
  have hprob (j : ℕ) (hj : j < N) :
      prim f (((j:ℝ)+1)/N) - prim f ((j:ℝ)/N) ≤ m/2/N := by
    obtain ⟨c1, c2, c3⟩ := hcell j hj
    rw [prim_sub hD.cont]
    refine (intervalIntegral.integral_mono_on c2 (hD.cont.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx => hF x ⟨c1.trans hx.1, hx.2.trans c3⟩).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hex (j : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ (j < N →
      Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (m/2/N) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, (j:ℝ)/N ≤ l → l ≤ r → r ≤ ((j:ℝ)+1)/N →
        (n * massErr f X l r)^4 ≤ K X) := by
    by_cases hj : j < N
    · obtain ⟨c1, c2, c3⟩ := hcell j hj
      have hhalf : prim f (((j:ℝ)+1)/N) - prim f ((j:ℝ)/N) ≤ 1/2 := (hprob j hj).trans (by
        rw [div_div, div_le_div_iff₀ (by positivity) two_pos]; linarith)
      obtain ⟨K, k1, k2, k3, k4, k5⟩ := hM f g hD n hn _ _ c1 c2 c3 hhalf
      refine ⟨K, k1, k2, fun _ => ⟨k3, k4.trans ?_, k5⟩⟩
      have := sub_nonneg.mpr (hD.mono c2)
      have := hprob j hj
      gcongr
    · exact ⟨0, measurable_const, fun _ => le_rfl, fun h => absurd h hj⟩
  choose K hKm hK0 hK using hex
  let a (X : Fin n → ℝ) (j : ℕ) : ℝ := √√(K j X) / n
  have ham (j : ℕ) : Measurable fun X => a X j := (hKm j).sqrt.sqrt.div_const _
  have ha2 (X j) : a X j ^ 2 = √(K j X) / n^2 := by
    simp only [a]; rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  let S (X : Fin n → ℝ) : ℝ := ∑ j ∈ Finset.range N, a X j ^ 2
  have hSm : Measurable S := Finset.measurable_sum _ fun j _ => (ham j).pow_const 2
  have hS0 (X) : 0 ≤ S X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let R (X : Fin n → ℝ) : ℝ := (4*c*w)^2 * (N/n^4) * ∑ j ∈ Finset.range N, K j X
  have hRi : Integrable R (iidLaw (densLaw f) n) := (integrable_finsetSum _ fun j hj =>
    (hK j (Finset.mem_range.mp hj)).1).const_mul _
  have hle (X) : (4*c*w*S X)^2 ≤ R X := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun j => a X j ^ 2)
    have h2 (j : ℕ) : (a X j ^ 2)^2 = K j X / n^4 := by
      rw [ha2, div_pow, Real.sq_sqrt (hK0 j X)]; ring
    simp only [h2, Finset.card_range, ← Finset.sum_div] at h1
    calc _ = (4*c*w)^2 * S X ^ 2 := by ring
      _ ≤ (4*c*w)^2 * (N * ((∑ j ∈ Finset.range N, K j X)/n^4)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = R X := by simp only [R]; ring
  have hVi : Integrable (fun X => (4*c*w*S X)^2) (iidLaw (densLaw f) n) :=
    hRi.mono' ((hSm.const_mul _).pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X)
  refine ⟨fun X => 4*c*w*S X, fun X => cellSum N (2*w) (a X), hSm.const_mul _,
    fun X => mul_nonneg (by positivity) (hS0 X), hVi, ?_, ?_, ?_, fun X => cellSum_memLp _ _ _,
    fun X => ?_, ?_⟩
  · refine (integral_mono hVi hRi hle).trans ?_
    simp only [R]
    rw [integral_const_mul, integral_finsetSum _ fun j hj => (hK j (Finset.mem_range.mp hj)).1]
    have h1 : ∑ j ∈ Finset.range N, ∫ X, K j X ∂iidLaw (densLaw f) n ≤
        N * (M * (n * (m/2/N) + 1)^2) := by
      refine (Finset.sum_le_sum fun j hj => (hK j (Finset.mem_range.mp hj)).2.1).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (n:ℝ)*m/2 + N ≤ 3*m*n := by nlinarith
    calc _ ≤ (4*c*w)^2 * (N/n^4) * (N * (M * (n * (m/2/N) + 1)^2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4*c)^2*w^2*M/n^4 * ((n:ℝ)*m/2 + N)^2 := by field_simp
      _ ≤ (4*c)^2*w^2*M/n^4 * (3*m*n)^2 := by gcongr
      _ = _ := by field_simp
  · refine Finset.measurable_sum (Finset.range N) (f := fun j (p : (Fin n → ℝ) × ℝ) =>
      a p.1 j * ball01 ((j:ℝ)/N) (2*w) p.2) fun j _ => ?_
    exact ((ham j).comp measurable_fst).mul ((ball01_meas _ _).comp measurable_snd)
  · exact fun X x => Finset.sum_nonneg fun j _ =>
      mul_nonneg (by simp only [a]; positivity) (ball01_nonneg _ _ _)
  · refine (cellSum_int hN (by positivity : 0 ≤ 2*w) (a X)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hS0 X)
    have : 2*(2*w)*N+1 ≤ c := by simp only [c]; linarith
    calc _ ≤ c*(2*(2*w)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  · have h1 : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j, j < N → ∀ l r, (j:ℝ)/N ≤ l → l ≤ r →
        r ≤ ((j:ℝ)+1)/N → (n * massErr f X l r)^4 ≤ K j X := by
      refine ae_all_iff.mpr fun j => ?_
      by_cases hj : j < N
      · filter_upwards [(hK j hj).2.2] with X h _ using h
      · exact ae_of_all _ fun X h => absurd h hj
    filter_upwards [h1] with X hX x l r hl hlr hr hlx hrx
    refine massErr_cells f X hN (a X) hNw (fun j hj => ⟨by simp only [a]; positivity,
      fun l r h2 h3 h4 => ?_⟩) hl hlr hr hlx hrx
    simp only [a]
    rw [le_div_iff₀ hn0]
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    refine le_of_eq_of_le ?_ (hX j hj l r h2 h3 h4)
    rw [← pow_mul, mul_pow, mul_pow, (by decide : Even (2*2)).pow_abs, mul_comm]

theorem deriv_memLp (h : H1Density f) : MemLp (deriv f) 2 unitVol := by
  refine (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr ?_
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.sq

/-- **Window bound.** One constant serves all sample sizes and all lengths w in [1/n, 1]. -/
theorem exists_window (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ w : ℝ,
    1/(n:ℝ) ≤ w → w ≤ 1 → ∃ (V : (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ → ℝ),
      WindowBound f w C V D := by
  obtain ⟨C, hC, H⟩ := dens_window h.dens
  let G := 2 * √(∫ x in (0:ℝ)..1, deriv f x ^ 2)
  have hG : 0 ≤ G := by positivity
  refine ⟨C + G, by positivity, fun n hn w hw hw1 => ?_⟩
  obtain ⟨V, D, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H n hn w hw hw1
  rw [h.law_ext] at h3 h4 h9
  refine ⟨V, D, h1, h2, h3, h4.trans (by gcongr; linarith), h5, h6, h7, h8, fun X => ?_, h9⟩
  have k1 := unit_cauchy (deriv_memLp h) (h7 X)
  simp only [abs_of_nonneg (h6 X _)] at k1
  have k2 := Real.sqrt_le_sqrt (h8 X)
  calc _ ≤ 2 * (√(∫ x in (0:ℝ)..1, deriv f x ^ 2) * √(∫ x in (0:ℝ)..1, D X x ^ 2)) := by linarith
    _ ≤ 2 * (√(∫ x in (0:ℝ)..1, deriv f x ^ 2) * √(V X)) := by gcongr
    _ = G * √(V X) := by simp only [G]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end OracleCount.FrequencyRule
