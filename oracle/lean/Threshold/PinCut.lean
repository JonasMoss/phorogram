module

public import Threshold.PinClip
import Mathlib.Tactic

/-! # Cutting a partition at the block ends

On the regular event every partition B of [0,1] can be cut at the block ends. Each block gets two
short bins at its ends, and the rest of B is kept. The cost grows by o(n^{1/3}) and the number of
bins by at most three for each block. So the sum of the pinned values is at most the priced cost of
B plus a remainder that depends on n only. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount AlmostSure

variable {f g : ℝ → ℝ} {t a b v q : ℝ} {n K : ℕ} {B : Bins} {X : Fin n → ℝ} {E : Set ℝ} {z : ℕ → ℝ}

/-- **Step 6** for one block. The set E contains the points near the block ends. -/
theorem pin_cut_block (h : Dens f g) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q (draw n X))
    (hB : FreePartition B) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a + 4*v ≤ b) (hE : MeasurableSet E)
    (h1 : Icc a (a + 2*v) ⊆ E) (h2 : Icc (b - 2*v) b ⊆ E) :
    ∃ P, PartOn a b P ∧ P.card ≤ (B.filter fun e => a ≤ e.1 ∧ e.1 < b).card + 3 ∧
      ∑ e ∈ P, binCost f n (draw n X) e ≤ n * (∫ x in a..b, (histogram X B x - f x)^2) + 4*q +
        4*n*v^2 * ∫ x in a..b, E.indicator (fun x => g x ^ 2) x := by
  classical
  have hq := hR.nonneg hn (by linarith)
  obtain ⟨y, y1, y2, y3⟩ := exists_left hB hv ha (by linarith)
  obtain ⟨y', z1, z2, z3⟩ := exists_right hB hv (by linarith) hb
  have hyy : y ≤ y' := by linarith
  have hM := clip_part (PartOn.free.mpr hB) (a := y) (b := y') (by linarith) (by linarith)
  have hL := PartOn.single (show a < y by linarith)
  have hS := PartOn.single (show y' < b by linarith)
  have hLM := hL.union hM (by linarith) hyy
  refine ⟨{(a,y)} ∪ clipBins y y' B ∪ {(y',b)}, hLM.union hS (by linarith) (by linarith), ?_, ?_⟩
  · have h3 := clip_card (PartOn.free.mpr hB) (a := a) (b := b) (y := y) (y' := y') (by linarith)
      (by linarith)
    have h4 := Finset.card_union_le ({(a,y)} ∪ clipBins y y' B) {(y',b)}
    have h5 := Finset.card_union_le {(a,y)} (clipBins y y' B)
    rw [Finset.card_singleton] at h4 h5
    omega
  rw [Finset.sum_union (hLM.disjoint hS), Finset.sum_union (hL.disjoint hM), Finset.sum_singleton,
    Finset.sum_singleton]
  have c1 := pin_short_cost h hn hv hR ha (b := y) (by linarith) (by linarith) (by linarith)
  have c2 := pin_short_cost h hn hv hR (a := y') (by linarith) hb (by linarith) (by linarith)
  have c3 := clip_cost h.cont hn hv hq hR hB (by linarith) hyy (by linarith)
    (fun e he h3 h4 => (y3 e he h3 h4).2) (fun e he h3 h4 => (z3 e he h3 h4).2)
    fun e he h3 h4 => by
      linarith [(y3 e he h3 (hyy.trans_lt h4)).1, (z3 e he (h3.trans_le hyy) h4).1]
  -- the loss on the three pieces
  have i1 := loss_int h.cont hB X ha (b := y) (by linarith) (by linarith)
  have i2 := loss_int h.cont hB X (a := y) (by linarith) hyy (by linarith)
  have i3 := loss_int h.cont hB X (a := y') (by linarith) (by linarith) hb
  have l1 : 0 ≤ ∫ x in a..y, (histogram X B x - f x)^2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  have l3 : 0 ≤ ∫ x in y'..b, (histogram X B x - f x)^2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  have l4 : (∫ x in y..y', (histogram X B x - f x)^2) ≤
      ∫ x in a..b, (histogram X B x - f x)^2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    linarith
  have l5 := mul_le_mul_of_nonneg_left l4 (n.cast_nonneg (α := ℝ))
  -- the energy near the ends
  have j (u w : ℝ) : IntervalIntegrable (E.indicator fun x => g x ^ 2) volume u w := by
    rw [intervalIntegrable_iff]
    exact ((intervalIntegrable_iff.mp (h.sq u w)).indicator hE)
  have e0 (x : ℝ) : 0 ≤ E.indicator (fun x => g x ^ 2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) x
  have e1 : (∫ x in a..y, g x ^ 2) = ∫ x in a..y, E.indicator (fun x => g x ^ 2) x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    exact (indicator_of_mem (h1 ⟨hx.1, hx.2.trans y2⟩) fun x => g x ^ 2).symm
  have e2 : (∫ x in y'..b, g x ^ 2) = ∫ x in y'..b, E.indicator (fun x => g x ^ 2) x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    exact (indicator_of_mem (h2 ⟨z1.trans hx.1, hx.2⟩) fun x => g x ^ 2).symm
  have e3 : 0 ≤ ∫ x in y..y', E.indicator (fun x => g x ^ 2) x :=
    intervalIntegral.integral_nonneg_of_forall hyy e0
  have e4 : (∫ x in a..y, g x ^ 2) + (∫ x in y'..b, g x ^ 2) ≤
      ∫ x in a..b, E.indicator (fun x => g x ^ 2) x := by
    rw [e1, e2,
      ← intervalIntegral.integral_add_adjacent_intervals ((j a y).trans (j y y')) (j y' b),
      ← intervalIntegral.integral_add_adjacent_intervals (j a y) (j y y')]
    linarith
  have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 4*n*v^2)
  rw [mul_add] at e5
  linarith

/-! ### All blocks -/

/-- The points within v of a block end, with 0 and 1. -/
def allEdges (K : ℕ) (z : ℕ → ℝ) (v : ℝ) : Set ℝ :=
  ⋃ J ∈ Finset.range (K+1), Icc (z J - v) (z J + v)

theorem allEdges_measurable (K : ℕ) (z : ℕ → ℝ) (v : ℝ) : MeasurableSet (allEdges K z v) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

/-- Each bin begins in one block. -/
theorem sum_starts (hz : Monotone z) (K : ℕ) (B : Bins) :
    ∑ J ∈ Finset.range K, (B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card ≤ B.card := by
  classical
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun J _ => Finset.filter_subset _ _)
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp he').2
    rcases lt_or_gt_of_ne hij with h3 | h3
    · exact (h1.2.trans_le (hz h3)).not_ge h2.1
    · exact (h2.2.trans_le (hz h3)).not_ge h1.1

/-- **Step 6** for fixed n and every partition. -/
theorem pin_cut_sum (h : Dens f g) (ht : 0 ≤ t) (hn : 0 < n) (hz : IsBlocks K z (4*v))
    (hm : Monotone z) (hv : 0 < v) (hR : RegAt f n v q (draw n X)) (hB : FreePartition B) :
    ∑ J ∈ Finset.range K, pinVal f n t (z J) (z (J+1)) (draw n X) ≤
      n * histLoss f X B + t * B.card + (4*K*q + 3*K*t +
        4*n*v^2 * ∫ x in Ioc 0 1 ∩ allEdges K z (2*v), g x ^ 2) := by
  set E := allEdges K z (2*v) with hEdef
  have hE : MeasurableSet E := allEdges_measurable K z (2*v)
  have hv4 : 0 < 4*v := by linarith
  have hin {J : ℕ} (hJ : J ≤ K) : Icc (z J - 2*v) (z J + 2*v) ⊆ E :=
    subset_biUnion_of_mem (u := fun J => Icc (z J - 2*v) (z J + 2*v))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hJ)))
  have h1 : ∀ J ∈ Finset.range K, pinVal f n t (z J) (z (J+1)) (draw n X) ≤
      n * (∫ x in z J..z (J+1), (histogram X B x - f x)^2) +
        4*n*v^2 * (∫ x in z J..z (J+1), E.indicator (fun x => g x ^ 2) x) +
        t * (B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card + (4*q + 3*t) := by
    intro J hJ
    have hJ := Finset.mem_range.mp hJ
    obtain ⟨P, p1, p2, p3⟩ := pin_cut_block h hn hv hR hB (hz.mem hv4 hJ.le).1 (hz.mem hv4 hJ).2
      (hz.gap J hJ) hE ((Icc_subset_Icc_left (by linarith)).trans (hin hJ.le))
      ((Icc_subset_Icc_right (by linarith)).trans (hin hJ))
    refine (pinVal_le f n ht _ p1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have p4 : (P.card : ℝ) ≤ (B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card + 3 := by
      exact_mod_cast p2
    linarith [mul_le_mul_of_nonneg_right p4 ht]
  refine (Finset.sum_le_sum h1).trans ?_
  have hsub {J : ℕ} (hJ : J < K) : z J ≤ z (J+1) := hm J.le_succ
  have s1 : ∑ J ∈ Finset.range K, ∫ x in z J..z (J+1), (histogram X B x - f x)^2 =
      histLoss f X B := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun J hJ => loss_int h.cont hB X
      (hz.mem hv4 (Nat.le_of_lt hJ)).1 (hsub hJ) (hz.mem hv4 hJ).2, hz.zero, hz.one, histLoss]
  have s2 : ∑ J ∈ Finset.range K, ∫ x in z J..z (J+1), E.indicator (fun x => g x ^ 2) x =
      ∫ x in Ioc 0 1 ∩ E, g x ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun J _ => by
      rw [intervalIntegrable_iff]
      exact ((intervalIntegrable_iff.mp (h.sq _ _)).indicator hE), hz.zero, hz.one,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hE]
  have s3 : (∑ J ∈ Finset.range K, ((B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card : ℝ)) ≤
      B.card := by exact_mod_cast sum_starts hm K B
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, s1, s2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left s3 ht]

/-! ### The remainder -/

/-- The energy near the block ends tends to zero. -/
theorem allEdges_tendsto (h : Dens f g) : Tendsto (fun n : ℕ => ∫ x in Ioc 0 1 ∩
    allEdges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2) atTop (𝓝 0) := by
  have h1 := ((blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).add
    (pow_tendsto_zero (a := -(1/3)) (by norm_num))).const_mul 4
  rw [add_zero, mul_zero] at h1
  have hvol (n : ℕ) : volume (allEdges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ))) ≤
      ENNReal.ofReal (4 * ((blockNum n : ℝ) * (n:ℝ)^(-(1/3):ℝ) + (n:ℝ)^(-(1/3):ℝ))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (4 * (n:ℝ)^(-(1/3):ℝ))) fun J _ => ?_).trans ?_)
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        Finset.card_range]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast; ring
  have h3 : Tendsto (fun n : ℕ => (volume.restrict (Ioc (0:ℝ) 1))
      (allEdges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal h1) (fun _ => zero_le) fun n =>
      (Measure.restrict_apply_le _ _).trans (hvol n)
  refine ((sq_integrableOn h).tendsto_setIntegral_nhds_zero h3).congr fun n => ?_
  rw [Measure.restrict_restrict (allEdges_measurable _ _ _), inter_comm]

/-- **Step 6.** On the regular event the sum of the pinned values is at most the priced cost of
every partition plus a remainder o(n^{1/3}), which depends on n only. -/
theorem pin_cut (h : H1Density f) (ht : 0 ≤ t) : ∃ r : ℕ → ℝ,
    Tendsto (fun n : ℕ => r n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, RegSample f n (draw n X) → ∀ B : Bins, FreePartition B →
      ∑ J ∈ Finset.range (blockNum n), pinBlock f t n J (draw n X) ≤
        n * histLoss f X B + t * B.card + r n := by
  have hD := h.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let I (n : ℕ) := ∫ x in Ioc 0 1 ∩ allEdges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2
  refine ⟨fun n => 4 * blockNum n * (n:ℝ)^(1/75:ℝ) + 3 * blockNum n * t +
    4 * (n:ℝ)^(1/3:ℝ) * I n, ?_, ?_⟩
  · have h1 := (((blockNum_mul_tendsto (a := 1/75-1/3) (by norm_num)).const_mul 4).add
      ((blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).const_mul (3*t))).add
      ((allEdges_tendsto hD).const_mul 4)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    change 4 * (blockNum n * (n:ℝ)^(1/75-1/3:ℝ)) + 3 * t * (blockNum n * (n:ℝ)^(-(1/3):ℝ)) +
      4 * I n = _
    generalize I n = i
    rw [Real.rpow_sub hn', Real.rpow_neg hn'.le]
    field_simp
  filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn X hR B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < (n:ℝ)^(-(1/3):ℝ) := by positivity
  have h1 := pin_cut_sum hD ht hn hz (ends_mono n) hv (RegAt.ext hv.le hR) hB
  rwa [histLoss_ext, mul_assoc 4 (n:ℝ), mul_sq_third hn] at h1

end OracleCount.Threshold
