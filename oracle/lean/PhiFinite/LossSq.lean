module

public import PhiFinite.LossDom
public import PhiFinite.LossSums
public import PriceLimit.Walk
import Mathlib.Tactic

/-! # The second moment of the loss

(4.4) of `oracle/notes/phi-law-finite.md`. If the loss is positive, the maximum is at a time without
the right parity, so the time before it and the time after it are coarse. The loss is at most the
step into the maximum (`loss_into`), and at most the step out of it (`loss_out`). For a drift μ ≤ 0
take the step into it. The path before the maximum, seen backwards, stays on one side, and so does
the path after it. The two probabilities and the density of the drift are summed over the place of
the maximum (`into_free`). A bridge is cut into halves, which are walks with drift up to a factor 2
(`loss_sq`). The tail bound follows from the second moment (`loss_tail`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

open scoped Classical in
/-- The square of the step k, if the maximum of the first n sums is after it. -/
def intoAt (n k : ℕ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  if ∀ i ≤ n, psum s i ≤ psum s (k+1) then ENNReal.ofReal ((s k)^2) else 0

/-- The square of the first step and of the step into the maximum. -/
def intoSum (n : ℕ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((s 0)^2) + ∑ k ∈ Finset.range n, intoAt n k s

/-- The steps seen backwards from the time n, with the other sign. -/
def turn (n : ℕ) (s : ℕ → ℝ) (l : ℕ) : ℝ := -s (SharpCount.Mesh.refl n l)

theorem turn_psum (s : ℕ → ℝ) {n i : ℕ} (h : i ≤ n) :
    psum (turn n s) i = psum s (n-i) - psum s n := by
  have h1 := drift_back 0 s h
  simp only [drift, zero_mul, zero_add] at h1
  rw [show turn n s = fun l => -(fun l => s (SharpCount.Mesh.refl n l)) l from rfl, psum_neg]
  linarith

theorem setOf_max_measurable (n k : ℕ) :
    MeasurableSet {s : ℕ → ℝ | ∀ i ≤ n, psum s i ≤ psum s k} := by
  have e : {s : ℕ → ℝ | ∀ i ≤ n, psum s i ≤ psum s k} =
      ⋂ i ∈ Finset.range (n+1), {s | psum s i ≤ psum s k} := by
    ext s; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [e]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_le (MeshExcess.psum_measurable _) (MeshExcess.psum_measurable _)

theorem intoAt_measurable (n k : ℕ) : Measurable (intoAt n k) := by
  classical
  unfold intoAt
  exact Measurable.ite (setOf_max_measurable n (k+1)) (by fun_prop) measurable_const

theorem intoSum_measurable (n : ℕ) : Measurable (intoSum n) := by
  unfold intoSum
  exact (by fun_prop : Measurable fun s : ℕ → ℝ => ENNReal.ofReal ((s 0)^2)).add
    (Finset.measurable_fun_sum _ fun k _ => intoAt_measurable n k)

theorem intoSum_upto {n : ℕ} (hn : 1 ≤ n) : Upto n (intoSum n) := by
  intro s s' h
  unfold intoSum
  rw [h 0 hn]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h1 : (∀ i ≤ n, psum s i ≤ psum s (k+1)) ↔ ∀ i ≤ n, psum s' i ≤ psum s' (k+1) := by
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [psum_congr h hi, psum_congr h (show k+1 ≤ n from hk')]
  simp only [intoAt, h1, h k hk']

/-- **The loss is at most the step into the maximum.** -/
theorem loss_into {n r : ℕ} (hn : 1 ≤ n) (hr : r < 2) (m : ℝ) (s : ℕ → ℝ) :
    ENNReal.ofReal ((loss r m s n)^2) ≤ intoSum n s := by
  have h0 := loss_nonneg r m s n
  by_cases h : 0 < loss r m s n
  swap
  · rw [le_antisymm (not_lt.mp h) h0]; simp
  rcases top_cases m s n with h1 | ⟨j, hj, h1⟩
  · rw [loss, h1] at h; linarith [floor_le_topPar r m s n]
  · have hjr : j % 2 ≠ r := fun h2 => by
      rw [loss, h1] at h; linarith [le_topPar (m := m) (s := s) hj h2]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h2 := le_topPar (m := m) (s := s) hn (show 1 % 2 = r by omega)
      have h3 : loss r m s n ≤ -s 0 := by
        rw [loss, h1, MeshExcess.psum_zero]
        have : psum s 1 = s 0 := by simp [MeshExcess.psum]
        linarith
      refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
      nlinarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j from hj0)
      have h2 := le_topPar (m := m) (s := s) (show k ≤ n by omega) (show k % 2 = r by omega)
      have h3 : loss r m s n ≤ s k := by
        rw [loss, h1, psum_succ]; linarith
      have h4 : intoAt n k s = ENNReal.ofReal ((s k)^2) :=
        ite_eq_left fun i hi => (le_top (m := m) hi).trans_eq h1
      have h5 : intoAt n k s ≤ ∑ k ∈ Finset.range n, intoAt n k s :=
        Finset.single_le_sum (f := fun k => intoAt n k s) (fun _ _ => bot_le)
          (Finset.mem_range.mpr (by omega))
      refine le_trans ?_ (h5.trans le_add_self)
      rw [h4]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The loss seen backwards. -/
theorem loss_turn {n r : ℕ} (hr : r < 2) (m : ℝ) (s : ℕ → ℝ) :
    loss r m s n ≤ loss ((n+r)%2) (m - psum s n) (turn n s) n := by
  have h1 : top m s n ≤ psum s n + top (m - psum s n) (turn n s) n := by
    refine top_le_iff.mpr ⟨by linarith [floor_le_top (m - psum s n) (turn n s) n], fun j hj => ?_⟩
    have := le_top (m := m - psum s n) (s := turn n s) (n := n) (j := n-j) (by omega)
    rw [turn_psum s (by omega), show n-(n-j) = j by omega] at this
    linarith
  have h2 : topPar ((n+r)%2) (m - psum s n) (turn n s) n ≤ topPar r m s n - psum s n := by
    refine topPar_le_iff.mpr ⟨by linarith [floor_le_topPar r m s n], fun j hj hj2 => ?_⟩
    rw [turn_psum s hj]
    linarith [le_topPar (m := m) (s := s) (show n-j ≤ n by omega) (show (n-j)%2 = r by omega)]
  rw [loss, loss]; linarith

/-- The loss is at most the step out of the maximum. -/
theorem loss_out {n r : ℕ} (hn : 1 ≤ n) (hr : r < 2) (m : ℝ) (s : ℕ → ℝ) :
    ENNReal.ofReal ((loss r m s n)^2) ≤ intoSum n (turn n s) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (loss_into hn (Nat.mod_lt (n+r) two_pos) (m - psum s n) (turn n s))
  exact pow_le_pow_left₀ (loss_nonneg _ _ _ _) (loss_turn hr m s) 2

/-! ### The step into the maximum for the walk with drift -/

open scoped Classical in
/-- The square of the first step on the paths that stay above the start. -/
def firstSq (j : ℕ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  if ∀ i ≤ j, 0 ≤ psum s i then ENNReal.ofReal ((s 0)^2) else 0

theorem firstSq_measurable (j : ℕ) : Measurable (firstSq j) := by
  classical
  have e : {s : ℕ → ℝ | ∀ i ≤ j, 0 ≤ psum s i} =
      ⋂ i ∈ Finset.range (j+1), {s | 0 ≤ psum s i} := by
    ext s; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  have h : MeasurableSet {s : ℕ → ℝ | ∀ i ≤ j, 0 ≤ psum s i} := by
    rw [e]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le measurable_const (MeshExcess.psum_measurable _)
  unfold firstSq
  exact Measurable.ite h (by fun_prop) measurable_const

theorem glue_mean {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) (p : ℕ) : ∫⁻ g, F g ∂gaussLaw =
    ∫⁻ g, ∫⁻ h, F (PriceLimit.glue p (g, h)) ∂gaussLaw ∂gaussLaw := by
  rw [← (PriceLimit.glue_law p).lintegral_comp hF]
  exact lintegral_prod _ (hF.comp (PriceLimit.glue_measurable p)).aemeasurable

theorem glue_low (p : ℕ) (g h : ℕ → ℝ) {i : ℕ} (hi : i ≤ p) :
    psum (PriceLimit.glue p (g, h)) i = psum g i :=
  psum_congr (n := p) (fun _ hl => PriceLimit.glue_left hl g h) hi

theorem glue_high (p : ℕ) (g h : ℕ → ℝ) (i : ℕ) :
    psum (PriceLimit.glue p (g, h)) (p+i) = psum g p + psum h i := by
  rw [psum_add, glue_low p g h le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (ite_eq_right (by simp)).trans ?_
  simp

theorem cube_mean : ∃ C : ℝ, 1 ≤ C ∧
    ∫⁻ g, ENNReal.ofReal ((g 0)^2*(1 + |g 0|)) ∂gaussLaw ≤ ENNReal.ofReal C := by
  have h1 := SharpCount.Mesh.sum_fourth_integrable {0}
  have h2 := gaussLaw_sum_sq_integrable {0}
  simp only [Finset.sum_singleton] at h1 h2
  have h3 : Integrable (fun g : ℕ → ℝ => 2*(g 0)^2 + (g 0)^4) gaussLaw := (h2.const_mul 2).add h1
  refine ⟨max 1 (∫ g, (2*(g 0)^2 + (g 0)^4) ∂gaussLaw), le_max_left _ _, ?_⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun g => by positivity)]
  refine lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_
  have h4 : |g 0| ≤ 1 + (g 0)^2 := by
    rw [← sq_abs]; nlinarith [sq_nonneg (|g 0| - 1), abs_nonneg (g 0)]
  nlinarith [sq_nonneg (g 0)]

theorem firstSq_mean : ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ,
    ∫⁻ g, firstSq (k+1) g ∂gaussLaw ≤ ENNReal.ofReal (K/√((k:ℝ)+1)) := by
  obtain ⟨K, hK, h⟩ := stay_any
  obtain ⟨C, hC, hc⟩ := cube_mean
  refine ⟨K*C, one_le_mul_of_one_le_of_one_le hK hC, fun k => ?_⟩
  have hk : 0 < √((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have key (g : ℕ → ℝ) : ∫⁻ h, firstSq (k+1) (PriceLimit.glue 1 (g, h)) ∂gaussLaw ≤
      ENNReal.ofReal (K/√((k:ℝ)+1)) * ENNReal.ofReal ((g 0)^2*(1 + |g 0|)) := by
    have h1 (h' : ℕ → ℝ) : firstSq (k+1) (PriceLimit.glue 1 (g, h')) ≤
        ENNReal.ofReal ((g 0)^2) * (Up 0 |g 0| k).indicator 1 h' := by
      have e0 : PriceLimit.glue 1 (g, h') 0 = g 0 := PriceLimit.glue_left one_pos g h'
      have e1 : psum g 1 = g 0 := by simp [MeshExcess.psum]
      unfold firstSq
      split_ifs with h2
      · have h3 : h' ∈ Up 0 |g 0| k := mem_Up.mpr fun j _ hj => by
          have h4 := h2 (1+j) (by omega)
          rw [glue_high, e1] at h4
          simp only [drift, zero_mul, zero_add]
          linarith [le_abs_self (g 0)]
        rw [indicator_of_mem h3, e0]; simp
      · exact bot_le
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (Up_meas _ _ _)),
      lintegral_indicator_one (Up_meas _ _ _), ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := h k 0 |g 0| (abs_nonneg _)
    rw [abs_zero, zero_add] at h2
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)
  rw [glue_mean (firstSq_measurable _) 1]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right hc _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem intoAt_upto (k : ℕ) : Upto (k+1) (intoAt (k+1) k) := by
  intro s s' h
  have h1 : (∀ i ≤ k+1, psum s i ≤ psum s (k+1)) ↔ ∀ i ≤ k+1, psum s' i ≤ psum s' (k+1) := by
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [psum_congr h hi, psum_congr h le_rfl]
  simp only [intoAt, h1, h k k.lt_succ_self]

/-- The step into the last time, if it is the maximum, seen backwards. -/
theorem intoAt_mean (k : ℕ) :
    ∫⁻ g, intoAt (k+1) k g ∂gaussLaw = ∫⁻ g, firstSq (k+1) g ∂gaussLaw := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (SharpCount.Mesh.refl (k+1) l) := by fun_prop
  conv_rhs => rw [← SharpCount.Mesh.gaussLaw_comp (SharpCount.Mesh.refl_injective (k+1)),
    lintegral_map (firstSq_measurable _) hm]
  refine lintegral_congr fun g => ?_
  have e (i : ℕ) (hi : i ≤ k+1) : psum (fun l => g (SharpCount.Mesh.refl (k+1) l)) i =
      psum g (k+1) - psum g (k+1-i) := by
    have h1 := drift_back 0 g hi
    simp only [drift, zero_mul, zero_add] at h1
    exact h1.symm
  have h1 : (∀ i ≤ k+1, psum g i ≤ psum g (k+1)) ↔
      ∀ i ≤ k+1, 0 ≤ psum (fun l => g (SharpCount.Mesh.refl (k+1) l)) i := by
    constructor
    · intro h i hi
      rw [e i hi]; linarith [h (k+1-i) (by omega)]
    · intro h i hi
      have h2 := h (k+1-i) (by omega)
      rw [e _ (by omega), show k+1-(k+1-i) = i by omega] at h2
      linarith
  have h2 : SharpCount.Mesh.refl (k+1) 0 = k := by simp [SharpCount.Mesh.refl]
  simp only [intoAt, firstSq, h1, h2]

/-- The mean for one place of the maximum. -/
theorem into_place : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n k : ℕ) (μ : ℝ), k < n → μ ≤ 0 →
    ∫⁻ g, intoAt n k (fun l => μ + g l) ∂gaussLaw ≤
      ENNReal.ofReal (K*(Real.exp (-(μ^2*((k:ℝ)+1)/2))/√((k:ℝ)+1) *
        (|μ| + 1/√(((n-1-k : ℕ):ℝ)+1)))) := by
  obtain ⟨K₁, hK₁, h1⟩ := firstSq_mean
  obtain ⟨K₂, hK₂, h2⟩ := stay_any
  refine ⟨K₁*K₂, one_le_mul_of_one_le_of_one_le hK₁ hK₂, fun n k μ hk hμ => ?_⟩
  let J := n-1-k
  let B : Set (ℕ → ℝ) := {h | (fun l => -h l) ∈ Up (-μ) 0 J}
  have hB : MeasurableSet B := (Up_meas (-μ) 0 J).preimage (by fun_prop)
  have hBp : gaussLaw B ≤ ENNReal.ofReal (K₂*(|μ| + 1/√((J:ℝ)+1))) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := h2 J (-μ) 0 le_rfl
    rw [abs_neg, add_zero, mul_one] at h3
    exact (SharpCount.Mesh.neg_prob (Up_meas (-μ) 0 J)).trans_le h3
  have hP := (intoAt_measurable (k+1) k).comp (free_measurable μ)
  have key (g h : ℕ → ℝ) : intoAt n k (fun l => μ + PriceLimit.glue (k+1) (g, h) l) ≤
      intoAt (k+1) k (fun l => μ + g l) * B.indicator 1 h := by
    have e (s : ℕ → ℝ) : psum (fun l => μ + s l) = drift μ s := funext (psum_drift μ s)
    have e1 (i : ℕ) (hi : i ≤ k+1) :
        drift μ (PriceLimit.glue (k+1) (g, h)) i = drift μ g i := by
      rw [drift, drift, glue_low _ _ _ hi]
    unfold intoAt
    split_ifs with h3 h4 h4
    · have h5 : h ∈ B := mem_Up.mpr fun i _ hi => by
        have h6 := h3 (k+1+i) (by omega)
        rw [e, e1 _ le_rfl, drift, glue_high] at h6
        rw [drift_neg]
        simp only [drift] at h6 ⊢
        push_cast at h6 ⊢
        linarith
      have h7 : PriceLimit.glue (k+1) (g, h) k = g k := PriceLimit.glue_left k.lt_succ_self g h
      dsimp only
      rw [indicator_of_mem h5, h7]; simp
    · refine absurd (fun i hi => ?_) h4
      have := h3 i (by omega)
      rwa [e, e1 _ hi, e1 _ le_rfl, ← e] at this
    · exact bot_le
    · exact bot_le
  have h3 : ∫⁻ g, intoAt (k+1) k (fun l => μ + g l) ∂gaussLaw ≤
      ENNReal.ofReal (Real.exp (-(μ^2*((k:ℝ)+1)/2)) * (K₁/√((k:ℝ)+1))) := by
    have h4 := drift_dom (intoAt_measurable (k+1) k) (intoAt_upto k) k.succ_pos (fun s hs => by
      refine ite_eq_right fun h => ?_
      have := h 0 (by omega)
      rw [MeshExcess.psum_zero] at this; linarith) hμ
    refine h4.trans ?_
    rw [intoAt_mean, ENNReal.ofReal_mul (Real.exp_pos _).le]
    push_cast
    exact mul_le_mul_right (h1 k) _
  refine (glue_mean ((intoAt_measurable n k).comp (free_measurable μ)) (k+1)).trans_le ?_
  refine (lintegral_mono fun g => lintegral_mono fun h => key g h).trans ?_
  have h4 (g : ℕ → ℝ) : ∫⁻ h, intoAt (k+1) k (fun l => μ + g l) * B.indicator 1 h ∂gaussLaw =
      intoAt (k+1) k (fun l => μ + g l) * gaussLaw B := by
    rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
  simp only [h4]
  refine (lintegral_mul_const _ hP).trans_le ?_
  refine (mul_le_mul' h3 hBp).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The mean over all places of the maximum, for a drift μ ≤ 0. -/
theorem into_free : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (μ : ℝ), μ ≤ 0 →
    ∫⁻ g, intoSum n (fun l => μ + g l) ∂gaussLaw ≤ ENNReal.ofReal (K*(1+μ^2)) := by
  obtain ⟨K, hK, h⟩ := into_place
  refine ⟨1 + 12*K, by linarith, fun n μ hμ => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  have h1 : ∫⁻ g : ℕ → ℝ, ENNReal.ofReal ((μ + g 0)^2) ∂gaussLaw ≤ ENNReal.ofReal (1+μ^2) := by
    have h2 := gaussLaw_sum_sq_integrable {0}
    have h3 := gaussLaw_sum_sq {0}
    have h4 : Integrable (fun g : ℕ → ℝ => g 0) gaussLaw := by
      simpa [MeshExcess.psum] using psum_integrable 1
    have h5 : ∫ g : ℕ → ℝ, g 0 ∂gaussLaw = 0 := by simpa [setSum] using setSum_mean {0}
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h2 h3
    have h6 : Integrable (fun g : ℕ → ℝ => μ^2 + 2*μ*g 0) gaussLaw :=
      (integrable_const _).add (h4.const_mul _)
    have e (g : ℕ → ℝ) : (μ + g 0)^2 = μ^2 + 2*μ*g 0 + (g 0)^2 := by ring
    have h7 : Integrable (fun g : ℕ → ℝ => (μ + g 0)^2) gaussLaw :=
      (h6.add h2).congr (ae_of_all _ fun g => (e g).symm)
    have h8 : ∫ g : ℕ → ℝ, (μ + g 0)^2 ∂gaussLaw = 1 + μ^2 := by
      simp only [e]
      rw [integral_add h6 h2, integral_add (integrable_const _) (h4.const_mul _),
        integral_const_mul, h5, h3]
      simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
      rw [add_comm]
    rw [← ofReal_integral_eq_lintegral_ofReal h7 (ae_of_all _ fun g => sq_nonneg _), h8]
  have h2 : ∑ k ∈ Finset.range n, ∫⁻ g, intoAt n k (fun l => μ + g l) ∂gaussLaw ≤
      ENNReal.ofReal (12*K) := by
    refine (Finset.sum_le_sum fun k hk => h n k μ (Finset.mem_range.mp hk) hμ).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← Finset.mul_sum, mul_comm 12 K]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0)
    have h3 : ∀ k ∈ Finset.range n, Real.exp (-(μ^2*((k:ℝ)+1)/2))/√((k:ℝ)+1) *
        (|μ| + 1/√(((n-1-k : ℕ):ℝ)+1)) ≤
        Real.exp (-(μ^2*((k:ℝ)+1)/2))/√((k:ℝ)+1) * |μ| +
          1/√((k:ℝ)+1) * (1/√(((n-1-k : ℕ):ℝ)+1)) := fun k _ => by
      rw [mul_add]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) (Real.sqrt_nonneg _)
      have : 0 ≤ μ^2*((k:ℝ)+1)/2 := by positivity
      linarith
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [sum_two n, sum_drift n μ]
  have m1 : Measurable fun g : ℕ → ℝ => ENNReal.ofReal ((μ + g 0)^2) := by fun_prop
  unfold intoSum
  have m2 (k : ℕ) : Measurable fun g : ℕ → ℝ => intoAt n k fun l => μ + g l :=
    (intoAt_measurable n k).comp (free_measurable μ)
  rw [lintegral_add_left m1, lintegral_finsetSum _ fun k _ => m2 k]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg μ, mul_nonneg hK0 (sq_nonneg μ)]

/-! ### Bridges -/

open scoped Classical in
/-- The step into the maximum for a drift μ ≤ 0, and the step out of it for μ > 0. -/
def sideSum (μ : ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  if μ ≤ 0 then intoSum n s else intoSum n (turn n s)

theorem turn_measurable (n : ℕ) : Measurable (turn n) := by unfold turn; fun_prop

theorem sideSum_measurable (μ : ℝ) (n : ℕ) : Measurable (sideSum μ n) := by
  unfold sideSum
  split_ifs
  · exact intoSum_measurable n
  · exact (intoSum_measurable n).comp (turn_measurable n)

theorem sideSum_upto (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) : Upto n (sideSum μ n) := by
  intro s s' h
  unfold sideSum
  split_ifs
  · exact intoSum_upto hn s s' h
  · refine intoSum_upto hn _ _ fun l hl => ?_
    simp only [turn]
    rw [h _ (by rw [SharpCount.Mesh.refl, ite_eq_left hl]; omega)]

theorem loss_side {n r : ℕ} (hn : 1 ≤ n) (hr : r < 2) (μ m : ℝ) (s : ℕ → ℝ) :
    ENNReal.ofReal ((loss r m s n)^2) ≤ sideSum μ n s := by
  unfold sideSum
  split_ifs
  · exact loss_into hn hr m s
  · exact loss_out hn hr m s

theorem sideSum_free : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (μ : ℝ),
    ∫⁻ g, sideSum μ n (fun l => μ + g l) ∂gaussLaw ≤ ENNReal.ofReal (K*(1+μ^2)) := by
  obtain ⟨K, hK, h⟩ := into_free
  refine ⟨K, hK, fun n μ => ?_⟩
  unfold sideSum
  split_ifs with hμ
  · exact h n μ hμ
  · have hm : Measurable (turn n) := turn_measurable n
    have h1 : gaussLaw.map (turn n) = gaussLaw := by
      have e : turn n = (fun (g : ℕ → ℝ) l => -g l) ∘
          fun (g : ℕ → ℝ) l => g (SharpCount.Mesh.refl n l) := rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
        SharpCount.Mesh.gaussLaw_comp (SharpCount.Mesh.refl_injective n)]
      have h2 := SharpCount.Mesh.sign_law fun _ => True
      simpa using h2
    have h2 := h n (-μ) (by linarith)
    have m2 : Measurable fun g : ℕ → ℝ => intoSum n fun l => -μ + g l :=
      (intoSum_measurable n).comp (free_measurable (-μ))
    rw [neg_sq, ← h1, lintegral_map m2 hm] at h2
    refine (lintegral_congr fun g => ?_).trans_le h2
    refine congrArg (intoSum n) (funext fun l => ?_)
    simp only [turn]; ring

/-- The loss on the whole range is at most the loss on the part with the maximum. -/
theorem loss_split {n p r : ℕ} (hp : p ≤ n) (hr : r < 2) (m : ℝ) (s : ℕ → ℝ) :
    loss r m s n ≤ max (loss r m s p)
      (loss ((r+p)%2) (m - psum s p) (fun l => s (p+l)) (n-p)) := by
  have h1 : topPar r m s p ≤ topPar r m s n :=
    topPar_le_iff.mpr ⟨floor_le_topPar _ _ _ _, fun j hj => le_topPar (hj.trans hp)⟩
  have h2 : topPar ((r+p)%2) (m - psum s p) (fun l => s (p+l)) (n-p) ≤
      topPar r m s n - psum s p := by
    refine topPar_le_iff.mpr ⟨by linarith [floor_le_topPar r m s n], fun j hj hj2 => ?_⟩
    have := le_topPar (m := m) (s := s) (show p+j ≤ n by omega) (show (p+j)%2 = r by omega)
    rw [psum_add] at this; linarith
  rcases top_cases m s n with h3 | ⟨j, hj, h3⟩
  · refine le_trans ?_ ((loss_nonneg r m s p).trans (le_max_left _ _))
    rw [loss, h3]; linarith [floor_le_topPar r m s n]
  · rcases le_total j p with h4 | h4
    · refine le_trans ?_ (le_max_left _ _)
      rw [loss, loss, h3]
      linarith [le_top (m := m) (s := s) h4]
    · refine le_trans ?_ (le_max_right _ _)
      have := le_top (m := m - psum s p) (s := fun l => s (p+l)) (n := n-p) (j := j-p) (by omega)
      have h5 := psum_add s p (j-p)
      rw [show p+(j-p) = j by omega] at h5
      rw [loss, loss, h3]
      linarith

/-- The first q steps after p steps of a bridge have the law of the first q steps. -/
theorem bridge_later {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) {n p q : ℕ} (hq : Upto q F)
    (h : p + q ≤ n) (x : ℝ) : ∫⁻ g, F (fun l => bridge n x g (p+l)) ∂gaussLaw =
      ∫⁻ g, F (bridge n x g) ∂gaussLaw := by
  have hm := bridge_measurable n x
  have m1 : Measurable fun (s : ℕ → ℝ) l => s (rot n p l) := by fun_prop
  have h1 := (bridge_exch x n).perm (rot n p) (rot_injective p)
    fun l hl => by simp [rot, not_lt.mpr hl]
  have m2 : Measurable fun s : ℕ → ℝ => F fun l => s (rot n p l) := hF.comp m1
  conv_rhs => rw [← lintegral_map hF hm, ← h1, lintegral_map hF m1, lintegral_map m2 hm]
  refine lintegral_congr fun g => hq _ _ fun l hl => ?_
  have : rot n p l = p+l := by rw [rot, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [this]

theorem loss_sq_lint : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 →
    ∫⁻ g, ENNReal.ofReal ((loss r m (bridge n x g) n)^2) ∂gaussLaw ≤
      ENNReal.ofReal (K*(1 + (x/n)^2)) := by
  obtain ⟨K, hK, h⟩ := sideSum_free
  refine ⟨4*K, by linarith, fun n r x m hn hr => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    have h3 (g : ℕ → ℝ) : (loss r m (bridge 1 x g) 1)^2 ≤ x^2 := by
      have e1 : psum (bridge 1 x g) 1 = x := bridge_end one_pos x g
      refine sq_le_sq' (by linarith [loss_nonneg r m (bridge 1 x g) 1, abs_nonneg x]) ?_ |>.trans_eq
        (sq_abs x)
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · have h4 := le_topPar (m := m) (s := bridge 1 x g) (r := 0) (Nat.zero_le 1) rfl
        rw [MeshExcess.psum_zero] at h4
        refine loss_le (abs_nonneg x) fun j hj => ?_
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rw [MeshExcess.psum_zero]; linarith [abs_nonneg x]
        · rw [e1]; linarith [le_abs_self x]
      · have h4 := le_topPar (m := m) (s := bridge 1 x g) (r := 1) (le_refl 1) rfl
        rw [e1] at h4
        refine loss_le (abs_nonneg x) fun j hj => ?_
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rw [MeshExcess.psum_zero]; linarith [neg_abs_le x]
        · rw [e1]; linarith [abs_nonneg x]
    refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (h3 g)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_one, div_one]; nlinarith [sq_nonneg x]
  · let μ := x/n
    let p := n/2
    let q := n - p
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hpq : p + q ≤ n := by omega
    have mp := sideSum_measurable μ p
    have mq := sideSum_measurable μ q
    have key (g : ℕ → ℝ) : ENNReal.ofReal ((loss r m (bridge n x g) n)^2) ≤
        sideSum μ p (bridge n x g) + sideSum μ q (fun l => bridge n x g (p+l)) := by
      set s := bridge n x g
      have h3 := loss_split (show p ≤ n by omega) hr m s
      rcases le_max_iff.mp h3 with h4 | h4
      · refine le_trans ?_ ((loss_side hp1 hr μ m s).trans le_self_add)
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (loss_nonneg _ _ _ _) h4 2)
      · refine le_trans ?_ ((loss_side hq1 (Nat.mod_lt (r+p) two_pos) μ (m - psum s p)
          fun l => s (p+l)).trans le_add_self)
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (loss_nonneg _ _ _ _) h4 2)
    refine (lintegral_mono key).trans ?_
    have m1 : Measurable fun g => sideSum μ p (bridge n x g) :=
      mp.comp (bridge_measurable n x)
    rw [lintegral_add_left m1,
      bridge_later mq (sideSum_upto μ hq1) hpq x]
    have h3 := (bridge_dom mp (sideSum_upto μ hp1) hp1 (by omega) h2 x).trans
      (mul_le_mul_right (h p μ) 2)
    have h4 := (bridge_dom mq (sideSum_upto μ hq1) hq1 (by omega) h2 x).trans
      (mul_le_mul_right (h q μ) 2)
    refine (add_le_add h3 h4).trans_eq ?_
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

theorem loss_memLp (r n : ℕ) (m x : ℝ) :
    MemLp (fun g => loss r m (bridge n x g) n) 2 gaussLaw := by
  have h1 (j : ℕ) : MemLp (fun g => |psum (bridge n x g) j|) 2 gaussLaw := by
    have h2 (i : ℕ) : MemLp (fun g => psum g i) 2 gaussLaw := setSum_memLp (Finset.range i)
    have h3 : MemLp (fun g => psum g j + ((j:ℝ)*(x/n) - (j:ℝ)/n*psum g n)) 2 gaussLaw :=
      (h2 j).add ((memLp_const _).sub ((h2 n).const_mul _))
    refine (h3.congr_norm ?_ (ae_of_all _ fun g => ?_)).abs
    · exact ((MeshExcess.psum_measurable j).comp (bridge_measurable n x)).aestronglyMeasurable
    · rw [bridge_psum]; congr 1; ring
  have h2 : MemLp (fun g => |m| + ∑ j ∈ Finset.range (n+1), |psum (bridge n x g) j|) 2 gaussLaw :=
    (memLp_const _).add (memLp_finsetSum _ fun j _ => h1 j)
  refine h2.mono' ((loss_meas r m n).comp (bridge_measurable n x)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (loss_nonneg _ _ _ _)]
  have h3 : 0 ≤ ∑ j ∈ Finset.range (n+1), |psum (bridge n x g) j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine loss_le (by positivity) fun j hj => ?_
  have h4 : |psum (bridge n x g) j| ≤ ∑ j ∈ Finset.range (n+1), |psum (bridge n x g) j| :=
    Finset.single_le_sum (f := fun j => |psum (bridge n x g) j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  linarith [floor_le_topPar r m (bridge n x g) n, neg_abs_le m, le_abs_self (psum (bridge n x g) j)]

/-- (4.4), the second moment. -/
theorem loss_sq : ∃ K : ℝ, 0 < K ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 →
    ∫ g, (loss r m (bridge n x g) n)^2 ∂gaussLaw ≤ K * (1 + |x| / n)^2 := by
  obtain ⟨K, hK, h⟩ := loss_sq_lint
  refine ⟨K, by linarith, fun n r x m hn hr => ?_⟩
  have h1 := h n r x m hn hr
  rw [← ofReal_integral_eq_lintegral_ofReal (loss_memLp r n m x).integrable_sq
    (ae_of_all _ fun g => sq_nonneg _)] at h1
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h2 : (x/n)^2 = (|x|/n)^2 := by rw [div_pow, div_pow, sq_abs]
  have h3 : 0 ≤ |x|/n := by positivity
  rw [h2]; nlinarith

/-- **(4.4), the tail.** T depends on ε only. n = 0 is excluded because of r = 1. -/
theorem loss_tail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 →
    |x| ≤ n → ∫ g, {g | T < loss r m (bridge n x g) n}.indicator
      (fun g => loss r m (bridge n x g) n) g ∂gaussLaw ≤ ε := by
  obtain ⟨K, hK, h⟩ := loss_sq
  intro ε hε
  refine ⟨4*K/ε, by positivity, fun n r x m hn hr hx => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < 4*K/ε := by positivity
  have h1 (g : ℕ → ℝ) : {g | 4*K/ε < loss r m (bridge n x g) n}.indicator
      (fun g => loss r m (bridge n x g) n) g ≤ (loss r m (bridge n x g) n)^2/(4*K/ε) := by
    by_cases hg : 4*K/ε < loss r m (bridge n x g) n
    · rw [indicator_of_mem (show g ∈ {g | 4*K/ε < loss r m (bridge n x g) n} from hg),
        le_div_iff₀ hT]
      nlinarith
    · rw [indicator_of_notMem (show g ∉ {g | 4*K/ε < loss r m (bridge n x g) n} from hg)]
      positivity
  refine (integral_mono_of_nonneg (ae_of_all _ fun g =>
    indicator_nonneg (fun _ _ => loss_nonneg _ _ _ _) g)
    ((loss_memLp r n m x).integrable_sq.div_const _) (ae_of_all _ h1)).trans ?_
  rw [integral_div, div_le_iff₀ hT, mul_div_cancel₀ _ hε.ne']
  refine (h n r x m hn hr).trans ?_
  have h2 : |x|/n ≤ 1 := (div_le_one hn').mpr hx
  have h3 : 0 ≤ |x|/n := by positivity
  have h4 : (1 + |x|/n)^2 ≤ 4 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h4 hK.le]

end OracleCount.PhiFinite
