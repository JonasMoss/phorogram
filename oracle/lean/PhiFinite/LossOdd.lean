module

public import PhiFinite.LossMean
import Mathlib.Tactic

/-! # The loss for the odd start

For (4.2) of `oracle/notes/phi-law-finite.md` with the coarse times 1, 3, …. The maximum over these
times is the first step plus the maximum over the even times of the walk after it. So the mean loss
without a floor differs from the one for the even start by at most 3A/n, where A bounds the means of
|S_j| (`Exch.odd_mean`). A floor m ≤ 0 matters only if all sums at odd times are negative. The mean
of the least value at the odd times is compared with the one at the even times by inserting one of
the later steps (`Exch.mean_odd`). This holds for all exchangeable steps, and uses no bound for the
probability to stay on one side. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {n K : ℕ} {Q : Measure (ℕ → ℝ)} {A m : ℝ}

theorem abs_psum_measurable (j : ℕ) : Measurable fun s => |psum s j| :=
  continuous_abs.measurable.comp (MeshExcess.psum_measurable j)

/-- The place l is moved to 1, and the places 1, …, l-1 go up by one. -/
def insertOne (l j : ℕ) : ℕ := if j = 0 then 0 else if j = 1 then l else if j ≤ l then j-1 else j

theorem insertOne_injective {l : ℕ} (hl : 1 ≤ l) : Function.Injective (insertOne l) := by
  intro a b h
  unfold insertOne at h
  split_ifs at h <;> omega

/-- The sums at the even times after the insertion. -/
theorem insertOne_psum (s : ℕ → ℝ) {l i : ℕ} (h : i + 1 ≤ l) :
    psum (fun j => s (insertOne l j)) (i+2) = psum s (i+1) + s l := by
  induction i with
  | zero => simp [MeshExcess.psum, Finset.sum_range_succ, insertOne]
  | succ i ih =>
    rw [psum_succ, ih (by omega), psum_succ s (i+1)]
    have : insertOne l (i+2) = i+1 := by simp [insertOne]; omega
    rw [this]; ring

/-- The least sum at the first K+1 odd times. -/
def oddLeast (K : ℕ) (s : ℕ → ℝ) : ℝ :=
  (Finset.range (K+1)).inf' ⟨0, by simp⟩ fun i => psum s (2*i+1)

theorem oddLeast_measurable (K : ℕ) : Measurable (oddLeast K) := by
  refine measurable_of_Ici fun c => ?_
  have e : oddLeast K ⁻¹' Ici c = ⋂ i ∈ Finset.range (K+1), {s | c ≤ psum s (2*i+1)} := by
    ext s; simp only [mem_iInter]; exact Finset.le_inf'_iff _ _
  rw [e]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_le measurable_const (MeshExcess.psum_measurable _)

/-- The mean of the least sum at the odd times. -/
theorem Exch.mean_odd (h : Exch n Q) (hK : 2*K+2 ≤ n) (hA : ∀ j ≤ n, ∫ s, |psum s j| ∂Q ≤ A) :
    ∫ s, max 0 (oddLeast K s) ∂Q ≤ A/((K+1 : ℕ):ℝ) + 2*A/((n-(2*K+1) : ℕ):ℝ) := by
  let b := n - (2*K+1)
  have hb : 0 < b := by omega
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hK' : (0:ℝ) < ((K+1 : ℕ):ℝ) := by positivity
  let G (s : ℕ → ℝ) : ℝ := max 0 (least (psum (twoSteps s)) K.succ_pos)
  have hG0 : Measurable fun s => max 0 (least (psum s) K.succ_pos) := by
    have e (s : ℕ → ℝ) : drift 0 s = psum s := by ext j; simp [drift]
    have := least_meas 0 K.succ_pos
    simp only [e] at this
    exact measurable_const.max this
  have hG : Measurable G := hG0.comp twoSteps_measurable
  have i1 {j : ℕ} (hj : j ≤ n) := (h.psum_int hj).abs
  have hGi : Integrable G Q := by
    refine (i1 hK).mono' hG.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    have := least_le (psum (twoSteps s)) K.succ_pos K.succ_pos le_rfl
    rw [psum_twoSteps] at this
    exact max_le (abs_nonneg _) (this.trans (le_abs_self _))
  have hGm : ∫ s, G s ∂Q ≤ A/((K+1 : ℕ):ℝ) := by
    have h1 := ((h.mono hK).two).mono (k := K+1) (by omega)
    have h2 := h1.mean_least K.succ_pos
    rw [integral_map twoSteps_measurable.aemeasurable hG0.aestronglyMeasurable,
      integral_map (f := fun s => max 0 (psum s (K+1))) twoSteps_measurable.aemeasurable
      (measurable_const.max (MeshExcess.psum_measurable _)).aestronglyMeasurable] at h2
    rw [h2]
    simp only [psum_twoSteps]
    refine div_le_div_of_nonneg_right
      ((integral_mono ?_ (i1 hK) fun s => ?_).trans (hA _ hK)) hK'.le
    · exact (i1 hK).mono' (measurable_const.max
        (MeshExcess.psum_measurable _)).aestronglyMeasurable (ae_of_all _ fun s => by
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le (abs_nonneg _) (le_abs_self _))
    · exact max_le (abs_nonneg _) (le_abs_self _)
  have hf (l : ℕ) (hl : l ∈ Finset.Ico (2*K+1) n) (j : ℕ) (hj : n ≤ j) : insertOne l j = j := by
    have := Finset.mem_Ico.mp hl
    simp only [insertOne]; split_ifs <;> omega
  have hinj (l : ℕ) (hl : l ∈ Finset.Ico (2*K+1) n) := insertOne_injective (l := l)
    (by have := Finset.mem_Ico.mp hl; omega)
  -- the inequality for one path
  have key (s : ℕ → ℝ) : b*max 0 (oddLeast K s) ≤
      ∑ l ∈ Finset.Ico (2*K+1) n, G (fun j => s (insertOne l j)) +
        (|psum s n| + |psum s (2*K+1)|) := by
    have hs : ∑ l ∈ Finset.Ico (2*K+1) n, s l = psum s n - psum s (2*K+1) :=
      Finset.sum_Ico_eq_sub _ (by omega)
    have h1 : ∀ l ∈ Finset.Ico (2*K+1) n, oddLeast K s + s l ≤ G (fun j => s (insertOne l j)) := by
      intro l hl
      have := Finset.mem_Ico.mp hl
      refine (le_least K.succ_pos fun i h2 h3 => ?_).trans (le_max_right _ _)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h2
      rw [psum_twoSteps, show 2*(i+1) = 2*i+2 by ring, insertOne_psum s (by omega)]
      have : oddLeast K s ≤ psum s (2*i+1) :=
        Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, hs, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
    have h3 : 0 ≤ ∑ l ∈ Finset.Ico (2*K+1) n, G (fun j => s (insertOne l j)) :=
      Finset.sum_nonneg fun l _ => le_max_left _ _
    have h4 := neg_abs_le (psum s n)
    have h5 := le_abs_self (psum s (2*K+1))
    have h6 := abs_nonneg (psum s n)
    have h7 := abs_nonneg (psum s (2*K+1))
    rcases max_cases 0 (oddLeast K s) with h8 | h8 <;> rw [h8.1]
    · rw [mul_zero]; positivity
    · linarith
  have hi (l : ℕ) (hl : l ∈ Finset.Ico (2*K+1) n) := h.move_int (hinj l hl) (hf l hl) hGi
  have h1 : ∫ s, b*max 0 (oddLeast K s) ∂Q ≤ b*(A/((K+1 : ℕ):ℝ)) + (A + A) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun s => mul_nonneg hb'.le (le_max_left _ _))
      ((integrable_finsetSum _ hi).add ((i1 le_rfl).add (i1 (by omega))))
      (ae_of_all _ key)).trans ?_
    have i2 : 2*K+1 ≤ n := by omega
    have i3 : Integrable (fun s => |psum s n| + |psum s (2*K+1)|) Q := (i1 le_rfl).add (i1 i2)
    refine (integral_add (integrable_finsetSum _ hi) i3).trans_le ?_
    rw [integral_add (i1 le_rfl) (i1 i2), integral_finsetSum _ hi]
    refine add_le_add ?_ (add_le_add (hA _ le_rfl) (hA _ (by omega)))
    rw [Finset.sum_congr rfl fun l hl => h.move (hinj l hl) (hf l hl) hG, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hGm hb'.le
  rw [integral_const_mul] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) hb'
  change _ = (b:ℝ)*(A/((K+1 : ℕ):ℝ) + 2*A/(b:ℝ))
  field_simp; ring

/-- The maximum over the odd times. -/
def oddTop (s : ℕ → ℝ) (n : ℕ) : ℝ := psum s 1 + topPar 0 0 (fun l => s (1+l)) (n-1)

theorem oddTop_le {s : ℕ → ℝ} {c : ℝ} (hn : 1 ≤ n) :
    oddTop s n ≤ c ↔ ∀ j ≤ n, j % 2 = 1 → psum s j ≤ c := by
  rw [oddTop, ← le_sub_iff_add_le', topPar_le_iff]
  constructor
  · intro h j h1 h2
    have h3 := h.2 (j-1) (by omega) (by omega)
    have h4 := psum_add s 1 (j-1)
    rw [show 1+(j-1) = j by omega] at h4
    linarith
  · intro h
    refine ⟨by linarith [h 1 hn rfl], fun j h1 h2 => ?_⟩
    have h3 := h (1+j) (by omega) (by omega)
    rw [psum_add] at h3
    linarith

theorem topPar_odd {s : ℕ → ℝ} (hn : 1 ≤ n) (m : ℝ) : topPar 1 m s n = max m (oddTop s n) :=
  le_antisymm (topPar_le_iff.mpr ⟨le_max_left _ _, fun j h1 h2 =>
    ((oddTop_le hn).mp le_rfl j h1 h2).trans (le_max_right _ _)⟩)
    (max_le (floor_le_topPar _ _ _ _) ((oddTop_le hn).mpr fun _ => le_topPar))

/-- The mean of the maximum over the odd times. -/
theorem Exch.odd_mean (h : Exch n Q) (hn : 1 ≤ n) (hA : ∀ j ≤ n, ∫ s, |psum s j| ∂Q ≤ A) :
    Integrable (fun s => oddTop s n) Q ∧
      |∫ s, oddTop s n ∂Q - ∫ s, topPar 0 0 s n ∂Q| ≤ 3*A/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 := h.mono (Nat.sub_le n 1)
  -- the walk after the first step
  have hr (l : ℕ) (hl : n ≤ l) : rot n 1 l = l := by simp [rot, not_lt.mpr hl]
  have e (s : ℕ → ℝ) : topPar 0 0 (fun l => s (rot n 1 l)) (n-1) =
      topPar 0 0 (fun l => s (1+l)) (n-1) := topPar_congr 0 0 fun l hl => by
    have : rot n 1 l = 1+l := by
      rw [rot, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]
  have h1 := h.move (rot_injective 1) hr (topPar_measurable 0 0 (n-1))
  have h2 := h.move_int (rot_injective 1) hr h0.topEven_int
  simp only [e] at h1 h2
  have i1 := h.psum_int hn
  refine ⟨i1.add h2, ?_⟩
  simp only [oddTop]
  rw [integral_add i1 h2, h1]
  -- the first step
  have h3 : |∫ s, psum s 1 ∂Q| ≤ A/n := by
    have h4 (l : ℕ) (hl : l ∈ Finset.range n) : ∫ s, s l ∂Q = ∫ s, psum s 1 ∂Q := by
      have h5 := h.move (rot_injective (k := n) l) (fun j hj => by simp [rot, not_lt.mpr hj])
        (MeshExcess.psum_measurable 1)
      rw [← h5]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [MeshExcess.psum, Finset.sum_range_one, rot]
      rw [ite_eq_left (by omega), add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hl)]
    have h6 : ∫ s, psum s n ∂Q = n*∫ s, psum s 1 ∂Q := by
      simp only [MeshExcess.psum] at h4 ⊢
      rw [integral_finsetSum _ fun l hl => h.int l (Finset.mem_range.mp hl),
        Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [le_div_iff₀ hn', ← abs_of_pos hn', ← abs_mul, mul_comm, ← h6]
    exact (abs_integral_le_integral_abs).trans (hA n le_rfl)
  -- the last even time
  have h7 : |∫ s, topPar 0 0 s (n-1) ∂Q - ∫ s, topPar 0 0 s n ∂Q| ≤ 2*A/n := by
    have hA0 : 0 ≤ A := (integral_nonneg fun s => abs_nonneg (psum s 0)).trans (hA 0 n.zero_le)
    rw [h0.mean_even, h.mean_even]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      rw [show (2*(k+1)-1)/2 = k by omega, show 2*(k+1)/2 = k+1 by omega, Finset.sum_range_succ,
        sub_add_cancel_left, abs_neg]
      have h8 : ∫ s, max 0 (psum s (2*(k+1))) ∂Q ≤ A := by
        refine (integral_mono_of_nonneg (ae_of_all _ fun s => le_max_left _ _)
          (h.psum_int le_rfl).abs (ae_of_all _ fun s => ?_)).trans (hA _ le_rfl)
        exact max_le (abs_nonneg _) (le_abs_self _)
      rw [abs_of_nonneg (div_nonneg (integral_nonneg fun s => le_max_left _ _) (by positivity))]
      refine (div_le_div_of_nonneg_right h8 (by positivity)).trans_eq ?_
      push_cast; field_simp
    · rw [show (2*k+1-1)/2 = k by omega, show (2*k+1)/2 = k by omega, sub_self, abs_zero]
      positivity
  calc _ = |∫ s, psum s 1 ∂Q +
        (∫ s, topPar 0 0 s (n-1) ∂Q - ∫ s, topPar 0 0 s n ∂Q)| := by congr 1; ring
    _ ≤ A/n + 2*A/n := (abs_add_le _ _).trans (add_le_add h3 h7)
    _ = _ := by ring

theorem psum_neg (s : ℕ → ℝ) (j : ℕ) : psum (fun l => -s l) j = -psum s j :=
  Finset.sum_neg_distrib _

theorem Exch.neg (h : Exch n Q) : Exch n (Q.map fun s l => -s l) := by
  have hm : Measurable fun (s : ℕ → ℝ) l => -s l := by fun_prop
  refine ⟨fun σ h1 h2 => ?_, fun l hl => ?_⟩
  · have m1 : Measurable fun (s : ℕ → ℝ) l => s (σ l) := by fun_prop
    rw [Measure.map_map m1 hm]
    conv_rhs => rw [← h.perm σ h1 h2, Measure.map_map hm m1]
    rfl
  · rw [integrable_map_measure (measurable_pi_apply l).aestronglyMeasurable hm.aemeasurable]
    exact (h.int l hl).neg

/-- The odd times all have negative sums only with small mean. -/
theorem Exch.odd_neg (h : Exch n Q) (hn : 1 ≤ n) (hA : ∀ j ≤ n, ∫ s, |psum s j| ∂Q ≤ A) :
    Integrable (fun s => max 0 (-oddTop s n)) Q ∧ ∫ s, max 0 (-oddTop s n) ∂Q ≤ 12*A/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hA0 : 0 ≤ A := (integral_nonneg fun s => abs_nonneg (psum s 0)).trans (hA 0 n.zero_le)
  have i1 := (h.odd_mean hn hA).1
  have i2 : Integrable (fun s => max 0 (-oddTop s n)) Q := by
    have h1 : Integrable (fun s => -oddTop s n) Q := i1.neg
    simpa only [max_comm] using h1.pos_part
  refine ⟨i2, ?_⟩
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    refine (integral_mono i2 (h.psum_int le_rfl).abs fun s => ?_).trans ((hA 1 le_rfl).trans ?_)
    · have := (oddTop_le (s := s) le_rfl).mp le_rfl 1 le_rfl rfl
      exact max_le (abs_nonneg _) (by linarith [neg_abs_le (psum s 1)])
    · push_cast; linarith
  · let K := (n-2)/4
    have hK : 2*K+2 ≤ n := by omega
    have hm : Measurable fun (s : ℕ → ℝ) l => -s l := by fun_prop
    have h3 := h.neg.mean_odd hK (A := A) fun j hj => by
      rw [integral_map hm.aemeasurable (abs_psum_measurable j).aestronglyMeasurable]
      simp only [psum_neg, abs_neg]
      exact hA j hj
    rw [integral_map hm.aemeasurable
      (measurable_const.max (oddLeast_measurable K)).aestronglyMeasurable] at h3
    have h4 (s : ℕ → ℝ) : -oddTop s n ≤ oddLeast K fun l => -s l := by
      refine Finset.le_inf' _ _ fun i hi => ?_
      rw [psum_neg]
      exact neg_le_neg ((oddTop_le hn).mp le_rfl _
        (by have := Finset.mem_range.mp hi; omega) (by omega))
    have i3 : Integrable (fun s => max 0 (oddLeast K fun l => -s l)) Q := by
      refine (h.psum_int hn).abs.mono' (measurable_const.max
        ((oddLeast_measurable K).comp hm)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      refine max_le (abs_nonneg _) ((Finset.inf'_le _ (Finset.mem_range.mpr K.succ_pos)).trans ?_)
      rw [psum_neg]; exact neg_le_abs _
    refine ((integral_mono i2 i3 fun s => max_le_max le_rfl (h4 s)).trans h3).trans ?_
    have h5 : (n:ℝ) ≤ 8*((K+1 : ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 8*(K+1))
    have h6 : (n:ℝ) ≤ 2*((n-(2*K+1) : ℕ):ℝ) := by
      exact_mod_cast (by omega : n ≤ 2*(n-(2*K+1)))
    have h7 : A/((K+1 : ℕ):ℝ) ≤ 8*A/n := by
      rw [div_le_div_iff₀ (by positivity) hn']; nlinarith
    have h8 : 2*A/((n-(2*K+1) : ℕ):ℝ) ≤ 4*A/n := by
      rw [div_le_div_iff₀ (by linarith) hn']; nlinarith
    calc _ ≤ 8*A/n + 4*A/n := add_le_add h7 h8
      _ = _ := by ring

theorem Exch.top_floor_int (h : Exch n Q) [IsFiniteMeasure Q] (r : ℕ) (m : ℝ) :
    Integrable (fun s => loss r m s n) Q := by
  refine (h.top_int.add (integrable_const |m|)).mono' (loss_meas r m n).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (loss_nonneg _ _ _ _)]
  refine loss_le (add_nonneg (top_nonneg s n) (abs_nonneg m)) fun j hj => ?_
  have h1 : psum s j ≤ top 0 s n := le_top hj
  have h2 : 0 ≤ topPar r m s n + |m| := by linarith [floor_le_topPar r m s n, neg_abs_le m]
  simp only [Pi.add_apply]
  linarith

/-- **The odd start.** The mean loss is close to the one for the even start. -/
theorem Exch.loss_odd (h : Exch n Q) [IsFiniteMeasure Q] (hn : 1 ≤ n) (hm : m ≤ 0)
    (hA : ∀ j ≤ n, ∫ s, |psum s j| ∂Q ≤ A) :
    |∫ s, loss 1 m s n ∂Q - ∫ s, loss 0 0 s n ∂Q| ≤ 15*A/n := by
  obtain ⟨i1, h1⟩ := h.odd_mean hn hA
  obtain ⟨i2, h2⟩ := h.odd_neg hn hA
  have i3 := h.top_floor_int 1 m
  have i4 := h.top_int.sub i1
  have e (s : ℕ → ℝ) : loss 1 m s n = top 0 s n - max m (oddTop s n) := by
    rw [loss, top_floor hm, topPar_odd hn]
  have h3 : ∫ s, loss 1 m s n ∂Q ≤ ∫ s, (top 0 s n - oddTop s n) ∂Q :=
    integral_mono i3 i4 fun s => by
      have := le_max_right m (oddTop s n)
      simp only [e]; linarith
  have h4 : ∫ s, (top 0 s n - oddTop s n) ∂Q ≤
      ∫ s, loss 1 m s n ∂Q + ∫ s, max 0 (-oddTop s n) ∂Q := by
    rw [← integral_add i3 i2]
    refine integral_mono i4 (i3.add i2) fun s => ?_
    simp only [e]
    have : max m (oddTop s n) ≤ oddTop s n + max 0 (-oddTop s n) :=
      max_le (by linarith [le_max_right 0 (-oddTop s n)])
        (by linarith [le_max_left 0 (-oddTop s n)])
    linarith
  have h5 : ∫ s, loss 0 0 s n ∂Q = ∫ s, top 0 s n ∂Q - ∫ s, topPar 0 0 s n ∂Q := by
    simp only [loss]; exact integral_sub h.top_int h.topEven_int
  rw [integral_sub h.top_int i1] at h3 h4
  have h6 := abs_le.mp h1
  have h7 : 15*A/n = 3*A/n + 12*A/n := by ring
  have h8 : 0 ≤ ∫ s, max 0 (-oddTop s n) ∂Q := integral_nonneg fun s => le_max_left _ _
  rw [h7, h5, abs_le]
  constructor <;> linarith [h6.1, h6.2]

end OracleCount.PhiFinite
