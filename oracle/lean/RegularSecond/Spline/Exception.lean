module

public import RegularSecond.Spline.ErrorBound
public import RegularSecond.Formula.Upper

/-! # The few grids where `wave` is not small

There are at most $m_0^{13/20}$ of them near m₀, and so none of them has the least loss. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {A C c : ℝ} {m n J : ℕ}

/-- The threshold for `wave` is `thr C c` times $n^{-1/6-1/120}$. -/
def thr (C c : ℝ) : ℝ := √C * √(C * c⁻¹) + 1

open Classical in
/-- The exceptional grids. -/
def bad (f' v : ℝ → ℝ) (C : ℝ) (R : Resolution) (n : ℕ) : Finset ℕ :=
  (window f' (1 / 20) n).filter fun m =>
    thr C R.lo * (n:ℝ) ^ (-(1 / 6 + 1 / 120) : ℝ) < |wave v (R.count n) m|

theorem mem_bad {R : Resolution} : m ∈ bad f' v C R n ↔ m ∈ window f' (1 / 20) n ∧
    thr C R.lo * (n:ℝ) ^ (-(1 / 6 + 1 / 120) : ℝ) < |wave v (R.count n) m| := by
  classical
  simp [bad]

theorem bad_card (hA : 0 < slopeEnergy f') (h : Slope v (slopeEnergy f') C) (R : Resolution) :
    ∀ᶠ n : ℕ in atTop, ((bad f' v C R n).card : ℝ) ≤ bestCount f' n ^ (13 / 20 : ℝ) := by
  have hC := h.pos
  set a := (slopeEnergy f' / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  filter_upwards [resolution_ords hA C R, window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4),
    ord_small (2 * slopeEnergy f' * (C * R.lo⁻¹)) (a := 21 / 200 - 49 / 200 + 2 * (1 / 6 + 1 / 120))
      (b := 13 / 60) (ε := a ^ (13 / 20 : ℝ)) (by norm_num) (by positivity)] with n O h1 h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hJi := O.Ji.mono hn1 (neg_le_neg R.lower)
  set J := R.count n
  have hJ : (0:ℝ) < J := by exact_mod_cast O.cell
  set K := ⌈(n:ℝ) ^ (21 / 200 : ℝ)⌉₊
  have hp1 : 1 ≤ (n:ℝ) ^ (21 / 200 : ℝ) := one_le_rpow hn1 (by norm_num)
  have hK0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK1 : (n:ℝ) ^ (21 / 200 : ℝ) ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) ≤ 2 * (n:ℝ) ^ (21 / 200 : ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ) ^ (21 / 200 : ℝ))).le
    linarith
  set t := (n:ℝ) ^ (-(1 / 6 + 1 / 120) : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have hthr : √(C / K) * √(C / J) + t ≤ thr C R.lo * t := by
    have o1 : Ord n ((K:ℝ)⁻¹) 1 (-(21 / 200)) := by
      simpa using Ord.inv hn one_pos (by rw [one_mul]; exact hK1)
    have b1 := ((Ord.const (N := (n:ℝ)) hC).mul hn o1).sqrt hn
    have b2 := ((Ord.const (N := (n:ℝ)) hC).mul hn hJi).sqrt hn
    have b3 := (b1.mul hn b2).2
    rw [← div_eq_mul_inv, ← div_eq_mul_inv C (R.count n : ℝ),
      show (0 + -(21 / 200)) / 2 + (0 + -(49 / 200)) / 2 = (-(1 / 6 + 1 / 120) : ℝ) by
        norm_num, mul_one] at b3
    rw [thr]
    change √(C / K) * √(C / J) ≤ _ * t at b3
    linarith
  have h3 := wave_few h O.cell hK0 ht0 (bad f' v C R n) fun m hm => by
    obtain ⟨m1, m2⟩ := mem_bad.mp hm
    exact ⟨(O.menu m (O.close m (h1 m m1)).1).1, hthr.trans_lt m2⟩
  refine h3.trans ?_
  have o : Ord n (K * slopeEnergy f' * (C / J) / t ^ 2) (2 * slopeEnergy f' * (C * R.lo⁻¹))
      (21 / 200 - 49 / 200 + 2 * (1 / 6 + 1 / 120)) := by
    refine ⟨by positivity, ?_⟩
    have b1 : C / J ≤ C * R.lo⁻¹ * (n:ℝ) ^ (-(49/200) : ℝ) := by
      rw [div_eq_mul_inv, mul_assoc]; exact mul_le_mul_of_nonneg_left hJi.2 hC
    have e : (t ^ 2)⁻¹ = (n:ℝ) ^ (2 * (1 / 6 + 1 / 120) : ℝ) := by
      rw [ht, ← rpow_natCast, ← rpow_mul hn.le, ← rpow_neg hn.le]; congr 1; push_cast; ring
    rw [div_eq_mul_inv _ (t ^ 2), e, rpow_add hn, sub_eq_add_neg, rpow_add hn]
    calc _ ≤ (2 * (n:ℝ) ^ (21 / 200 : ℝ)) * slopeEnergy f' * (C * R.lo⁻¹ * (n:ℝ) ^ (-(49/200) : ℝ)) *
          (n:ℝ) ^ (2 * (1 / 6 + 1 / 120) : ℝ) := by gcongr
      _ = _ := by ring
  refine (h2 _ o).trans_eq ?_
  rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num

/-- **At the exceptional grids the loss is not much below its mean.** -/
theorem bad_likely (hf : UnitH1 f f') (h : Slope v (slopeEnergy f') C) (R : Resolution) :
    Likely f fun n X => ∀ m ∈ bad f' v C R n,
      -quadPart 0 lossWeights f m X ≤ 96 / 100 * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he, he1, heε⟩ : ∃ e > (0:ℝ), e ≤ 1 / 100 ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1 / 100, by norm_num, le_rfl, le_top⟩
    · have h0 := ENNReal.toReal_pos hε.ne' hne
      refine ⟨min (1 / 100) ε.toReal, by positivity, min_le_left _ _, ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal hne).le
  obtain ⟨T, hT, hN⟩ := Formula.noise_upper hf he
  have hT0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  filter_upwards [hN, bad_card hA h R, unitScale_pos hf,
    (tendsto_bestCount hA).eventually_ge_atTop (exp 1),
    (tendsto_bestCount_rpow hA (by norm_num : (0:ℝ) < 1 / 5)).eventually_ge_atTop (T:ℝ)]
    with n h1 h2 h3 h4 h5
  set M := bestCount f' n
  have hM : 0 < M := (exp_pos 1).trans_le h4
  have hl : 1 ≤ log M := by rwa [le_log_iff_exp_le hM]
  have hsub : bad f' v C R n ⊆ Formula.win f' T n := fun m hm => by
    rw [Formula.mem_win (by omega) hM, Formula.Near]
    have := mem_window.mp (mem_bad.mp hm).1
    calc (T:ℝ) * |(m:ℝ) - M| ≤ M ^ (1 / 5 : ℝ) * M ^ (3 / 4 + 1 / 20 : ℝ) := by gcongr
      _ = M := by rw [← rpow_add hM]; norm_num
  have hlev : Formula.lev M (bad f' v C R n).card ≤ 95 / 100 := by
    refine Formula.lev_le (by linarith) (by norm_num) ?_
    have : log ((bad f' v C R n).card : ℝ) ≤ 13 / 20 * log M := by
      rcases Nat.eq_zero_or_pos (bad f' v C R n).card with h0 | h0
      · rw [h0, Nat.cast_zero, log_zero]; positivity
      · rw [← log_rpow hM]; exact log_le_log (by exact_mod_cast h0) h2
    linarith
  refine (measure_mono fun X hX => ?_).trans ((h1 _ hsub).trans heε)
  simp only [mem_ofPred_eq, not_forall, not_le] at hX ⊢
  obtain ⟨m, hm, hlt⟩ := hX
  refine ⟨m, hm, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ h3.le) hlt⟩
  linarith

end OracleCount.RegularSecond.Spline
