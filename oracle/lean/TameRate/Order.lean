import TameRate.Glue
import TameRisk.Final

/-! # The order of the loss of the best bins

`order_of_fine`: if each side of each point of [0,1] is fine, and f is not piecewise constant, then the mean loss of the
best bins, after the data and before the data, lies between two positive multiples of
Mₙ = ∫ min{f², n^(-2/3) (f|f'|)^(2/3)} for all large n. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {n : ℕ} {c : ℝ}

/-- Mₙ = ∫ min{f², n^(-2/3) (f|f'|)^(2/3)}. -/
def M (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, low f n x

/-- Costs on [0,1] bound the mean loss of the best bins fixed before the data. -/
theorem fixed_le (h : SDens f) (hn : 0 < n) (hC : Costs f n 0 1 (n*c)) : fixedLoss f n ≤ c := by
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨C, c1, c2⟩ := hC
  have hB : FreePartition C := ⟨c1.proper, c1.knots, c1.sep, c1.covers⟩
  refine (fixedLoss_le hB).trans (le_of_mul_le_mul_left ?_ hn')
  refine le_trans ?_ c2
  have hi : ∀ I ∈ C, Integrable (fun X : Fin n → ℝ => bias f I.1 I.2 +
      massErr f X I.1 I.2 ^ 2 / (I.2 - I.1)) (GeneralPilot.sampleLaw f n) := fun I hI => by
    obtain ⟨a, b, d⟩ := hB.proper I hI
    exact (integrable_const _).add ((h.mass_var hn a b.le d).1.div_const _)
  have e (X : Fin n → ℝ) : histLoss f X C = ∑ I ∈ C, (bias f I.1 I.2 + massErr f X I.1 I.2 ^ 2 / (I.2 - I.1)) := by
    rw [PoleRisk.loss_eq h hB, lossOf]
    exact Finset.sum_congr rfl fun I hI => h.binLoss X (hB.proper I hI).2.1
  simp only [e]
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun I hI => ?_
  obtain ⟨a, b, d⟩ := hB.proper I hI
  have h2 := sub_pos.mpr b
  rw [integral_add (integrable_const _) ((h.mass_var hn a b.le d).1.div_const _), integral_const, probReal_univ,
    one_smul, integral_div, PoleRisk.var_eq h hn a b.le d, cost, mul_add, SquareRisk.Block.height]
  have h3 : (prim f I.2 - prim f I.1) * (1 - (prim f I.2 - prim f I.1)) ≤ prim f I.2 - prim f I.1 := by
    nlinarith [sq_nonneg (prim f I.2 - prim f I.1)]
  refine add_le_add le_rfl ?_
  calc _ ≤ (n:ℝ) * ((prim f I.2 - prim f I.1)/n/(I.2-I.1)) := by gcongr
    _ = _ := by field_simp

/-- f is constant between finitely many cuts of [0,1]. -/
def PiecewiseConstant (f : ℝ → ℝ) : Prop := ∃ E : Finset ℝ, ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  Disjoint (Ioo a b) (E : Set ℝ) → ∃ c, ∀ x ∈ Ioo a b, f x = c

/-- A mono function that is 0 almost everywhere on an open interval is 0 on it. -/
theorem mono_zero {h : ℝ → ℝ} {a b : ℝ} (hm : Mono h (Ioo a b)) (h0 : ∀ᵐ x, x ∈ Ioo a b → h x = 0) {x : ℝ}
    (hx : x ∈ Ioo a b) : h x = 0 := by
  have key {l r : ℝ} (hlr : l < r) (hs : Ioo l r ⊆ Ioo a b) : ∃ y ∈ Ioo l r, h y = 0 := by
    by_contra! hc
    have h1 : volume (Ioo l r) = 0 := measure_mono_null (fun y hy => by
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
      exact ⟨hs hy, hc y hy⟩) (mem_ae_iff.mp h0)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1; linarith
  obtain ⟨y, hy, ey⟩ := key hx.1 (Ioo_subset_Ioo le_rfl hx.2.le)
  obtain ⟨z, hz, ez⟩ := key hx.2 (Ioo_subset_Ioo hx.1.le le_rfl)
  have my : y ∈ Ioo a b := ⟨hy.1, hy.2.trans hx.2⟩
  have mz : z ∈ Ioo a b := ⟨hx.1.trans hz.1, hz.2⟩
  rcases hm with hm | hm
  · have h1 := hm my hx hy.2.le
    have h2 := hm hx mz hz.1.le
    linarith
  · have h1 := hm my hx hy.2.le
    have h2 := hm hx mz hz.1.le
    linarith

theorem M_one_pos (h : SDens f) (hP : Pieces f) (hne : ¬ PiecewiseConstant f) : 0 < M f 1 := by
  refine (low_int_nonneg h 1 zero_le_one).lt_of_ne fun h0 => hne ?_
  obtain ⟨E, hE⟩ := hP
  refine ⟨E, fun a b ha hab hb hF => ?_⟩
  obtain ⟨hd, hm, hm'⟩ := hE a b ha hab hb hF
  have h1 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one (ae_of_all _ (low_nonneg h.nonneg 1))
    (low_int h 1 0 1)).mp h0.symm
  have h2 := (ae_restrict_iff' measurableSet_Ioc).mp h1
  have hD (x) (hx : x ∈ Ioo a b) : DifferentiableAt ℝ f x := (hd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hz : ∀ᵐ x, x ∈ Ioo a b → deriv (SquareRisk.sq f) x = 0 := by
    filter_upwards [h2] with x hx hxab
    have h3 : low f 1 x = 0 := hx ⟨ha.trans_lt hxab.1, hxab.2.le.trans hb⟩
    have e : deriv (SquareRisk.sq f) x = 2*(f x*deriv f x) := by
      have := ((hD x hxab).hasDerivAt.pow 2).deriv
      refine Eq.trans this ?_
      push_cast; ring
    rw [e]
    rw [low, Nat.cast_one, Real.one_rpow, one_mul, TameRisk.rate] at h3
    rcases min_choice (f x ^ 2) ((f x * |deriv f x|)^(2/3:ℝ)) with h4 | h4
    · rw [h4] at h3
      rw [pow_eq_zero_iff two_ne_zero |>.mp h3]; ring
    · rw [h4, Real.rpow_eq_zero (mul_nonneg (h.nonneg x) (abs_nonneg _)) (by norm_num)] at h3
      rcases mul_eq_zero.mp h3 with h5 | h5
      · rw [h5]; ring
      · rw [abs_eq_zero.mp h5]; ring
  have hz' : ∀ x ∈ Ioo a b, deriv (SquareRisk.sq f) x = 0 := fun x hx => mono_zero hm' hz hx
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo (hd.pow 2) hz'
  exact ⟨√c, fun x hx => by rw [← hc x hx]; exact (Real.sqrt_sq (h.nonneg x)).symm⟩

theorem M_ge (h : SDens f) (hn : 0 < n) : (n:ℝ)^(-(2/3):ℝ) * M f 1 ≤ M f n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ)^(-(2/3):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hp0 : 0 < (n:ℝ)^(-(2/3):ℝ) := by positivity
  rw [M, M, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((low_int h _ _ _).const_mul _) (low_int h _ _ _) fun x _ => ?_
  refine le_min ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hp0.le).trans (mul_le_of_le_one_left (sq_nonneg _) hp)
  · refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans_eq ?_) hp0.le
    rw [Nat.cast_one, Real.one_rpow, one_mul]

/-- Both losses of the best bins are of order Mₙ. -/
def HasOrder (f : ℝ → ℝ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  c * M f n ≤ ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n ∧
  ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n ≤ fixedLoss f n ∧ fixedLoss f n ≤ C * M f n

/-- Mₙ depends only on f on (0,1). -/
theorem M_cut (f : ℝ → ℝ) (n : ℕ) : M (cut f) n = M f n := by
  simp only [M, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_Ioo] with x hx
  have h1 := Infinite.cut_near (f := f) hx
  simp only [low, TameRisk.rate, h1.deriv_eq, h1.eq_of_nhds]

theorem pieces_cut (h : Pieces f) : Pieces (cut f) := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E, fun a b ha hab hb hF => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hE a b ha hab hb hF
  have hs : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
  have e1 : EqOn (cut f) f (Ioo a b) := fun x hx => cut_eq ⟨(hs hx).1, (hs hx).2.le⟩
  have e2 : EqOn (SquareRisk.sq (cut f)) (SquareRisk.sq f) (Ioo a b) := fun x hx => by
    simp only [SquareRisk.sq, e1 hx]
  have e3 : EqOn (deriv (SquareRisk.sq (cut f))) (deriv (SquareRisk.sq f)) (Ioo a b) := fun x hx =>
    (e2.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq
  exact ⟨h1.congr e1, h2.imp (·.congr e2.symm) (·.congr e2.symm), h3.imp (·.congr e3.symm) (·.congr e3.symm)⟩

theorem const_cut (h : PiecewiseConstant (cut f)) : PiecewiseConstant f := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E, fun a b ha hab hb hF => ?_⟩
  obtain ⟨c, hc⟩ := hE a b ha hab hb hF
  exact ⟨c, fun x hx => by rw [← hc x hx, cut_eq ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩]⟩

/-- If n^(2/3) a(n) tends to a positive limit or to infinity, then a(n) is at least a multiple of n^(-2/3). -/
theorem rate_le {a : ℕ → ℝ} {m : ℝ} (h : ∀ᶠ n : ℕ in atTop, m ≤ (n:ℝ)^(2/3:ℝ) * a n) :
    ∀ᶠ n : ℕ in atTop, m * (n:ℝ)^(-(2/3):ℝ) ≤ a n := by
  filter_upwards [h, eventually_gt_atTop 0] with n h1 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

/-- **The order of the loss.** -/
theorem order_of_fine (h : L2Dens f) (hP : Pieces f) (hne : ¬ PiecewiseConstant f)
    (h1 : ∀ p ∈ Ico (0:ℝ) 1, Fine (cut f) true p) (h2 : ∀ p ∈ Ioc (0:ℝ) 1, Fine (cut f) false p) : HasOrder f := by
  have hS := Infinite.cut_sDens h
  have hm := M_one_pos hS (pieces_cut hP) fun h => hne (const_cut h)
  obtain ⟨c, hc, A, hA, D, hD, H⟩ := both_unit hS h1 h2
  have hlim : ∃ m > 0, ∀ᶠ n : ℕ in atTop, m ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n := by
    have hL := limits_of_pieces piecesCheap lowerInfinite squareFixed h hP
    by_cases hi : Integrable (TameRisk.rate f) unitVol
    · have hJ : 0 < J f := by
        refine hm.trans_le ?_
        rw [M_cut, M, J]
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x _ => ?_
        · refine (low_int hS 1 0 1).congr_ae ?_
          rw [uIoc_of_le zero_le_one]
          filter_upwards [ae_Ioo] with x hx
          have h1 := Infinite.cut_near (f := f) hx
          simp only [low, TameRisk.rate, h1.deriv_eq, h1.eq_of_nhds]
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
        · refine (min_le_right _ _).trans_eq ?_
          rw [Nat.cast_one, Real.one_rpow, one_mul]
      have hp : 0 < sharpC * J f := mul_pos sharpC_pos hJ
      exact ⟨sharpC * J f/2, by positivity, (hL.1 hi).1.eventually_const_le (by linarith)⟩
    · exact ⟨1, one_pos, (hL.2 hi).1.eventually_ge_atTop 1⟩
  obtain ⟨m, hm0, hlim⟩ := hlim
  have hq : 0 < 1+D/m := by positivity
  refine ⟨c/(1+D/m), A + D/M (cut f) 1, by positivity, ?_⟩
  filter_upwards [H, rate_le hlim, eventually_gt_atTop 0] with n ⟨a1, a2⟩ a3 hn
  refine ⟨?_, Shape.oracle_le_fixed h n, ?_⟩
  · have b1 := a1.oracle hS
    have e : ∫ X, oracleLoss (cut f) X ∂iidLaw (densLaw (cut f)) n =
        ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n := by
      rw [cut_law, cut_loss]
    rw [e] at b1
    change c * M (cut f) n - _ ≤ _ at b1
    rw [M_cut] at b1
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    have b2 : D*(n:ℝ)^(-(2/3):ℝ) ≤ D/m*∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n := by
      calc _ = D/m*(m*(n:ℝ)^(-(2/3):ℝ)) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  · have b1 := fixed_le hS hn a2
    have b1 : fixedLoss f n ≤ _ := (fixedLoss_cut f n).symm.trans_le b1
    change _ ≤ A * M (cut f) n + _ at b1
    have b2 := M_ge hS hn
    have b3 : D*(n:ℝ)^(-(2/3):ℝ) ≤ D/M (cut f) 1*M (cut f) n := by
      calc _ = D/M (cut f) 1*((n:ℝ)^(-(2/3):ℝ)*M (cut f) 1) := by field_simp
        _ ≤ _ := by gcongr
    rw [← M_cut f n, add_mul]; linarith

end OracleCount.TameRate
