import TameRate.Tame

/-! # Bins for a tame density

The proof of `tame_order` gives bins fixed before the data whose cost, n times the squared distance plus the sum of the
heights, is at most a multiple of n Mₙ. Here are these bins (`tame_bins`, `pow_bins`), and how Mₙ changes with n. -/

open MeasureTheory Set Filter TameBins
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {m n : ℕ} {β : ℝ}

/-- For large n there are bins of [0,1) with the cost K n Mₙ. -/
def HasBins (f : ℝ → ℝ) : Prop := ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop, Costs (cut f) n 0 1 (n * (K * M f n))

theorem bins_of_fine (h : L2Dens f) (hP : Pieces f) (hne : ¬ PiecewiseConstant f)
    (h1 : ∀ p ∈ Ico (0:ℝ) 1, Fine (cut f) true p) (h2 : ∀ p ∈ Ioc (0:ℝ) 1, Fine (cut f) false p) : HasBins f := by
  have hS := Infinite.cut_sDens h
  have hm := M_one_pos hS (pieces_cut hP) fun h => hne (const_cut h)
  obtain ⟨c, hc, A, hA, D, hD, H⟩ := both_unit hS h1 h2
  refine ⟨A + D/M (cut f) 1, by positivity, ?_⟩
  filter_upwards [H, eventually_gt_atTop 0] with n ⟨_, a2⟩ hn
  refine a2.mono (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
  have b3 : D*(n:ℝ)^(-(2/3):ℝ) ≤ D/M (cut f) 1*M (cut f) n := by
    calc _ = D/M (cut f) 1*((n:ℝ)^(-(2/3):ℝ)*M (cut f) 1) := by field_simp
      _ ≤ _ := by gcongr; exact M_ge hS hn
  rw [← M_cut f n, add_mul]
  exact add_le_add le_rfl b3

theorem tame_bins.{u, v} {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] (hL : OMinimal L) (hf : DefinableFun L f)
    (h : L2Dens f) (hne : ¬ PiecewiseConstant f) : HasBins f := by
  obtain ⟨-, hP, -⟩ := tamePieces L hL f hf
  refine bins_of_fine h hP hne (fun p hp => ?_) fun p hp => ?_
  · exact fine_tame hL hf.dfun h hP (R := 1-p) (by linarith [hp.2]) (by simpa [lft] using hp.1) (by simp [rgt])
  · exact fine_tame hL hf.dfun h hP (R := p) hp.1 (by simp [lft]) (by simpa [rgt] using hp.2)

theorem pow_bins (h0 : 0 < β) (h1 : β < 1/2) : HasBins (Shape.pow β) := by
  refine bins_of_fine (Shape.pow_dens h1) (Shape.pow_pieces h0) (pow_not_const h0 h1) (fun p hp => ?_) fun p hp => ?_
  · rw [cut_pow]
    exact pow_fine h0 h1 (R := 1-p) (by linarith [hp.2]) (by simpa [lft] using hp.1) (by simp [rgt])
  · rw [cut_pow]
    exact pow_fine h0 h1 (R := p) hp.1 (by simp [lft]) (by simpa [rgt] using hp.2)

/-- **Mₙ for fewer observations.** -/
theorem M_le (h : L2Dens f) (hm : 0 < m) (hmn : m ≤ n) : M f m ≤ ((n:ℝ)/m)^(2/3:ℝ) * M f n := by
  have hS := Infinite.cut_sDens h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have h1 : (1:ℝ) ≤ (n:ℝ)/m := (one_le_div hm').mpr (by exact_mod_cast hmn)
  have h2 : 1 ≤ ((n:ℝ)/m)^(2/3:ℝ) := Real.one_le_rpow h1 (by norm_num)
  rw [← M_cut f m, ← M_cut f n, M, M, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (low_int hS _ _ _) ((low_int hS _ _ _).const_mul _) fun x _ => ?_
  rw [low, low, mul_min_of_nonneg _ _ (by positivity)]
  refine min_le_min (le_mul_of_one_le_left (sq_nonneg _) h2) (le_of_eq ?_)
  rw [← mul_assoc, Real.div_rpow hn'.le hm'.le, Real.rpow_neg hm'.le, Real.rpow_neg hn'.le]
  field_simp

end OracleCount.TameRate
