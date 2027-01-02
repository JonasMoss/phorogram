module

public import PseudoRegular.Recovery
public import PseudoRegular.Measurable
public import SharpRisk.MassVar
import Mathlib.Tactic

/-! Finite-sample identity for a fixed histogram and a uniform bound on the correction. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {B : Bins} {n k : ℕ}

def scale (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)
theorem scale_pos (hn : 0 < n) : 0 < scale n := by unfold scale; positivity
theorem scale_cube (n : ℕ) : scale n ^ 3 = n := by
  unfold scale
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num
theorem scale_sq (n : ℕ) : scale n ^ 2 = (n:ℝ)^(2/3:ℝ) := by
  unfold scale
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num
theorem scale_limit : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

def expected (f : ℝ → ℝ) (n : ℕ) (B : Bins) : ℝ := ∫ X, histLoss f X B ∂sampleLaw f n

def deterministic (f : ℝ → ℝ) (n k : ℕ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B ∧ runs B ≤ k}, expected f n B

def correction (f : ℝ → ℝ) (B : Bins) := ∑ e ∈ B, cellInt f e ^ 2 / width e

theorem mass_eq (h : H1Density f) (hb : FreePartition B) {e} (he : e ∈ B) :
    prim (ext f) e.2 - prim (ext f) e.1 = cellInt f e := by
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  rw [prim_sub h.dens.cont]
  refine intervalIntegral.integral_congr fun x hx => ext_eq ?_
  rw [uIcc_of_le hw.le] at hx
  exact Icc_subset_Icc hl hr hx

theorem hist_int (h : H1Density f) (hn : 0 < n) (hb : FreePartition B) :
    Integrable (fun X => histLoss f X B) (sampleLaw f n) := by
  unfold sampleLaw
  rw [← h.law_ext]
  simp_rw [← histLoss_ext f,hb.histLoss_cont _ h.dens.cont,lossOf]
  refine integrable_finsetSum _ fun e he => ?_
  obtain ⟨hl,hw,hr⟩ := hb.proper _ he
  exact integrable_binLossOf h.dens hn hl hw hr

theorem expected_eq (h : H1Density f) (hn : 0 < n) (hb : FreePartition B) :
    scale n ^ 2 * expected f n B + correction f B / scale n = surrogate f (scale n) B := by
  have := h.dens.prob
  have ht := scale_pos hn
  unfold expected sampleLaw
  rw [← h.law_ext]
  simp_rw [← histLoss_ext f,hb.histLoss_cont _ h.dens.cont,lossOf]
  have hi (e) (he : e ∈ B) := integrable_binLossOf h.dens hn (hb.proper e he).1
    (hb.proper e he).2.1 (hb.proper e he).2.2
  rw [integral_finsetSum _ hi, correction, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib,surrogate]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  simp_rw [binLossOf_bias h.dens.cont _ hw]
  rw [integral_add (integrable_const _) ((h.dens.mass_var hn hl hw.le hr).1.div_const _),
    integral_const,probReal_univ,one_smul,integral_div,mass_var_eq h.dens hn hl hw.le hr,
    mass_eq h hb he]
  unfold popBias width
  have hw' := sub_pos.mpr hw
  rw [← scale_cube n]
  field_simp
  ring

theorem density_cap (h : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ B, FreePartition B → ∀ e ∈ B, cellInt f e ≤ width e * C := by
  obtain ⟨F,hF⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  refine ⟨max 1 F,zero_lt_one.trans_le (le_max_left _ _),fun B hb e he => ?_⟩
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  have h1 := intervalIntegral.integral_mono_on hw.le (int_cell (int_density h) hb he)
    (intervalIntegrable_const (c := max 1 F)) (fun x hx => by
      have hx' := Icc_subset_Icc hl hr hx
      exact le_trans (hF ⟨x,hx',ext_eq hx'⟩) (le_max_right _ _))
  rwa [intervalIntegral.integral_const,smul_eq_mul] at h1

theorem correction_bound (h : H1Density f) :
    ∃ C : ℝ, ∀ B, FreePartition B → correction f B ∈ Icc 0 C := by
  obtain ⟨C,_,hc⟩ := density_cap h
  refine ⟨C,fun B hb => ⟨Finset.sum_nonneg fun e he =>
    div_nonneg (sq_nonneg _) (width_pos hb he).le,?_⟩⟩
  have hs : ∑ e ∈ B, cellInt f e * C = C := by
    rw [← Finset.sum_mul,sum_cells (int_density h) hb,h.mass,one_mul]
  refine le_trans (Finset.sum_le_sum fun e he => ?_) hs.le
  rw [div_le_iff₀ (width_pos hb he),sq,mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hc B hb e he) (cell_nonneg h.nonneg hb he)

end OracleCount.PseudoRegular
