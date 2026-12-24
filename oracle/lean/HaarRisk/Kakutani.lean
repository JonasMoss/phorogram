module
public import HaarRisk.Floor
import Mathlib.Tactic

/-! Arbitrary sample-dependent finite prunings of a prescribed infinite hierarchy. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot

def hierarchy (cut : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → Tree
  | 0, _, _ => .leaf
  | k+1, l, r => .split (cut l r) (hierarchy cut k l (cut l r)) (hierarchy cut k (cut l r) r)

def Balanced (cut : ℝ → ℝ → ℝ) (η : ℝ) :=
  ∀ l r, l < r → η*(r-l) ≤ cut l r - l ∧ η*(r-l) ≤ r - cut l r

variable {cut : ℝ → ℝ → ℝ} {l r η : ℝ}

theorem hierarchy_valid (h : Balanced cut η) (he : 0 < η) (d : ℕ) (hw : l < r) :
    (hierarchy cut d l r).Valid η l r := by
  induction d generalizing l r with
  | zero => exact hw
  | succ d ih =>
    obtain ⟨ha,hb⟩ := h l r hw
    have hp := mul_pos he (sub_pos.mpr hw)
    have hl := sub_pos.mp (hp.trans_le ha)
    have hr := sub_pos.mp (hp.trans_le hb)
    exact ⟨hl,hr,ha,hb,ih hl,ih hr⟩

theorem hierarchy_fine (h : Balanced cut η) (he : 0 < η) (he' : η ≤ 1/2)
    {m a : ℝ} (hm : 0 < m) (d : ℕ) (hw : l < r) (hd : m*(r-l)*(1-η)^d ≤ a) :
    (hierarchy cut d l r).Fine m a l r := by
  induction d generalizing l r with
  | zero => simpa [hierarchy,Tree.Fine] using hd
  | succ d ih =>
    obtain ⟨ha,hb⟩ := h l r hw
    have hp := mul_pos he (sub_pos.mpr hw)
    have hη : 0 < 1-η := by linarith
    rw [pow_succ', ← mul_assoc, mul_assoc m] at hd
    refine ⟨ih (sub_pos.mp (hp.trans_le ha)) (le_trans ?_ hd),
      ih (sub_pos.mp (hp.trans_le hb)) (le_trans ?_ hd)⟩ <;> gcongr <;> linarith

private theorem more {d k : ℕ} (hd : d ≤ k) (cut : ℝ → ℝ → ℝ) (l r : ℝ) :
    Prunes (hierarchy cut d l r) (hierarchy cut k l r) := by
  induction d generalizing k l r with
  | zero => exact .stop _
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k => exact .keep _ (ih (by omega) _ _) (ih (by omega) _ _)

private theorem mono_score {f : ℝ → ℝ} (hf : Continuous f) {T U : Tree}
    (hv : T.Valid η l r) (hp : Prunes U T) {m a b M : ℝ} (hM : 0 ≤ M)
    {n : ℕ} (X : Fin n → ℝ) :
    U.score f m a b M X l r ≤ T.score f m a b M X l r := by
  induction hp generalizing l r with
  | stop T => exact HaarRisk.score_nonneg hf hv hM
  | keep t _ _ ih jh =>
    rw [Tree.Valid] at hv
    exact add_le_add (add_le_add le_rfl (ih hv.2.2.2.2.1)) (jh hv.2.2.2.2.2)

/-- Even the depth bound can depend on the observations. -/
theorem prescribed {f : ℝ → ℝ} (hf : H1Density f) (h : Balanced cut η)
    (he : 0 < η) (he' : η ≤ 1/2) (U : ∀ n : ℕ, (Fin n → ℝ) → Tree)
    (hp : ∀ n X, ∃ d, Prunes (U n X) (hierarchy cut d 0 1))
    (hi : ∀ n, Integrable (fun X => (U n X).loss (ext f) X 0 1) (iidLaw (densLaw (ext f)) n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, haarK * J f - ε ≤ widthScale n ^ 2 *
      ∫ X, (U n X).loss (ext f) X 0 1 ∂iidLaw (densLaw (ext f)) n := by
  obtain ⟨b,hb,hfloor⟩ := haar_floor hf he ε hε
  have := hf.dens.prob
  filter_upwards [hfloor,scale_top.eventually (eventually_gt_atTop 0)] with n hn hm
  let m := widthScale n
  have hv d := hierarchy_valid h he d zero_lt_one
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-η by linarith)
    (show 1-η < 1 by linarith)).const_mul (m*(1-0))
  rw [mul_zero] at ht
  obtain ⟨d,hd⟩ := (ht.eventually (gt_mem_nhds (show 0 < 1/b by positivity))).exists
  refine (hn _ (hv d) (hierarchy_fine h he he' hm d zero_lt_one hd.le)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun X => div_nonneg
    (HaarRisk.score_nonneg hf.dens.cont (hv d) (pow_pos hb 5).le) hm.le) ((hi n).const_mul _) ?_
  filter_upwards with X
  obtain ⟨k,hk⟩ := hp n X
  have hk' : Prunes (U n X) (hierarchy cut (max k d) 0 1) := by
    rcases le_total d k with hh | hh
    · rwa [max_eq_left hh]
    rw [max_eq_right hh]
    have tr {A B C : Tree} (h1 : Prunes A B) (h2 : Prunes B C) : Prunes A C := by
      induction h1 generalizing C with
      | stop => exact .stop _
      | keep _ _ _ ih jh =>
        cases h2 with
        | keep t a b => exact .keep _ (ih a) (jh b)
    exact tr hk (more hh _ _ _)
  rw [div_le_iff₀ hm, mul_right_comm, ← pow_succ, scale_cube]
  exact (mono_score hf.dens.cont (hv _) (more (le_max_right k d) _ _ _) (pow_pos hb 5).le X).trans
    (HaarRisk.score_le_loss hf.dens.cont (hv _) hk')

def ratioCut (α l r : ℝ) := l+α*(r-l)

theorem ratio_balanced {α : ℝ} : Balanced (ratioCut α) (min α (1-α)) := by
  intro l r hw
  unfold ratioCut
  constructor
  · rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hw.le)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hw.le)).trans_eq (by ring)

/-- Includes longest-first refinement with arbitrary tie breaking, α = 1/2
for Haar, and every sample-dependent finite subtree of the same hierarchy. -/
theorem kakutani {f : ℝ → ℝ} (hf : H1Density f) {α : ℝ} (hα : α ∈ Set.Ioo (0:ℝ) 1)
    (U : ∀ n : ℕ, (Fin n → ℝ) → Tree)
    (hp : ∀ n X, ∃ d, Prunes (U n X) (hierarchy (ratioCut α) d 0 1))
    (hi : ∀ n, Integrable (fun X => (U n X).loss (ext f) X 0 1) (iidLaw (densLaw (ext f)) n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, haarK * J f - ε ≤ widthScale n ^ 2 *
      ∫ X, (U n X).loss (ext f) X 0 1 ∂iidLaw (densLaw (ext f)) n :=
  prescribed hf ratio_balanced (lt_min hα.1 (sub_pos.mpr hα.2))
    (by linarith [min_le_left α (1-α),min_le_right α (1-α)]) U hp hi hε

end OracleCount.HaarRisk
