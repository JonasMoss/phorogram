module
public import HaarRisk.DictBase
public import Information.Threshold
import Mathlib.Tactic

/-! Prune at the first node whose width is at most ρ/m. Every retained
leaf has width at least ηρ/m. On stopped subtrees the count noise can
only decrease, and the local derivative energy pays for the bias. -/

open MeasureTheory Filter Set
noncomputable section
namespace OracleCount.HaarRisk
open SharpRisk Information
variable {T : Tree} {η l r ρ m : ℝ} {f g : ℝ → ℝ} {n : ℕ}

private theorem noise_below_tree (hf : Continuous f) (hn : 0 < n)
    (hv : T.Valid η l r) (X : Fin n → ℝ) :
    massErr f X l r ^ 2 / (r-l) ≤ T.loss f X l r := by
  unfold Tree.loss
  induction T generalizing l r with
  | leaf =>
    rw [Tree.fold,binLossOf_bias hf X hv.lt]
    exact le_add_of_nonneg_left (bias_nonneg hv.lt.le)
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    have h := noiseEnergy_nonneg f X hl hr
    unfold noiseEnergy at h
    rw [Tree.fold,zero_add]
    exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))).trans
      (add_le_add (ih hL) (jh hR))

private theorem stop_cost (hD : Dens f g) (hn : 0 < n) (hm : 0 < m)
    (hv : T.Valid η l r) (hw : m*(r-l) ≤ ρ) (X : Fin n → ℝ) :
    m^2 * Tree.leaf.loss f X l r ≤ m^2 * T.loss f X l r + ρ^2 * ∫ x in l..r, g x ^ 2 := by
  have hE : 0 ≤ ∫ x in l..r, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hv.lt.le fun _ => sq_nonneg _
  have h : m^2 * bias f l r ≤ ρ^2 * ∫ x in l..r, g x ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (bias_le_energy hD hv.lt.le) (sq_nonneg m)).trans ?_
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hm.le (sub_nonneg.mpr hv.lt.le)) hw _) hE
  rw [Tree.loss,Tree.fold,binLossOf_bias hD.cont X hv.lt,mul_add,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (noise_below_tree hD.cont hn hv X) (sq_nonneg m)) h

private theorem truncate_aux (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hη : 0 < η)
    (hv : T.Valid η l r) (hw : η*ρ ≤ m*(r-l)) :
    ∃ U : Tree, Prunes U T ∧ U.Valid η l r ∧ (∀ e ∈ U.bins l r, η*ρ ≤ m*(e.2-e.1)) ∧
      ∀ X : Fin n → ℝ,
        m^2 * U.loss f X l r ≤ m^2 * T.loss f X l r + ρ^2 * ∫ x in l..r, g x ^ 2 := by
  induction T generalizing l r with
  | leaf =>
    refine ⟨.leaf,.stop _,hv,by simpa [Tree.bins] using hw,fun X => ?_⟩
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg_of_forall hv.lt.le fun _ => sq_nonneg _))
  | split t L R ih jh =>
    by_cases h : m*(r-l) ≤ ρ
    · exact ⟨.leaf, .stop _, hv.lt, by simpa [Tree.bins] using hw, stop_cost hD hn hm hv h⟩
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,h1,h2,hL,hR⟩ := hv
    have side {d : ℝ} (hd : η*(r-l) ≤ d) : η*ρ ≤ m*d := by
      refine (mul_le_mul_of_nonneg_left (le_of_not_ge h) hη.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hd hm.le
    obtain ⟨A,hA,hvA,hwA,hcA⟩ := ih hL (side h1)
    obtain ⟨B,hB,hvB,hwB,hcB⟩ := jh hR (side h2)
    refine ⟨.split t A B,.keep t hA hB,⟨hl,hr,h1,h2,hvA,hvB⟩,?_,fun X => ?_⟩
    · intro e he
      rw [Tree.bins] at he
      exact (Finset.mem_union.mp he).elim (hwA e) (hwB e)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hD.sq l t) (hD.sq t r)]
    have a := hcA X
    have b := hcB X
    simp only [Tree.loss,Tree.fold,zero_add] at a b ⊢
    linarith

private theorem tree_loss_eq (hv : T.Valid η l r) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    T.loss f X l r = lossOf f X (T.bins l r) := by
  unfold Tree.loss lossOf
  induction T generalizing l r with
  | leaf => simp [Tree.fold,Tree.bins]
  | split t L R ih jh =>
    rw [Tree.fold,zero_add,Tree.bins,Finset.sum_union hv.bins_disjoint]
    rw [Tree.Valid] at hv
    rw [ih hv.2.2.2.2.1,jh hv.2.2.2.2.2]

private theorem loss_ext_tree (hv : T.Valid η 0 1) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    T.loss (ext f) X 0 1 = lossOf f X (T.bins 0 1) := by
  rw [tree_loss_eq hv]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hw,hr⟩ := hv.bins_free.proper _ he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hw.le]
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

/-- A deterministic pruning controls the scaled loss simultaneously for all
observations, with a minimum leaf width of order n^(-1/3). -/
public theorem dict_truncate (hf : H1Density f) {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop, ∀ T : Tree, T.Valid η 0 1 →
      ∃ U : Tree, Prunes U T ∧ (∀ e ∈ U.bins 0 1, τ ≤ widthScale n*(e.2-e.1)) ∧
        ∀ X : Fin n → ℝ, widthScale n^2 * lossOf f X (U.bins 0 1) ≤
          widthScale n^2 * lossOf f X (T.bins 0 1) + ε := by
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let E := ∫ x in (0:ℝ)..1, g x ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let ρ := Real.sqrt (ε/(E+1))
  have hr : 0 < ρ := by unfold ρ; positivity
  have hρ : ρ^2 * E ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (by linarith : E ≤ E+1) (sq_nonneg ρ)).trans_eq ?_
    rw [Real.sq_sqrt (by positivity : 0 ≤ ε/(E+1)), div_mul_cancel₀ _ (by positivity)]
  have hs : Tendsto widthScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine ⟨η*ρ, mul_pos hη hr, ?_⟩
  filter_upwards [hs.eventually_ge_atTop (η*ρ),eventually_gt_atTop 0] with n h hn T hv
  have hm : 0 < widthScale n := (mul_pos hη hr).trans_le h
  obtain ⟨U,hp,hu,hw,hc⟩ := truncate_aux hf.dens hn hm hη hv
    (by simpa only [sub_zero,mul_one] using h : η*ρ ≤ widthScale n * (1-0))
  refine ⟨U,hp,hw,fun X => ?_⟩
  rw [← loss_ext_tree hu, ← loss_ext_tree hv]
  exact (hc X).trans (add_le_add_right hρ _)

end OracleCount.HaarRisk
