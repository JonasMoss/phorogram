module

public import PseudoRegular.MergeCompetitor
import Mathlib.Tactic

/-! # Comparison with thinning on the contacts of the same curve -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure

variable {B D : Bins} {W : ℝ → ℝ} {L s : ℝ}

/-- All contacts with the linear interpolant in the finite horizon. -/
def pathContact (W : ℝ → ℝ) (B : Bins) (L : ℝ) :=
  {t ∈ Icc 0 L | W t = mergeCurve B W t}

theorem pathContact_compact (hW : ContinuousOn W (Icc 0 L)) (B : Bins) :
    IsCompact (pathContact W B L) :=
  isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hW (mergeCurve_continuous B W).continuousOn) fun _ h => h.1

theorem pathContact_left (W : ℝ → ℝ) (hb : PartOn 0 L B) (hL : 0 ≤ L) :
    0 ∈ pathContact W B L := by
  refine ⟨⟨le_rfl,hL⟩,(mergeCurve_knot hb W ⟨le_rfl,hL⟩ ?_).symm⟩
  exact fun _ he => Or.inr (hb.proper _ he).1

theorem pathContact_right (W : ℝ → ℝ) (hb : PartOn 0 L B) (hL : 0 ≤ L) :
    L ∈ pathContact W B L := by
  refine ⟨⟨hL,le_rfl⟩,(mergeCurve_knot hb W ⟨hL,le_rfl⟩ ?_).symm⟩
  exact fun _ he => Or.inl (hb.proper _ he).2.2

theorem pathContact_cover (W : ℝ → ℝ) (hb : PartOn 0 L B) :
    ThinCover (pathContact W B L) B where
  knots := by
    intro e he
    obtain ⟨hl,h,hr⟩ := hb.proper e he
    exact ⟨h,⟨⟨hl,h.le.trans hr⟩,(mergeCurve_left hb W he).symm⟩,
      ⟨hl.trans h.le,hr⟩,(mergeCurve_right hb W he).symm⟩
  sep := hb.sep
  covers := fun _ hx _ hy t h1 h2 => hb.covers t ⟨hx.1.1.trans h1,h2.trans_le hy.1.2⟩

theorem pathContact_part (hb : PartOn 0 L B) (hL : 0 ≤ L)
    (hd : ThinCover (pathContact W B L) D) : PartOn 0 L D where
  proper := fun e he => ⟨(hd.knots e he).2.1.1.1,(hd.knots e he).1,(hd.knots e he).2.2.1.2⟩
  sep := hd.sep
  covers := fun t ht => hd.covers _ (pathContact_left W hb hL)
    _ (pathContact_right W hb hL) t ht.1 ht.2

/-- Every partition collects all of the original interpolant energy,
without changing it when a knot moves across a bin boundary. -/
theorem mergeEnergy_part (W : ℝ → ℝ) (hb : PartOn 0 L B) (hL : 0 ≤ L)
    (hd : PartOn 0 L D) :
    ∑ e ∈ D, mergeEnergy B W e.1 e.2 = pathNoise W B := by
  have h0 : mergeEnergy B W 0 0 = 0 := by simp [mergeEnergy,binWeight]
  have he (e : ℝ × ℝ) :
      mergeEnergy B W e.1 e.2 = mergeEnergy B W 0 e.2 - mergeEnergy B W 0 e.1 :=
    eq_sub_iff_add_eq'.mpr (mergeEnergy_add B W _ _ _)
  simp_rw [he]
  rw [bin_telescope hd hL (mergeEnergy B W 0),h0,sub_zero,mergeEnergy_total hb]
  rfl

/-- Chord noise of any thinning is bounded by the energy of the original
curve. No nestedness of the two partitions is necessary. -/
theorem pathContact_noise (hb : PartOn 0 L B) (hL : 0 ≤ L)
    (hd : ThinCover (pathContact W B L) D) : pathNoise W D ≤ pathNoise W B := by
  have hp := pathContact_part hb hL hd
  rw [← mergeEnergy_part W hb hL hp]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨hu,hv,hw⟩ := hp.proper e he
  rw [(hd.knots e he).2.1.2,(hd.knots e he).2.2.2]
  exact mergeCurve_energy hb W hu hv hw

/-- Bound the optimum by the old noise plus the infimum over finite
covers of its contact set. -/
theorem pathBest_le_thinRaw (r : Bool) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hW : ContinuousOn W (Icc 0 L)) (hb : PartOn 0 L B) :
    pathBest r s W L ≤ pathNoise W B + thinRaw r s (pathContact W B L) := by
  apply sub_le_iff_le_add'.mp
  refine le_thinRaw (pathContact_compact hW B) fun D hd => ?_
  have h := pathBest_le r hs W (pathContact_part hb hL hd)
  rw [pathPay_eq] at h
  linarith [pathContact_noise hb hL hd]

/-- Upper comparison for both charges. The original partition already
covers the contacts, so its cube sum pays for the gap term. -/
theorem pathSandwich_upper (r : Bool) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hW : ContinuousOn W (Icc 0 L)) (hb : PartOn 0 L B) :
    pathBest r s W L ≤ pathPay false 0 W B + thinCost r s (pathContact W B L) := by
  have h0 := thinRaw_le (r := false) (s := 0) le_rfl (pathContact_cover W hb)
  rw [zero_mul,add_zero] at h0
  rw [pathPay_zero,thinCost]
  linarith only [h0,pathBest_le_thinRaw r hs hL hW hb]

/-- Lower comparison for both charges. Apply the same noise bound to
arbitrary unpriced thinnings before taking the infimum. -/
theorem pathSandwich_lower (r : Bool) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hW : ContinuousOn W (Icc 0 L)) (hb : PartOn 0 L B) :
    pathBest false 0 W L + thinCost r s (pathContact W B L) ≤ pathPay r s W B := by
  rw [pathPay_eq,thinCost]
  linarith only [thinRaw_le (r := r) hs (pathContact_cover W hb),
    pathBest_le_thinRaw false (s := 0) le_rfl hL hW hb]

/-- On a near-minimizer, comparisons with a second price use exactly the
same contact set, even if the two charging rules differ. -/
theorem pathSandwich_pair (r r' : Bool) {s' ε : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hL : 0 ≤ L)
    (hW : ContinuousOn W (Icc 0 L)) (hb : PartOn 0 L B)
    (hpay : pathPay r' s' W B ≤ pathBest r' s' W L + ε) :
    pathBest r s W L - pathBest false 0 W L ≤ pathBest r' s' W L - pathBest false 0 W L +
        ε + thinCost r s (pathContact W B L) ∧
    thinCost r' s' (pathContact W B L) ≤ pathBest r' s' W L - pathBest false 0 W L + ε := by
  have hf : pathPay false 0 W B ≤ pathPay r' s' W B := by
    rw [pathPay_zero,pathPay_eq]
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨by linarith only [hf,hpay,pathSandwich_upper r hs hL hW hb],
    by linarith only [hpay,pathSandwich_lower r' hs' hL hW hb]⟩

theorem pathBest_nonneg (r : Bool) (hs : 0 ≤ s) (W : ℝ → ℝ) (hL : 0 ≤ L) :
    0 ≤ pathBest r s W L := by
  have := pathPart_nonempty hL
  exact le_ciInf fun b => pathPay_nonneg r hs W b.2

theorem mergeEnergy_le_pay (r : Bool) (hs : 0 ≤ s) (W : ℝ → ℝ) (hb : PartOn 0 L B) :
    mergeEnergy B W 0 L ≤ pathPay r s W B := by
  rw [mergeEnergy_total hb,pathPay_eq]
  exact le_trans (le_add_of_nonneg_right (thinCubes_nonneg (pathContact_cover W hb)))
    (le_add_of_nonneg_right (by positivity))

theorem mergeLip_sum_le_pay (r : Bool) (hs : 0 ≤ s) (W : ℝ → ℝ)
    (hb : PartOn 0 L B) (N : ℕ) :
    ∑ i ∈ Finset.range N, mergeLip B W i ^ 2 ≤ 9 * N + 36 * pathPay r s W B := by
  apply (mergeLip_sum hb W N).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (show 0 ≤ s * thinCount r B by positivity)) (by norm_num))

end OracleCount.PseudoRegular
