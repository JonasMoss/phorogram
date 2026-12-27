module
public import Penalised.FastSlopeSumReduction
import Mathlib.Tactic

/-! Comparison of squared scan scores on any real-cut refinement. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRefine
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

def credit (f : ℝ → ℝ) (Y : Fin n → ℝ) (z : ℝ) (e : ℝ × ℝ) :=
  2*z*(n:ℝ)*sampleMass Y e.1 e.2 -
    (2*z+z^2)*(n:ℝ)*(prim f e.2 - prim f e.1)

theorem identity (hf : Dens f g) (hs : Slopes f l U) (hl : 0 < l) (hn : 2 ≤ n)
    (he : Bias.Inside e) (Y : Fin n → ℝ) (z : ℝ) :
    ShapePacking.square (densLaw f) Y e = credit f Y z e +
      (score (densLaw f) (Ico e.1 e.2) Y -
        z * √(mean (densLaw f) n (Ico e.1 e.2)))^2 := by
  obtain ⟨ha,ht,hb⟩ := he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM : 0 < mean (densLaw f) n (Ico e.1 e.2) := by
    rw [mass_eq hf hn ha ht.le hb]
    exact mul_pos hn' ((mul_pos hl (sub_pos.mpr ht)).trans_le (hs _ _ ha ht.le hb).1)
  have hc : score (densLaw f) (Ico e.1 e.2) Y *
      √(mean (densLaw f) n (Ico e.1 e.2)) =
        count (Ico e.1 e.2) Y - mean (densLaw f) n (Ico e.1 e.2) :=
    div_mul_cancel₀ _ (sqrt_pos_of_pos hM).ne'
  have hm := (div_eq_iff hn'.ne').mp (count_Ico Y e.1 e.2)
  unfold ShapePacking.square credit
  rw [sub_sq,mul_pow,sq_sqrt hM.le]
  rw [mass_eq hf hn ha ht.le hb] at hc ⊢
  linarith only [congrArg (fun a => 2*z*a) hc,congrArg (fun a => 2*z*a) hm]

theorem refinement (hf : Dens f g) (hs : Slopes f l U) (hl : 0 < l) (hn : 2 ≤ n)
    (he : Bias.Inside e) (hd : Piece e.1 e.2 D) (Y : Fin n → ℝ) :
    ShapePacking.square (densLaw f) Y e ≤ ∑ d ∈ D, ShapePacking.square (densLaw f) Y d := by
  obtain ⟨ha,ht,hb⟩ := he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM : 0 < mean (densLaw f) n (Ico e.1 e.2) := by
    rw [mass_eq hf hn ha ht.le hb]
    exact mul_pos hn' ((mul_pos hl (sub_pos.mpr ht)).trans_le (hs _ _ ha ht.le hb).1)
  let z := score (densLaw f) (Ico e.1 e.2) Y / √(mean (densLaw f) n (Ico e.1 e.2))
  have hq := identity hf hs hl hn (show Bias.Inside e from ⟨ha,ht,hb⟩) Y z
  rw [show z * _ = _ from div_mul_cancel₀ _ (sqrt_pos_of_pos hM).ne',sub_self,
    zero_pow (by decide : 2 ≠ 0),add_zero] at hq
  have hc : (∑ d ∈ D, credit f Y z d) = credit f Y z e := by
    unfold credit
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,ShapePatch.sum_mass hd ht,
      ShapePatch.sum_sub hd ht]
  rw [hq,← hc]
  refine Finset.sum_le_sum fun d hd' => ?_
  obtain ⟨h₁,h₂,h₃⟩ := hd.proper d hd'
  rw [identity hf hs hl hn (show Bias.Inside d from ⟨ha.trans h₁,h₂,h₃.trans hb⟩) Y z]
  exact le_add_of_nonneg_right (sq_nonneg _)


theorem patch (hw : 0 < w) (hu : 4*w ≤ u) (he : w ≤ e.2-e.1) :
    ∃ D, Feasible w e.1 e.2 D ∧ (∀ d ∈ D, d.2-d.1 ≤ u) ∧
      (D.card:ℝ) ≤ 1+4*(e.2-e.1)/u := by
  have hp : 0 < u := by linarith
  have hl := hw.trans_le he
  rcases le_or_gt (e.2-e.1) u with he'|he'
  · refine ⟨_,Feasible.singleton hw he,?_,?_⟩
    · simpa using he'
    simp only [Finset.card_singleton,Nat.cast_one,le_add_iff_nonneg_right]
    positivity
  have ht := half_pos hp
  obtain ⟨D,hD⟩ := WienerHorizon.fill (T := (e.2-e.1)/(u/2))
    ((one_le_div ht).mpr (by linarith))
  let C := SlopeBlockPatch.cells e.1 (u/2) 1 D
  have hp' : Piece e.1 e.2 C := by
    simpa only [SlopeBlockModel.coord,mul_one,mul_zero,add_zero,mul_div_cancel₀ _ ht.ne',
      add_sub_cancel] using SlopeBlockPatch.piece hD.1 ht zero_lt_one e.1
  have hw' (d) (hd : d ∈ C) : u/4 ≤ d.2-d.1 ∧ d.2-d.1 ≤ u := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    change u/4 ≤ SlopeBlockModel.coord e.1 (u/2) 1 a.2 - SlopeBlockModel.coord e.1 (u/2) 1 a.1 ∧
      SlopeBlockModel.coord e.1 (u/2) 1 a.2 - SlopeBlockModel.coord e.1 (u/2) 1 a.1 ≤ u
    rw [SlopeBlockModel.length_eq,mul_one]
    obtain ⟨h₁,h₂⟩ := hD.2 _ ha
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_le_mul_of_nonneg_left h₂ hp.le]
  refine ⟨C,⟨hp',fun d hd => le_trans (by linarith) (hw' d hd).1⟩,
    fun d hd => (hw' d hd).2,?_⟩
  have hi := Finset.sum_le_sum fun d hd => (hw' d hd).1
  rw [Finset.sum_const,nsmul_eq_mul,ShapePatch.sum_length hp' (sub_pos.mp hl)] at hi
  exact (le_div_iff₀ hp).mpr (by linarith) |>.trans (le_add_of_nonneg_left zero_le_one)

theorem per_interval (hf : Dens f g) (hs : Slopes f l U) (hl : 0 < l) (hn : 2 ≤ n)
    (hw : 0 < w) (hu : 4*w ≤ u) (hT : 0 ≤ T)
    (hi : Bias.Inside e) (he : w ≤ e.2-e.1) (Y : Fin n → ℝ) :
    ∃ D, Feasible w e.1 e.2 D ∧ (∀ d ∈ D, d.2-d.1 ≤ u) ∧
      max (ShapePacking.square (densLaw f) Y e-T) 0 ≤
        (∑ d ∈ D, max (ShapePacking.square (densLaw f) Y d-T) 0) + (e.2-e.1)*(4*T/u) := by
  obtain ⟨D,hD,hx,hc⟩ := patch hw hu he
  refine ⟨D,hD,hx,max_le ?_ ?_⟩
  · have hh := Finset.sum_le_sum (s := D) fun d _ =>
      le_max_left (ShapePacking.square (densLaw f) Y d-T) 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hh
    simp only [div_eq_mul_inv] at hc ⊢
    linarith only [hh,refinement hf hs hl hn hi hD.1 Y,mul_le_mul_of_nonneg_right hc hT]
  have := hw.trans_le he
  have : 0 < u := by linarith
  exact add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right ..) (by positivity)

end OracleCount.Penalised.Extreme.Fast.SlopeSumRefine
