module
public import Penalised.FastAttainedLayout
public import Penalised.FastSubMean
import Mathlib.Tactic

/-! Construct the first-order selection model from the same assumptions as the short-risk theorem. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedModel
open Real MeasureTheory Set Filter Topology MarkedBase MarkedPieces LocateVariation
open scoped Classical

variable {f : ℝ → ℝ} {D S : Bins} {b U α γ : ℝ}

theorem build (hf : H1Density f) (P : Conditions f D S b U) (hs : S.Nonempty) (ha : 0 ≤ α) :
    Nonempty (Model (ext f) (LocateProfile.slope f) α
      (LocateProfile.root * LocateLong.target f α S)) := by
  obtain ⟨T,H⟩ := model hf P
  obtain ⟨J,hj,hpow⟩ := LocatePenalty.lipschitz P.pos U α
  obtain ⟨C,hC,hr⟩ := LocateProfile.regular hf P ha
  obtain ⟨k,hk⟩ := LocateVariation.modulus hf P α
  obtain ⟨a,A,m,hl⟩ := AttainedLayout.layout hf P hs α
  have hb := P.pos
  have hu := hb.trans_le H.ordered
  have hm (x) (hx : x ∈ Icc (0:ℝ) 1) : ext f x ∈ Icc (b/2) (2*U) :=
    ⟨(half_le_self hb.le).trans (P.lower _ hx),(P.upper _ hx).trans (by linarith)⟩
  refine ⟨⟨H.dens,ha,(LocateProfile.identity hf P ha).symm,
    mul_pos (by unfold LocateProfile.root; positivity) (LocatePrice.positive P hs α),
    b,U,b^α,U^α,J*T,C,hb,hu,by positivity,by positivity,mul_nonneg hj H.nn,hC,H.slopes,
    fun x hx => ⟨rpow_le_rpow hb.le (P.lower x hx) ha,hr.weight x hx⟩,?_,hr,
    AttainedGeometry.geometry hf P hs ha,⟨_,k,hk⟩,⟨a,A,D,m,hl⟩⟩⟩
  intro x y hx hxy hy
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hxy,hy⟩
  refine (hpow _ (hm x hx') _ (hm y hy')).trans ?_
  rw [mul_assoc,← abs_of_nonneg (sub_nonneg.mpr hxy),abs_sub_comm y]
  exact mul_le_mul_of_nonneg_left (H.lip x hx' y hy') hj

theorem allocation_eq (hf : H1Density f) (P : Conditions f D S b U) (hg : 0 ≤ γ) :
    allocation (ext f) (LocateProfile.slope f) γ = LocateLong.target f γ S := by
  rw [allocation,LocateProfile.identity hf P hg,rpow_neg (by norm_num),← mul_assoc,LocateProfile.root,
    inv_mul_cancel₀ (by positivity),one_mul]

end OracleCount.Penalised.Extreme.Fast.AttainedModel
