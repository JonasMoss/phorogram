module
public import Penalised.FastAttainedSmooth
import Mathlib.Tactic

/-! A valid comparator layout on the original pieces, with zero increments precisely on flats. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedLayout
open Real MeasureTheory Set Filter Topology MarkedBase MarkedPieces LocateVariation Bias
open scoped Classical

variable {f : ℝ → ℝ} {D S : Bins} {b U α γ : ℝ}

theorem layout (hf : H1Density f) (P : Conditions f D S b U) (hs : S.Nonempty) (α : ℝ) :
    ∃ a A k, Layout (ext f) (LocateProfile.slope f) α a A D k := by
  obtain ⟨C,hC,H⟩ := LocateProfile.regular hf P (le_refl 0)
  let v := speed (ext f) (LocateProfile.slope f)
  have eq : Bias.profile (ext f) (LocateProfile.slope f) 0 = v := by
    ext x
    simp [Bias.profile,v,speed]
  have hi : IntervalIntegrable v volume 0 1 := eq ▸ H.integ
  have hb : ∀ x ∈ Icc (0:ℝ) 1, v x ≤ C := by rw [← eq]; exact H.bound
  obtain ⟨s,hsp,hst⟩ := AttainedGeometry.steep P hs
  obtain ⟨p₀,h₀,hmin⟩ := D.exists_min_image (fun p => p.2-p.1) (hs.mono P.subset)
  have hU := P.pos.trans_le ((P.lower 0 ⟨le_rfl,zero_le_one⟩).trans
    (P.upper 0 ⟨le_rfl,zero_le_one⟩))
  let a := min (p₀.2-p₀.1) ((s^2/U)^((1:ℝ)/3))
  have ha : 0 < a := lt_min (sub_pos.mpr (P.partition.proper _ h₀).2.1) (by positivity)
  have hbounds (p) (hp : p ∈ S) (e : Bias.Cell) (he : Subcell e p) :
      a*(e.2-e.1) ≤ inc v e ∧ inc v e ≤ (C+1)*(e.2-e.1) := by
    have hm := P.partition.proper _ (P.subset hp)
    have sub := (Icc_subset_Icc he.1 he.2.2).trans (Icc_subset_Icc hm.1 hm.2.2)
    have he' := hi.mono_set (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
      rw [uIcc_of_le he.2.1.le,uIcc_of_le zero_le_one]; exact sub)
    have hlo (x) (hx : x ∈ Ioo e.1 e.2) : a ≤ v x := by
      have hx' := sub (Ioo_subset_Icc_self hx)
      exact (min_le_right ..).trans (rpow_le_rpow (by positivity)
        (div_le_div₀ (sq_nonneg _) (hst p hp x (Ioo_subset_Ioo he.1 he.2.2 hx)).2
          (H.pos x hx') (P.upper x hx')) (by norm_num))
    have hhi (x) (hx : x ∈ Ioo e.1 e.2) : v x ≤ C+1 :=
      (hb x (sub (Ioo_subset_Icc_self hx))).trans (le_add_of_nonneg_right zero_le_one)
    constructor
    · simpa only [inc,intervalIntegral.integral_const,smul_eq_mul,mul_comm a] using
        intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le intervalIntegrable_const he' hlo
    simpa only [inc,intervalIntegral.integral_const,smul_eq_mul,mul_comm (C+1)] using
      intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le he' intervalIntegrable_const hhi
  obtain ⟨k,hk⟩ := AttainedSmooth.smooth hf P hs α
  refine ⟨a,C+1,k,ha,by positivity,⟨P.partition,fun p hp =>
    (min_le_left ..).trans (hmin p hp)⟩,hi,?_,?_⟩
  · intro p hp
    by_cases h : p ∈ S
    · exact Or.inr (hbounds p h)
    left
    have ht := (P.partition.proper p hp).2.1
    have hx : inc v p = ∫ _x in p.1..p.2, (0:ℝ) := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le ht.le]
      intro x hx
      simp [v,speed,(LocateProfile.on_flat P hp h hx).2]
    exact hx.trans (by simp)
  filter_upwards [hk] with l hl p hp e he ht
  apply hl p hp e he
  refine ht.imp_left fun hz h => ?_
  have hp' := (P.partition.proper p hp).2.1
  exact (mul_pos ha (sub_pos.mpr hp')).trans_le
    (hbounds p h p ⟨le_rfl,hp',le_rfl⟩).1 |>.ne hz.symm

end OracleCount.Penalised.Extreme.Fast.AttainedLayout
