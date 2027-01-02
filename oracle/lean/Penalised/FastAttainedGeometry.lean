module
public import Penalised.FastLocatePrice
public import Penalised.FastGeometry
import Mathlib.Tactic

/-! The empirical score geometry from the finite slope and flat decomposition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedGeometry
open Real MeasureTheory Set Filter Topology MarkedBase MarkedPieces LocateVariation Bias
open scoped Classical

variable {f : ℝ → ℝ} {D S : Bins} {b U α γ : ℝ}
open scoped NNReal

theorem steep (P : Conditions f D S b U) (hs : S.Nonempty) :
    ∃ a > (0:ℝ), ∀ e ∈ S, ∀ x ∈ Ioo e.1 e.2,
      HasDerivAt (ext f) (LocateProfile.slope f x) x ∧ a^2 ≤ LocateProfile.slope f x ^ 2 := by
  have hab (e) (he : e ∈ S) : ∃ a > (0:ℝ), ∀ x ∈ Ioo e.1 e.2,
      HasDerivAt (ext f) (LocateProfile.slope f x) x ∧ a^2 ≤ LocateProfile.slope f x ^ 2 := by
    obtain ⟨F,a,_,_,_,ha,_,_,_,H⟩ := P.slope e he
    refine ⟨a,ha,fun x hx => ?_⟩
    rw [LocateProfile.interior (P.partition.proper _ (P.subset he)) hx,(H.deriv x hx).deriv]
    refine ⟨H.ext_deriv x hx,?_⟩
    rw [sq_le_sq,abs_of_pos ha]
    exact H.steep x (Ioo_subset_Icc_self hx)
  choose! a ha h using hab
  obtain ⟨p,hp,hm⟩ := S.exists_min_image a hs
  refine ⟨a p,ha p hp,fun e he x hx => ?_⟩
  exact ⟨(h e he x hx).1,(pow_le_pow_left₀ (ha p hp).le (hm e he) 2).trans (h e he x hx).2⟩

theorem geometry (hf : H1Density f) (P : Conditions f D S b U) (hs : S.Nonempty) (ha : 0 ≤ α) :
    ∃ K H Z, Geometry (ext f) α K H Z := by
  obtain ⟨T,H⟩ := model hf P
  obtain ⟨a,ha',hsteep⟩ := steep P hs
  have hc := H.dens.cont.continuousOn.rpow_const (p := α-1)
    (fun x hx => Or.inl (H.positive x hx).ne')
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨R,hR,hr⟩ := curvature_cap P.pos H.ordered α
  let K : ℝ≥0 := ⟨2*R,by positivity⟩
  have hp : LipschitzOnWith K (psi α) (Icc b U) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun y => 2*y^(α-1))
      (fun y hy => (psi_deriv ha (P.pos.trans_le hy.1)).hasDerivWithinAt) ?_
    intro y hy
    have hy' := P.pos.trans_le hy.1
    change ‖2*y^(α-1)‖ ≤ 2*R
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hr _ hy) (by norm_num)
  have hl : LipschitzOnWith ⟨T,H.nn⟩ (ext f) (Icc 0 1) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact H.lip y hy z hz
  have hv := hp.comp hl (fun y hy => ⟨P.lower y hy,P.upper y hy⟩)
  refine ⟨_,_,D.image Prod.snd,geometry_of_slopes (g := LocateProfile.slope f)
    H.dens.cont ha (rpow_pos_of_pos (H.positive x hx) (α-1)) ha' H.positive
    (fun _ hy => hmin hy) hv ?_⟩
  intro e he hz
  obtain ⟨p,hp',hl',hr'⟩ := P.partition.covers e.1 ⟨he.1,he.2.1.trans_le he.2.2⟩
  have hu : e.2 ≤ p.2 := by
    by_contra! h
    have hm : p.2 ∈ interiorCuts (D.image Prod.snd) e :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hp',rfl⟩,hr',h⟩
    rw [hz] at hm
    exact Finset.notMem_empty _ hm
  by_cases hm : p ∈ S
  · exact Or.inr fun y hy => hsteep p hm y (Ioo_subset_Ioo hl' hu hy)
  exact Or.inl fun y hy => P.flat p hp' hm y (Icc_subset_Icc hl' hu hy)
    e.1 ⟨hl',hr'.le⟩

end OracleCount.Penalised.Extreme.Fast.AttainedGeometry
