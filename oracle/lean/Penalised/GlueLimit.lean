module
public import Penalised.GlueRepair
public import Penalised.GlueSum
public import Penalised.GlueExtend
import Mathlib.Tactic

/-! Loss of the original unrestricted near-maximiser on the complete grid. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {a b c p ε η : ℝ} {w δ : ℕ → ℝ}

def PatchRiskOK {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (w p δ a b L ε : ℝ) :=
  ∀ B, NearMax w δ (lsScore X p) B →
    |(n:ℝ)^(2/3:ℝ)*(∫ t in a..b, (f t - histogram X B t)^2) - L| ≤ ε

theorem glued_grid_limit (hf : H1Density f) (ha : 0<a) (hab : a≤b) (hb : b<1)
    (hpos : ∀ y ∈ Icc a b, 0 < f y) (hc : 0<c) (hp : 0≤p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hd : Tendsto (fun n => w n * δ n) atTop (𝓝 0))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | ¬PatchRiskOK f X (w n) p (δ n) a (gridStart a (w n) J (gridCount a b (w n) J))
        (patchLoss f a b c p/c) ε} ≤ η := by
  have hcont : ContinuousOn f (Icc a b) := hf.ac.continuousOn.mono (by
    rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.le hb.le)
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  obtain ⟨τ,ht,ht'⟩ := risk_of_fitDistSq (patchLoss f a b c p/c) he
  obtain ⟨d,hdd,hlim⟩ := block_risk_limit hf ha.le hb.le hc hp (hpos y hy) hw ht (half_pos hη)
  let ρ := min d (τ*c/2)
  have H := boundary_insertion_limit hf hc hp hw hd (by unfold ρ; positivity : 0 < ρ) (half_pos hη)
  filter_upwards [hlim,H,eventually_gt_atTop 0] with J hJ hR hj
  let x := fun n => patchGrid a b (w n) J
  have hx : CoversPatch a b w J x := grid_cover hab hc hj hw
  have hx' : PositiveCover f a b (f y) w J x := by
    refine ⟨hx,?_⟩
    filter_upwards [hx.1,width_window hc zero_lt_one hw] with n hg hn i
    have := hn.2.1
    exact hm ⟨hg.1 i,(le_add_of_nonneg_right (by positivity : 0 ≤ w n*J)).trans (hg.2.1 i)⟩
  filter_upwards [hJ hx',hR,width_window hc (lt_min ha (sub_pos.mpr hb)) hw] with n h1 h2 hn
  have hw' := hn.2.1
  obtain ⟨wa,wb⟩ := le_min_iff.mp hn.2.2.1
  obtain ⟨Z,hz,h⟩ := grid_family hab hw' wa wb hj
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine le_trans ?_ ((add_le_add h1 (h2 Z hz)).trans_eq (add_halves η))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro X hbad
  by_contra hno
  obtain ⟨hr,hrep⟩ := not_or.mp hno
  simp only [mem_ofPred_eq,not_not] at hr hrep
  apply hbad
  intro B hB
  obtain ⟨D,l,hD,hZ,hl,hmax,hdist⟩ := repair_restrict h hw' hc hn.2.2.2.1 hn.2.2.2.2.2
    (min_le_left d (τ*c/2)) (min_le_right _ _) hrep hB
  have near := (blockMax_iff hf hw' h.left h.right).mp hmax
  rw [mul_div_cancel₀ _ hw'.ne'] at near
  have risk := hr l near
  obtain ⟨hu,hv⟩ := gridStart_bounds hab hw' hj (le_refl (gridCount a b (w n) J))
  apply ht' hf hB.valid.1 hD.1 ha.le hu (hv.trans hb.le) (by positivity) hdist
  rw [← grid_blockISE X hf hw' hj ha.le hab hb.le h hD hZ hl]
  exact risk

end OracleCount.Penalised.Local
