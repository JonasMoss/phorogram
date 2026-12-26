module
public import Penalised.GlueLimit
import Mathlib.Tactic

/-! The full fixed interior patch, with no auxiliary block parameter in the limit. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {a b c p ε η : ℝ} {w δ : ℕ → ℝ}

theorem patch_risk_limit (hf : H1Density f) (ha : 0<a) (hab : a<b) (hb : b<1)
    (hpos : ∀ y ∈ Icc a b, 0 < f y) (hc : 0<c) (hp : 0≤p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hd : Tendsto (fun n => w n * δ n) atTop (𝓝 0))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | ¬PatchRiskOK f X (w n) p (δ n) a b (patchLoss f a b c p/c) ε} ≤ η := by
  obtain ⟨z,hbz,hz,hpos',hl⟩ := patch_extend hf ha hab.le hb hpos hc hp (half_pos he)
  have haz := (hab.trans hbz).le
  have hu := glued_grid_limit hf ha hab.le hb hpos hc hp hw hd (half_pos he) (half_pos hη)
  have hv := glued_grid_limit hf ha haz hz hpos' hc hp hw hd (half_pos he) (half_pos hη)
  obtain ⟨J,hj,h1,h2⟩ := ((eventually_gt_atTop 0).and (hu.and hv)).exists
  have hcov := (grid_cover haz hc hj hw).2 b ⟨hab,hbz⟩
  filter_upwards [h1,h2,hcov,width_window hc zero_lt_one hw] with n hn hn' hcov' hw'
  obtain ⟨i,_,hi⟩ := hcov'
  have hw₀ := hw'.2.1
  let u := gridStart a (w n) J (gridCount a b (w n) J)
  let v := gridStart a (w n) J (gridCount a z (w n) J)
  have h₁ : a ≤ u ∧ u ≤ b := gridStart_bounds hab.le hw₀ hj le_rfl
  have h₂ : v ≤ 1 := (gridStart_bounds haz hw₀ hj le_rfl).2.trans hz.le
  have h₃ : b ≤ v := by
    refine hi.trans ?_
    have hi' : (i.val:ℝ)+1 ≤ gridCount a z (w n) J := by exact_mod_cast i.isLt
    change gridStart a (w n) J i.val + w n*J ≤ _
    unfold v gridStart
    linarith [mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ w n*J)]
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine le_trans ?_ ((add_le_add hn hn').trans_eq (add_halves η))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro X hbad
  by_contra hno
  obtain ⟨hu',hv'⟩ := not_or.mp hno
  simp only [mem_ofPred_eq,not_not] at hu' hv'
  apply hbad
  intro B hB
  have hmono (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      (n:ℝ)^(2/3:ℝ)*(∫ y in a..s, (f y - histogram X B y)^2) ≤
      (n:ℝ)^(2/3:ℝ)*(∫ y in a..t, (f y - histogram X B y)^2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine intervalIntegral.integral_mono_interval le_rfl hs hst
      (ae_of_all _ (fun _ => sq_nonneg _)) ((glue_patch_int hf hB.valid.1 X).mono_set ?_)
    rw [uIcc_of_le (hs.trans hst),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha.le ht
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (hu' B hB)).1,hmono u b h₁.1 h₁.2 hb.le,he]
  · linarith only [(abs_le.mp (hv' B hB)).2,hmono b v hab.le h₃ h₂,hl]

end OracleCount.Penalised.Local
