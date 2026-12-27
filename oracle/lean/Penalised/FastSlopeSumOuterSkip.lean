module
public import Penalised.FastSlopeSumOuterFrame
import Mathlib.Tactic

/-! The local option to leave a microinterval free of knots. Its value
is a supremum over real cuts, with a measurable version under any
σ-finite sample law. See oracle/notes/response-profile.md, Count tests and
the all-long comparison, and oracle/notes/rare-exterior.md, A proxy for
all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterSkip
open MeasureTheory Real Set ShapeReplace SlopeSumMarked SlopeSumTrial SlopeSumBounds
  SlopeSumFit SlopeSumOffer OuterCode
open scoped Classical

variable {n k : ℕ} {f : ℝ → ℝ} {μ : Measure (Fin n → ℝ)} {D : Bins}
  {Y : Fin n → ℝ} {H : ℝ × ℝ → ℝ} {w x r y b α p v h L γ K u t δ q : ℝ}

def Fits (w x r y b : ℝ) (D : Bins) : Prop :=
  Feasible w x r D ∧ ∃ e ∈ D, e.1 ≤ y ∧ b ≤ e.2

def best (w x r y b α p v : ℝ) (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) :=
  sSup {z | ∃ D, Fits w x r y b D ∧ (∑ e ∈ D, marked α p Y H e)/v^α = z}

theorem Fits.no_knot (hD : Fits w x r y b D) (ht : t ∈ Ioo y b) : ¬ IsKnot D t := by
  obtain ⟨e,he,hl,hr⟩ := hD.2
  exact fun hk => (ht.2.trans_le hr).not_ge (hk e he (hl.trans_lt ht.1))

theorem fits_of_no_endpoint (hD : Feasible w x r D) (hy : x ≤ y) (hyb : y < b) (hb : b ≤ r)
    (h : ∀ e ∈ D, e.2 ∉ Ioo y b) : Fits w x r y b D := by
  obtain ⟨e,he,hye⟩ := hD.1.covers y ⟨hy,hyb.trans_le hb⟩
  exact ⟨hD,e,he,hye.1,le_of_not_gt fun hl => h e he ⟨hye.2,hl⟩⟩

theorem fits_of_no_knot (hD : Feasible w x r D) (hy : x ≤ y) (hyb : y < b) (hb : b ≤ r)
    (h : ∀ t ∈ Ioo y b, ¬ IsKnot D t) : Fits w x r y b D := by
  apply fits_of_no_endpoint hD hy hyb hb
  intro e he ht
  apply h e.2 ht
  intro d hd hlt
  rcases hD.1.sep d hd e he with rfl|h'|h'
  · exact le_rfl
  · exact h'.trans (hD.1.proper e he).2.1.le
  exact (hlt.not_ge h').elim

variable (J : Site n k f α γ w h L p u x)
include J

theorem tile_fits (hy : x ≤ y) (hb : b ≤ x+tileWidth h L) :
    Fits w x (x+tileWidth h L) y b {(x,x+tileWidth h L)} := by
  have hw : w ≤ x+tileWidth h L-x := by linarith only [J.legal,J.room,J.safe.width]
  exact ⟨Feasible.singleton J.safe.width hw,_,Finset.mem_singleton_self _,hy,hb⟩

theorem best_le (hy : x ≤ y) (hb : b ≤ x+tileWidth h L)
    (hbound : ∀ D, Fits w x (x+tileWidth h L) y b D → (∑ e ∈ D, marked α p Y H e)/v^α ≤ t) :
    best w x (x+tileWidth h L) y b α p v Y H ≤ t := by
  refine csSup_le ⟨_,_,tile_fits J hy hb,rfl⟩ ?_
  rintro _ ⟨D,hD,rfl⟩
  exact hbound D hD

theorem best_le_near (hy : x ≤ y) (hb : b ≤ x+tileWidth h L) (hv : 0 < v)
    (hD : Trial w x (x+tileWidth h L) δ (marked α p Y H) D) :
    best w x (x+tileWidth h L) y b α p v Y H ≤
      (∑ e ∈ D, marked α p Y H e)/v^α + δ/v^α := by
  rw [← add_div]
  exact best_le J hy hb fun F hF =>
    div_le_div_of_nonneg_right (hD.bound F hF.1) (rpow_pos_of_pos hv α).le

theorem le_best (hk : 0 ≤ K) (hv : 0 < v) (hD : Fits w x (x+tileWidth h L) y b D) :
    (∑ e ∈ D, marked α p Y (reward γ f h L K u q Y) e)/v^α ≤
      best w x (x+tileWidth h L) y b α p v Y (reward γ f h L K u q Y) := by
  refine le_csSup ⟨SlopeSumOffer.value f α γ w h L K p u q x Y / h / v^α,?_⟩ ⟨D,hD,rfl⟩
  rintro _ ⟨F,hF,rfl⟩
  exact div_le_div_of_nonneg_right
    ((le_div_iff₀' J.safe.small.1).mpr (SlopeSumOffer.above J hk q Y hF.1))
    (rpow_pos_of_pos hv α).le

theorem fits_meas (y b : ℝ) :
    MeasurableSet {c : Code | Fits w x (x+tileWidth h L) y b (decode c)} := by
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith only [J.safe.level]
  have ht : 0 < tileWidth h L := by unfold tileWidth; positivity
  refine (SlopeSumFree.feasible_meas ht w x).inter
    (exists_meas measurable_id (P := fun _ e => e.1 ≤ y ∧ b ≤ e.2) ?_)
  intro e he
  exact (measurableSet_le he.fst measurable_const).inter (measurableSet_le measurable_const he.snd)

theorem score_meas (K q : ℝ) :
    Measurable fun a : (Fin n → ℝ) × Code =>
      ∑ e ∈ decode a.2, marked α p a.1 (reward γ f h L K u q a.1) e := by
  simpa only [offer,mul_div_cancel_left₀ _ J.safe.small.1.ne'] using
    (SlopeSumOffer.code J.safe.cont J.safe.loss n α h L K p u q).div_const h

theorem best_aemeasurable [SFinite μ] (hk : 0 ≤ K) (hy : x ≤ y)
    (hb : b ≤ x+tileWidth h L) (hv : 0 < v) (q : ℝ) :
    AEMeasurable (fun Y => best w x (x+tileWidth h L) y b α p v Y (reward γ f h L K u q Y)) μ := by
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  let S := {a : (Fin n → ℝ) × Code | Fits w x (x+tileWidth h L) y b (decode a.2) ∧
    t < (∑ e ∈ decode a.2, marked α p a.1 (reward γ f h L K u q a.1) e)/v^α}
  have hS : MeasurableSet S := (measurable_snd (fits_meas J y b)).inter
    (measurableSet_lt measurable_const ((score_meas J K q).div_const _))
  have he : (fun Y => best w x (x+tileWidth h L) y b α p v Y (reward γ f h L K u q Y)) ⁻¹'
      Ioi t = {Y | ∃ c, (Y,c) ∈ S} := by
    ext Y
    change t < best _ _ _ _ _ _ _ _ _ _ ↔ _
    constructor
    · intro h
      by_contra hn
      refine h.not_ge (best_le J hy hb ?_)
      intro D hD
      exact le_of_not_gt fun ht => hn ⟨encode D,by simpa [S] using And.intro hD ht⟩
    rintro ⟨c,hc,ht⟩
    exact ht.trans_le (le_best J hk hv hc)
  rw [he]
  exact ScanWinMeas.projects S hS

theorem best_modification [SFinite μ] (hk : 0 ≤ K) (hy : x ≤ y)
    (hb : b ≤ x+tileWidth h L) (hv : 0 < v) (q : ℝ) :
    ∃ F : (Fin n → ℝ) → ℝ, Measurable F ∧
      (fun Y => best w x (x+tileWidth h L) y b α p v Y (reward γ f h L K u q Y)) =ᵐ[μ] F := by
  have hm := best_aemeasurable (μ := μ) J hk hy hb hv q
  exact ⟨hm.mk _,hm.measurable_mk,hm.ae_eq_mk⟩

theorem skip_modification {Ξ : Type*} [MeasurableSpace Ξ] {X : Ξ → Fin n → ℝ}
    (ν : Measure Ξ) [SFinite ν] (hX : Measurable X) (hk : 0 ≤ K) (hy : x ≤ y)
    (hb : b ≤ x+tileWidth h L) (hv : 0 < v) (q : ℝ) :
    ∃ s : Ξ → ℝ, Measurable s ∧
      (fun i => best w x (x+tileWidth h L) y b α p v (X i) (reward γ f h L K u q (X i))) =ᵐ[ν] s := by
  obtain ⟨F,hF,he⟩ := best_modification (μ := ν.map X) J hk hy hb hv q
  exact ⟨F ∘ X,hF.comp hX,ae_of_ae_map hX.aemeasurable he⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterSkip
