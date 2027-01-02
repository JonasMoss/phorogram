module
public import Penalised.FastShapeInterface
public import Penalised.FastShapeSwap
public import Penalised.FastOuterSkip
import Mathlib.Tactic

/-! Deleting the mark of a collapsed cut for the exterior comparison.
Keep its left endpoint and absorb the short into the right long. Subtract
the tangent at the empirical height of the right long, so that the only
positive residual to estimate is the one on the original short. All
endpoints can depend on the sample and the short may cross a tile edge. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterDelete
open Real Set ShapeReplace ShapeIsolate ScanPower ShapeInterface

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {f g : ℝ → ℝ}
  {α z b U w h L p q M R C t u A B v : ℝ}

/-- Coefficient in the original units of the criterion. -/
def coeff (α U C : ℝ) := (2*U)^α * (|C|+7)

private theorem single (α z v : ℝ) (X : Fin n → ℝ) (l r : ℝ) :
    criterion α z X {(l,r)} / v^α = actual α z v X l r := by
  rw [← sum_actual,Finset.sum_singleton]

private theorem pair (hw : 0 < w) (ht : w ≤ u-t) (hu : w ≤ B-u) (α z v : ℝ)
    (X : Fin n → ℝ) :
    criterion α z X {(t,u),(u,B)} / v^α = actual α z v X t u + actual α z v X u B := by
  rw [← Finset.singleton_union,criterion_append (Feasible.singleton hw ht).1
    (Feasible.singleton hw hu).1,add_div,single,single]

section Estimate
variable (S : ShapeIsolate.Setup f g X α z b U w h L p q M R C)
include S

theorem log_ge : 1 ≤ log L := by
  have hL := S.calibrated.level
  exact (le_log_iff_exp_le (by linarith : 0 < L)).mpr (exp_one_lt_three.le.trans (by linarith))

theorem loss_nonneg : 0 ≤ coeff α U C * log L := by
  have hU : 0 < U := by
    have ht := S.slope 0 1 le_rfl zero_le_one le_rfl
    linarith only [ht.1,ht.2,S.pos]
  exact mul_nonneg (by unfold coeff; positivity) (zero_le_one.trans (log_ge S))

theorem merge_criterion (hz : L ≤ z) (hp : p ≤ t) (hq : B ≤ q)
    (ht : w ≤ u-t) (hu : w ≤ B-u) (hs : u-t ≤ h/L^6)
    (hl : ShapeResidual.cutoff b M*h ≤ B-u) :
    criterion α z X {(t,u),(u,B)} ≤ criterion α z X {(t,B)} + coeff α U C * log L := by
  have htu := sub_pos.mp (S.width.trans_le ht)
  have hub := sub_pos.mp (S.width.trans_le hu)
  have hpu := hp.trans htu.le
  have huq := hub.le.trans hq
  let a := sampleHeight X u B
  have ref : ShapeIsolate.Ref f p q b M h a := S.empirical hpu hu hq hl
  have ha := (half_pos S.pos).trans_le ref.lower
  have haU : a ≤ 2*U := (S.good.heights _ _ (S.left.trans hpu) (hq.trans S.right) hu).2.2.2
  have hsharp := S.good.sharp.2 t u hp huq ht ((sub_le_sub huq hp).trans S.span)
  have hsmall := ShapeResidual.tiny S.calibrated S.power S.pos S.width S.good.heights
    S.dens S.slope (S.left.trans hp) (huq.trans S.right) ht ref.lower
    (zero_le_one.trans S.factor) (ref.close t u hp htu huq) S.price_pos
    (by linarith only [hsharp,S.good.small,S.calibrated.level]) hs
  have hright := ShapeMerge.anchor_zero ha hub (X := X) rfl α z
  have hmerged := S.lower ref hp hq (by linarith only [hu,htu])
  have hlog := log_ge S
  have hl₀ := zero_le_one.trans hlog
  have hnorm :
      (criterion α z X {(t,u),(u,B)} - criterion α z X {(t,B)}) / a^α ≤
        (|C|+7)*log L := by
    rw [sub_div,pair S.width ht hu,single]
    unfold ShapeMerge.cost at hsmall hright hmerged
    linarith only [hsmall,hright,hmerged,hsharp,affine_split α z a X htu.le hub.le,
      hz,hlog,mul_le_mul_of_nonneg_right (le_abs_self C) hl₀]
  have he := (div_le_iff₀ (rpow_pos_of_pos ha α)).mp hnorm
  apply sub_le_iff_le_add'.mp
  calc
    _ ≤ _ := he
    _ ≤ (|C|+7)*log L * (2*U)^α :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow ha.le haU S.power) (by positivity)
    _ = _ := by unfold coeff; ring

/-- The same comparison in any positive reference units. -/
theorem merge_actual (hz : L ≤ z) (hp : p ≤ t) (hq : B ≤ q)
    (ht : w ≤ u-t) (hu : w ≤ B-u) (hs : u-t ≤ h/L^6)
    (hl : ShapeResidual.cutoff b M*h ≤ B-u) (hv : 0 < v) :
    actual α z v X t u + actual α z v X u B ≤
      actual α z v X t B + coeff α U C * log L / v^α := by
  have he := div_le_div_of_nonneg_right (merge_criterion S hz hp hq ht hu hs hl)
    (rpow_pos_of_pos hv α).le
  rwa [pair S.width ht hu,add_div,single] at he

/-- Retaining the left long leaves the same bound on the whole interface,
including an unmarked interface. -/
theorem cut_value (hz : L ≤ z) (hp : p ≤ t) (hq : B ≤ q)
    (hd : Valid w D) (c : Cut D (h/L^6) A t u B)
    (hl : ShapeResidual.cutoff b M*h ≤ B-u) (hv : 0 < v) :
    ShapeSwap.value α z v X A B t u ≤
      ShapeSwap.value α z v X A B t t + coeff α U C * log L / v^α := by
  by_cases he : u = t
  · subst u
    exact le_add_of_nonneg_right (div_nonneg (loss_nonneg S) (rpow_pos_of_pos hv _).le)
  obtain ⟨hm,hs⟩ := c.short he
  have hg := merge_actual S hz hp hq (hd.2 _ hm) (hd.2 _ c.2.1) hs hl hv
  simp only [ShapeSwap.value,ite_eq_right he,ite_true,add_zero]
  linarith only [hg]


/-- Deleting a selected mark preserves validity and all bins outside
the short and its right neighbour. -/
theorem merge_global (hz : L ≤ z) (hp : p ≤ t) (hq : B ≤ q)
    (hd : Valid w D) (ht : (t,u) ∈ D) (hu : (u,B) ∈ D) (hs : u-t ≤ h/L^6)
    (hl : ShapeResidual.cutoff b M*h ≤ B-u) :
    let E := (D \ {(t,u),(u,B)}) ∪ {(t,B)}
    Valid w E ∧ (t,B) ∈ E ∧ criterion α z X D ≤ criterion α z X E + coeff α U C * log L := by
  have hw : w ≤ u-t := hd.2 _ ht
  have hw' : w ≤ B-u := hd.2 _ hu
  have htu := sub_pos.mp (S.width.trans_le hw)
  have hub := sub_pos.mp (S.width.trans_le hw')
  have sub : {(t,u),(u,B)} ⊆ D :=
    Finset.insert_subset_iff.mpr ⟨ht,Finset.singleton_subset_iff.mpr hu⟩
  have old : Piece t B {(t,u),(u,B)} := by
    rw [← Finset.singleton_union]
    exact (Feasible.singleton S.width hw).1.append (Feasible.singleton S.width hw').1
      htu.le hub.le
  have new := Feasible.singleton S.width (show w ≤ B-t by linarith only [hw',htu])
  refine ⟨replace_valid hd sub old new,Finset.mem_union_right _ (Finset.mem_singleton_self _),?_⟩
  linarith only [criterion_change hd sub old new.1 α z X,merge_criterion S hz hp hq hw hw' hs hl]

variable {δ K y y' : ℝ}

/-- A cut selected in the buffered region, with a possible mark crossing
the right edge. The shape event supplies the anchor length and location. -/
theorem buffered_cut (hz : L ≤ z) (hd : Valid w D)
    (shape : ShapeIsolate.Shape f X D p q h L R δ z K)
    (hcut : h/L^6 < δ*h) (hδ : ShapeResidual.cutoff b M ≤ δ)
    (c : Cut D (h/L^6) A t u B) (hp : p ≤ t-32*(R*h)) (hq : t+32*(R*h) ≤ q)
    (hv : 0 < v) :
    ShapeSwap.value α z v X A B t u ≤
      ShapeSwap.value α z v X A B t t + coeff α U C * log L / v^α := by
  by_cases he : u = t
  · subst u
    exact le_add_of_nonneg_right (div_nonneg (loss_nonneg S) (rpow_pos_of_pos hv _).le)
  obtain ⟨hm,hs⟩ := c.short he
  obtain ⟨hA,htu,_⟩ := c.ordered hd.1
  obtain ⟨_,_,l,r,hl,hr,h₁,h₂,ha,hb⟩ :=
    (shape t u hm t (left_mem_Icc.mpr htu) hp hq).resolve_left
      (fun H => (hs.trans_lt hcut).not_ge H.1)
  have c' : Cut D (h/L^6) l t u r := ⟨h₁,h₂,hcut.trans_le ha,hcut.trans_le hb,.inr ⟨hm,hs⟩⟩
  obtain ⟨rfl,_,rfl⟩ := c.unique c' hd.1
  exact cut_value S hz (hl.trans hA.le) hr hd c
    ((mul_le_mul_of_nonneg_right hδ S.calibrated.pos.le).trans hb) hv

/-- If no collapsed cut lies in the open tile, a competitor with the
whole tile in one bin achieves the fit's criterion up to the claimed loss.
This includes the case of a short straddling the left endpoint. -/
theorem no_cut (hz : L ≤ z) (hd : Valid w D)
    (shape : ShapeIsolate.Shape f X D p q h L R δ z K)
    (hcut : h/L^6 < δ*h) (hδ : ShapeResidual.cutoff b M ≤ δ) (hR : 0 < R)
    (hy : y ≤ y') (hp : p ≤ y-32*(R*h)) (hq : y'+32*(R*h) ≤ q)
    (hnone : ∀ A t u B, t ∈ Ioo y y' → ¬ Cut D (h/L^6) A t u B) :
    ∃ E, OuterSkip.Fits w y y' E ∧
      criterion α z X D ≤ criterion α z X E + coeff α U C * log L := by
  have hRh := mul_pos hR S.calibrated.pos
  have hlong {a d : ℝ} (he : (a,d) ∈ D) (hl : h/L^6 < d-a) (hy₁ : y < d) : y' ≤ d := by
    by_contra! hdy
    obtain ⟨u,B,c⟩ := ShapeInterface.of_long hd.1 shape S.right hcut hRh he hl
      (by linarith only [hp,hy₁]) (by linarith only [hq,hdy])
    exact hnone _ _ _ _ ⟨hy₁,hdy⟩ c
  obtain ⟨⟨t,u⟩,ht,htu⟩ := hd.1.covers y
    ⟨by linarith only [hp,hRh,S.left],by linarith only [hq,hy,hRh,S.right]⟩
  change y ∈ Ico t u at htu
  rcases shape t u ht y (Ico_subset_Icc_self htu) hp (by linarith only [hq,hy]) with h|h
  · exact ⟨D,⟨hd,(t,u),ht,htu.1,hlong ht (hcut.trans_le h.1) htu.2⟩,
      le_add_of_nonneg_right (loss_nonneg S)⟩
  obtain ⟨hs,_,A,B,hA,hB,ha,hb,_,hl⟩ := h
  have ht' : p ≤ t := hA.trans (hd.1.proper _ ha).2.1.le
  obtain ⟨hv,hm,hscore⟩ := merge_global S hz ht' hB hd ht hb hs
    ((mul_le_mul_of_nonneg_right hδ S.calibrated.pos.le).trans hl)
  exact ⟨_,⟨hv,(t,B),hm,htu.1,hlong hb (hcut.trans_le hl)
    (htu.2.trans (hd.1.proper _ hb).2.1)⟩,hscore⟩

theorem no_cut_best_open (hz : L ≤ z) (hd : Valid w D)
    (shape : ShapeIsolate.Shape f X D p q h L R δ z K)
    (hcut : h/L^6 < δ*h) (hδ : ShapeResidual.cutoff b M ≤ δ) (hR : 0 < R)
    (hy : y ≤ y') (hp : p ≤ y-32*(R*h)) (hq : y'+32*(R*h) ≤ q)
    (hnone : ∀ A t u B, t ∈ Ioo y y' → ¬ Cut D (h/L^6) A t u B)
    (hv : 0 < v) :
    criterion α z X D / v^α ≤ OuterSkip.best w y y' α z v X + coeff α U C * log L / v^α := by
  obtain ⟨E,hf,hscore⟩ := no_cut S hz hd shape hcut hδ hR hy hp hq hnone
  have hnorm := div_le_div_of_nonneg_right hscore (rpow_pos_of_pos hv α).le
  rw [add_div] at hnorm
  exact hnorm.trans (add_le_add_left (OuterSkip.le_best S.width S.power hf) _)

theorem no_cut_best (hz : L ≤ z) (hd : Valid w D)
    (shape : ShapeIsolate.Shape f X D p q h L R δ z K)
    (hcut : h/L^6 < δ*h) (hδ : ShapeResidual.cutoff b M ≤ δ) (hR : 0 < R)
    (hy : y ≤ y') (hp : p ≤ y-32*(R*h)) (hq : y'+32*(R*h) ≤ q)
    (hnone : ∀ A t u B, t ∈ Icc y y' → ¬ Cut D (h/L^6) A t u B)
    (hv : 0 < v) :
    criterion α z X D / v^α ≤ OuterSkip.best w y y' α z v X + coeff α U C * log L / v^α :=
  no_cut_best_open S hz hd shape hcut hδ hR hy hp hq
    (fun _ _ _ _ hx => hnone _ _ _ _ (Ioo_subset_Icc_self hx)) hv

end Estimate

open Filter ScanSampleRate

/-- The shape theorem can return an unspecified positive lower bound δ
for long widths in units of h. Increase the variation constant so the
threshold for using an empirical anchor lies below this δ. -/
theorem cutoff_le {δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (J : ℝ) :
    ∃ M, J ≤ M ∧ ShapeResidual.cutoff b M ≤ δ := by
  let M := max J (max 1 (b/δ))
  have hm : 1 ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hb' := (div_le_iff₀ hδ).mp (show b/δ ≤ M from (le_max_right ..).trans (le_max_right ..))
  have hm' : M ≤ M^2 := by nlinarith
  have hb'' : b ≤ δ*M^2 := by linarith only [hb',mul_le_mul_of_nonneg_right hm' hδ.le]
  have hd : 2 ≤ δ*ShapeResidual.drift b M := by
    rw [ShapeResidual.drift,← mul_div_assoc,le_div_iff₀ hb]
    linarith only [hb'']
  refine ⟨M,le_max_left ..,?_⟩
  rw [ShapeResidual.cutoff,div_le_iff₀ (by have := ShapeResidual.drift_nonneg hb M; positivity)]
  linarith only [hd,hδ]

/-- Uniform preparation on the original window event. No extra sample
exception is needed to apply the two deletion comparisons. -/
theorem eventually_setup {ι : Type*} {a : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}
    {δ J T : ℝ} (reg : Regime a N V H W) (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U)
    (hf : Dens f g) (hfu : Slopes f b U)
    (hδ : 0 < δ) (hJ : 0 ≤ J) (hT : 0 ≤ T) (C : ℝ) :
    ∃ M, ShapeResidual.cutoff b M ≤ δ ∧
      ∀ᶠ i in a, ∀ {p q z R : ℝ} {X : Fin (N i) → ℝ},
        0 ≤ p → q ≤ 1 → q-p ≤ J*H i →
        (∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ T*|x-y|) →
        z ∈ Icc (V i) (2*V i) →
        ShapeWindow.Good f X α b U (W i) (H i) (V i) p q R C →
        ShapeIsolate.Setup f g X α z b U (W i) (H i) (V i) p q M R C := by
  obtain ⟨M,hM,hcut⟩ := cutoff_le hb hδ (1+T*J)
  refine ⟨M,hcut,?_⟩
  filter_upwards [ShapeIsolate.preparation reg hb hu M C J α,reg.pos_w]
    with i hi hw p q z R X hp hq hspan hlip hz good
  obtain ⟨ready,hsize,hscale,hnoise,hmargin⟩ := hi
  have hprice : z ∈ Icc (98/100*V i) (2*V i) :=
    ⟨by linarith only [ready.level,hz.1],hz.2⟩
  refine ⟨hf,hfu,hb,ha,hprice,hw,hp,hq,hspan.trans hsize,
    le_trans (le_add_of_nonneg_right (mul_nonneg hT hJ)) hM,?_,good,ready,hscale.le,hnoise,hmargin⟩
  intro x hx y hy
  have hxy : |x-y| ≤ q-p := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  refine (hlip x hx y hy).trans ((mul_le_mul_of_nonneg_left (hxy.trans hspan) hT).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hM ready.pos.le]

end OracleCount.Penalised.Extreme.Fast.OuterDelete
