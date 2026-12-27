module
public import Penalised.FastSlopeSumSelected
import Mathlib.Tactic

/-! Counting slope bins lost at the edges of a tiling, including the two uncovered strips. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumGaps
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss SlopeSumSelected SlopeSumTiling SlopeSumBounds SlopeSumGrid SlopeSumMask
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

def region (S : Bins) := ⋃ d ∈ S, Ico d.1 d.2
def tiles (G : Finset ℝ) (t : ℝ) := ⋃ x ∈ G, Ico x (x+t)

theorem finite_region (P : Conditions f D S l U) : volume (region S) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := Ico (0:ℝ) 1) ?_) (by finiteness))
  exact iUnion₂_subset fun e he => Ico_subset_Ico
    (P.partition.proper e (P.subset he)).1 (P.partition.proper e (P.subset he)).2.2

theorem subset_tiles (hg : Tiling G S t) : tiles G t ⊆ region S := by
  refine iUnion₂_subset fun x hx => ?_
  obtain ⟨e,he,hl,hr⟩ := hg.inside x hx
  exact (Ico_subset_Ico hl.le hr.le).trans (subset_iUnion₂_of_subset e he Subset.rfl)

theorem size (hg : Tiling G S t) (ht : 0 < t) :
    volume.real (tiles G t) = G.card*t := by
  have hp : (G : Set ℝ).PairwiseDisjoint (fun x => Ico x (x+t)) := by
    intro x hx y hy hne
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hg.sep x hx y hy hne with h|h
    · exact hz.2.not_ge (h.trans hz'.1)
    exact hz'.2.not_ge (h.trans hz.1)
  unfold tiles
  rw [measureReal_biUnion_finset hp (fun _ _ => measurableSet_Ico)]
  simp only [Real.volume_real_Ico,add_sub_cancel_left,max_eq_left ht.le,
    Finset.sum_const,nsmul_eq_mul]

theorem length (P : Conditions f D S l U) (hg : Tiling G S t) (ht : 0 < t)
    (hb : Valid w B) (hw : 0 < w) (hd : C ⊆ B)
    (hx : ∀ e ∈ C, onSlope S e) (hn : ∀ e ∈ C, e ∉ ShapePacking.meeting B G id (· + t)) :
    (∑ e ∈ C, (e.2-e.1)) ≤ S.card*(4*t) := by
  have hs : region C ⊆ region S := by
    refine iUnion₂_subset fun e he => ?_
    obtain ⟨d,hm,hl,hr⟩ := hx _ he
    exact (Ico_subset_Ico hl hr).trans (subset_iUnion₂_of_subset d hm Subset.rfl)
  have hdis : Disjoint (region C) (tiles G t) := by
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨e,he,h⟩ := mem_iUnion₂.mp hy
    obtain ⟨x,hx,h'⟩ := mem_iUnion₂.mp hy'
    exact hn e he (Finset.mem_filter.mpr ⟨hd he,x,hx,h.1.trans h'.2.le,h'.1.trans h.2.le⟩)
  have hmeas : MeasurableSet (tiles G t) :=
    MeasurableSet.biUnion G.finite_toSet.countable (fun _ _ => measurableSet_Ico)
  have ht' := subset_tiles hg
  have hfin := finite_region P
  have hfin' (E : Set ℝ) (h : E ⊆ region S) : volume E ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono h) (lt_top_iff_ne_top.mpr hfin))
  have hu := measureReal_mono (μ := volume) (union_subset hs ht') hfin
  rw [measureReal_union hdis hmeas (hfin' _ hs) (hfin' _ ht'),size hg ht] at hu
  have h₁ : volume.real (region S) ≤ area S := by
    refine (measureReal_biUnion_finset_le S _).trans_eq (Finset.sum_congr rfl ?_)
    intro e he
    rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr
      (P.partition.proper _ (P.subset he)).2.1.le)]
  have h₂ : volume.real (region C) = ∑ e ∈ C, (e.2-e.1) := by
    have hpair := SlopeSumLoss.inside hb hd hw
    unfold Isolated at hpair
    unfold region
    rw [measureReal_biUnion_finset hpair (fun _ _ => measurableSet_Ico)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr (hb.1.proper _ (hd he)).2.1.le)]
  linarith only [hu,h₁,h₂,hg.miss]


def fee (S : Bins) (h L : ℝ) := 2/L^3 + 4*S.card*(h*L^11)

theorem count (P : Conditions f D S l U) (hg : Tiling G S (tileWidth h L))
    (hh : 0 < h) (hl : 0 < L) (hb : Valid w B) (hw : 0 < w) (hd : C ⊆ B)
    (hx : ∀ e ∈ C, onSlope S e) (hn : ∀ e ∈ C, ¬covered G (tileWidth h L) e)
    (hu : ∀ e ∈ C, h/L^6 ≤ e.2-e.1) :
    h*(C.card*L) ≤ fee S h L := by
  let t := tileWidth h L
  have ht : 0 < t := by unfold t tileWidth;positivity
  let M := ShapePacking.meeting B G id (· + t)
  have hed : C ∩ M ⊆ ShapePacking.edges B G id (· + t) := by
    intro e he
    obtain ⟨he,hm⟩ := Finset.mem_inter.mp he
    refine Finset.mem_sdiff.mpr ⟨hm,?_⟩
    intro he'
    obtain ⟨x,hg,hc⟩ := Finset.mem_biUnion.mp he'
    exact hn e he ⟨x,hg,(Finset.mem_filter.mp hc).2⟩
  have hcard : ((C ∩ M).card:ℝ) ≤ 2*G.card := by
    exact_mod_cast (Finset.card_le_card hed).trans (ShapePacking.edges_card hb _ _ _)
  have hbound := length P hg ht hb hw (C := C \ M)
    (fun _ he => hd (Finset.mem_sdiff.mp he).1)
    (fun e he => hx e (Finset.mem_sdiff.mp he).1) (fun _ he => (Finset.mem_sdiff.mp he).2)
  have hgap := (Finset.sum_le_sum (s := C \ M) fun e he =>
    hu e (Finset.mem_sdiff.mp he).1).trans hbound
  rw [Finset.sum_const,nsmul_eq_mul] at hgap
  have hpart : ((C \ M).card:ℝ) + (C ∩ M).card = C.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter C M
  have h₁ : h*((C ∩ M).card*L) ≤ 2/L^3 := by
    rw [le_div_iff₀ (by positivity)]
    have hsz := hg.size
    unfold tileWidth at hsz
    unfold t tileWidth at ht
    linarith only [hsz,mul_le_mul_of_nonneg_right hcard ht.le]
  have h₂ : h*((C \ M).card*L) ≤ 4*S.card*(h*L^11) := by
    unfold tileWidth at hgap
    field_simp at hgap
    linarith only [mul_le_mul_of_nonneg_right hgap (mul_pos hh hl).le]
  unfold fee
  rw [← hpart,add_mul,mul_add,add_comm]
  exact add_le_add h₁ h₂


theorem vanish (reg : Regime atTop N V W A) (S : Bins) :
    Tendsto (fun i => fee S (W i) (V i)) atTop (𝓝 0) := by
  have hL : Tendsto (fun i => V i^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp reg.level
  simpa only [fee,div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using
    (hL.inv_tendsto_atTop.const_mul 2).add
      ((SlopeSumBounds.small reg 11).const_mul (4*S.card:ℝ))

end OracleCount.Penalised.Extreme.Fast.SlopeSumGaps
