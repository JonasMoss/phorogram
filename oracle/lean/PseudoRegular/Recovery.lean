module

public import PseudoRegular.Surrogate
import Mathlib.Tactic

/-! Rounded intensities realize any fixed policy. A finite family of policies
then works simultaneously for every positive budget. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {B : Bins} {u : ℝ × ℝ → ℝ}

theorem rounded_bounds (hb : FreePartition B) (hu : ∀ e ∈ B, 0 < u e) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ T : ℝ in atTop,
      ∀ z ∈ subdivide B (roundedCount u T), T * width z ∈ Icc a b := by
  have hne : B.Nonempty := Finset.card_pos.mp ((runs_pos hb).trans_le (runs_le_card _))
  obtain ⟨l,hl,hmin⟩ := Finset.exists_min_image B (fun e => (u e)⁻¹) hne
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image B (fun e => (u e)⁻¹) hne
  have hp := inv_pos.mpr (hu l hl)
  refine ⟨(u l)⁻¹/2,(u r)⁻¹+1,half_pos hp,by have := hu r hr; positivity,?_⟩
  have he : ∀ᶠ T : ℝ in atTop, ∀ e ∈ B,
      T * rateWidth e (roundedCount u T e) ∈ Icc ((u l)⁻¹/2) ((u r)⁻¹+1) := by
    refine (Finset.eventually_all _).mpr fun e he => ?_
    have hh := (rounded_limit (width_pos hb he) (hu e he)).inv₀ (hu e he).ne'
    simp only [one_div,inv_inv] at hh
    exact hh.eventually (Icc_mem_nhds ((half_lt_self hp).trans_le (hmin _ he))
      ((hmax _ he).trans_lt (lt_add_one _)))
  filter_upwards [he] with T ht z hz
  obtain ⟨e,hem,hz'⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i,_,rfl⟩ := mem_tiles.mp hz'
  change T * width (piece e (roundedCount u T e) i) ∈ _
  rw [piece_width]
  exact ht e hem

theorem rounded_surrogate (h : H1Density f) (hb : FreePartition B) (hu : ∀ e ∈ B, 0 < u e) :
    Tendsto (fun T => surrogate f T (subdivide B (roundedCount u T))) atTop
      (𝓝 (totalCharge f B u)) := by
  have hr : Tendsto (fun T => totalCharge f B (fun e => 1/(T*rateWidth e (roundedCount u T e))))
      atTop (𝓝 (totalCharge f B u)) := by
    unfold totalCharge
    refine tendsto_finsetSum _ fun e he => ?_
    have ht := rounded_limit (width_pos hb he) (hu e he)
    exact (tendsto_const_nhds.div ((ht.pow 2).const_mul 12)
      (by have := hu e he; positivity)).add (ht.const_mul _)
  obtain ⟨a,b,_,hp,hw⟩ := rounded_bounds hb hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hw,approx_surrogate h hp (half_pos hε),eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp hr _ (half_pos hε)] with T hw' ha ht hd
  have hm := rounded_pos hb hu ht
  have he := ha _ (subdivide_free hb hm) (fun z hz => (hw' z hz).2)
  rw [rateCost_eq h hb hm,← Real.dist_eq] at he
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add he hd).trans_eq (add_halves ε))

/-- A fixed cap admits competitors with all scaled widths in a compact interval. -/
theorem recover_cap (h : H1Density f) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, ∃ D, FreePartition D ∧ runs D ≤ k ∧
      (∀ e ∈ D, a ≤ T*width e) ∧ surrogate f T D < fixedC f k + ε := by
  obtain ⟨_,⟨B,hb,hc,u,hu,rfl⟩,_,he⟩ := (fixedC_glb h hk).exists_between
    (lt_add_of_pos_right _ hε)
  obtain ⟨a,_,ha,_,hw⟩ := rounded_bounds hb hu
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,(rounded_surrogate h hb hu).eventually_lt_const he,eventually_gt_atTop 0]
    with T hw' ht hp
  exact ⟨_,subdivide_free hb (rounded_pos hb hu hp),(runs_subdivide_le _ _).trans hc,
    fun e hem => (hw' e hem).1,ht⟩

theorem recover_all (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 0 < k →
      ∃ D, FreePartition D ∧ runs D ≤ k ∧ surrogate f T D < fixedC f k + ε := by
  obtain ⟨K,hK,hlim⟩ := ((eventually_gt_atTop 0).and
    ((fixedC_tendsto h).eventually_lt_const (lt_add_of_pos_right _ (half_pos hε)))).exists
  have hfin : ∀ᶠ T : ℝ in atTop, ∀ j ∈ Finset.Icc 1 K,
      ∃ D, FreePartition D ∧ runs D ≤ j ∧ surrogate f T D < fixedC f j + ε/2 := by
    refine (Finset.eventually_all _).mpr fun j hj => ?_
    obtain ⟨_,_,hc⟩ := recover_cap h (half_pos hε) (k := j) (Finset.mem_Icc.mp hj).1
    filter_upwards [hc] with T ht
    obtain ⟨D,hd,hr,_,hs⟩ := ht
    exact ⟨D,hd,hr,hs⟩
  filter_upwards [hfin] with T ht k hk
  obtain ⟨D,hd,hr,hs⟩ := ht (min k K) (Finset.mem_Icc.mpr ⟨le_min hk hK,min_le_right _ _⟩)
  refine ⟨D,hd,hr.trans (min_le_left _ _),hs.trans_le ?_⟩
  rcases le_total k K with hl|hl
  · rw [min_eq_left hl]; linarith
  · rw [min_eq_right hl]; linarith [limitingC_le h hk]

end OracleCount.PseudoRegular
