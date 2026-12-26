module
public import Penalised.FastEventApply
import Mathlib.Tactic

/-! Full cells in a tile, with the retained parts used in the two
event comparisons. Each retained interval leaves four margins at each
end. The final incomplete cell costs less than one cell duration. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventGrid
open MeasureTheory Real Set Filter Topology Function ScanCellScale ScanMargin
open EventApply EventPoint

variable {τ L : ℝ} {ι : Type} {o : ι → ℝ}

/-- Origins of all full cells, including the last when it ends at τ. -/
def origin (τ L : ℝ) (j : Fin ⌊τ/duration L⌋₊) := (j.val:ℝ)*duration L

abbrev grid (τ L : ℝ) := interior L (origin τ L)

theorem packing (hτ : 0 ≤ τ) (hL : 0 < L) : Packing τ L (origin τ L) := by
  have hd := duration_pos hL
  have hu := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hτ hd.le))
  have sep {i j : Fin ⌊τ/duration L⌋₊} (hij : i < j) :
      Disjoint (Ioo (origin τ L i) (origin τ L i+duration L))
        (Ioo (origin τ L j) (origin τ L j+duration L)) := by
    have hv : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hb : origin τ L i + duration L ≤ origin τ L j := by
      simpa only [origin,add_mul,one_mul] using mul_le_mul_of_nonneg_right hv hd.le
    exact disjoint_left.mpr fun _ hi hj => (hi.2.trans_le hb).not_ge hj.1.le
  refine ⟨fun j => mul_nonneg (Nat.cast_nonneg _) hd.le,fun j => ?_,fun i j hij => ?_⟩
  · have hv : (j.val:ℝ)+1 ≤ (⌊τ/duration L⌋₊:ℝ) := by
      exact_mod_cast (show j.val+1 ≤ ⌊τ/duration L⌋₊ from j.isLt)
    simpa only [origin,add_mul,one_mul] using (mul_le_mul_of_nonneg_right hv hd.le).trans hu
  rcases lt_or_gt_of_ne hij with h|h
  · exact sep h
  exact (sep h).symm

theorem retained_eq (L x : ℝ) :
    retained L x = Icc (x+4*margin L) (x+duration L-4*margin L) := by
  unfold retained start OuterGain.core
  congr 1 <;> ring

theorem retained_subset (hb : 0 < margin L) (x : ℝ) :
    retained L x ⊆ Ioo x (x+duration L) := by
  rw [retained_eq]
  exact Icc_subset_Ioo (by linarith) (by linarith)

theorem interior_subset (hp : Packing τ L o) (hb : 0 < margin L) :
    interior L o ⊆ Ioo 0 τ := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact Ioo_subset_Ioo (hp.left j) (hp.right j) (retained_subset hb _ hj)

theorem subset (hτ : 0 ≤ τ) (hL : 0 < L) (hb : 0 < margin L) :
    grid τ L ⊆ Ioo 0 τ :=
  interior_subset (packing hτ hL) hb

/-- Exact retained length for any disjoint packing with a common cell
duration. It holds even for an empty index set. -/
theorem interior_volume [Fintype ι] (hp : Packing τ L o) (hb : 0 < margin L)
    (hr : 8*margin L ≤ duration L) :
    volume.real (interior L o) = (Fintype.card ι:ℝ)*(duration L-8*margin L) := by
  have hdis : Pairwise (Disjoint on fun j => retained L (o j)) :=
    fun i j hij => (hp.disj hij).mono (retained_subset hb _) (retained_subset hb _)
  have hv (x : ℝ) : volume.real (retained L x) = duration L-8*margin L := by
    rw [retained_eq,volume_real_Icc_of_le (by linarith only [hr])]
    ring
  unfold EventApply.interior
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_Icc)
    (fun i => by unfold retained; finiteness)]
  simp [hv,mul_sub]

theorem volume_eq (hτ : 0 ≤ τ) (hL : 0 < L) (hb : 0 < margin L)
    (hr : 8*margin L ≤ duration L) :
    volume.real (grid τ L) = (⌊τ/duration L⌋₊:ℝ)*(duration L-8*margin L) := by
  simpa only [Fintype.card_fin] using interior_volume (packing hτ hL) hb hr

/-- A direct upper bound on the omitted length, including the remainder
at the right endpoint of the tile. -/
theorem loss (hτ : 0 ≤ τ) (hL : 0 < L) (hb : 0 < margin L)
    (hr : 8*margin L ≤ duration L) :
    volume.real (Ioo 0 τ \ grid τ L) ≤ duration L + 8*τ*(margin L/duration L) := by
  have hd := duration_pos hL
  have h₁ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (τ/duration L))
  have h₂ := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hτ hd.le)) hb.le
  rw [div_mul_eq_mul_div] at h₂
  rw [measureReal_sdiff (subset hτ hL hb) (EventApply.measurable L (origin τ L)),
    volume_real_Ioo_of_le hτ,sub_zero,volume_eq hτ hL hb hr]
  rw [mul_assoc (8:ℝ) τ,← mul_div_assoc τ]
  linarith only [h₁,h₂]

section Limits

variable {κ : Type*} {l : Filter κ} {V T : κ → ℝ}

theorem duration_zero (hL : Tendsto V l atTop) :
    Tendsto (fun i => duration (V i)) l (𝓝 0) := by
  simpa only [duration,neg_div,Function.comp_def] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 9/10)).comp hL)

theorem margin_ratio (hL : Tendsto V l atTop) :
    Tendsto (fun i => margin (V i)/duration (V i)) l (𝓝 0) := by
  simp only [margin,← div_mul_eq_div_div]
  exact trim_ratio hL

theorem room (hL : Tendsto V l atTop) :
    ∀ᶠ i in l, 0 < margin (V i) ∧ 8*margin (V i) ≤ duration (V i) := by
  filter_upwards [hL.eventually (eventually_gt_atTop 0),margin_positive hL,
    (margin_ratio hL).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with i hi hm hr
  exact ⟨hm,by linarith only [(div_lt_iff₀ (duration_pos hi)).mp hr]⟩

/-- The tile length can also vary, provided it dominates the duration
of one full cell. -/
theorem fraction_variable (hL : Tendsto V l atTop) (ht : ∀ᶠ i in l, 0 < T i)
    (hs : Tendsto (fun i => duration (V i)/T i) l (𝓝 0)) :
    Tendsto (fun i => volume.real (grid (T i) (V i))/T i) l (𝓝 1) := by
  have hx := (tendsto_const_nhds (x := (1:ℝ))).sub
    (hs.add ((margin_ratio hL).const_mul 8))
  rw [mul_zero,add_zero,sub_zero] at hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop 0),ht,room hL] with i hi ht hr
    have h := loss ht.le hi hr.1 hr.2
    rw [measureReal_sdiff (subset ht.le hi hr.1) (EventApply.measurable _ _),
      volume_real_Ioo_of_le ht.le,sub_zero] at h
    rw [le_div_iff₀ ht,sub_mul,add_mul,div_mul_cancel₀ _ ht.ne']
    linarith only [h]
  filter_upwards [hL.eventually (eventually_gt_atTop 0),ht,margin_positive hL] with i hi ht hm
  rw [div_le_one ht]
  exact (measureReal_mono (subset ht.le hi hm)).trans_eq
    ((volume_real_Ioo_of_le ht.le).trans (sub_zero _))

theorem fraction (hL : Tendsto V l atTop) (hτ : 0 < τ) :
    Tendsto (fun i => volume.real (grid τ (V i))/τ) l (𝓝 1) :=
  fraction_variable hL (Eventually.of_forall fun _ => hτ)
    (by simpa only [zero_div] using (duration_zero hL).div_const τ)

theorem volume_tendsto (hL : Tendsto V l atTop) (hτ : 0 < τ) :
    Tendsto (fun i => volume.real (grid τ (V i))) l (𝓝 τ) := by
  simpa only [div_mul_cancel₀ _ hτ.ne',one_mul] using (fraction hL hτ).mul_const τ

end Limits
end OracleCount.Penalised.Extreme.Fast.EventGrid
