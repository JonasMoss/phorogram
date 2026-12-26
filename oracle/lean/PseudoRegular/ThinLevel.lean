module

public import PseudoRegular.BlockInitial
public import PseudoRegular.ThinScale
public import PseudoRegular.ThinTile
public import PseudoRegular.ThinLower
public import PseudoRegular.SegmentMoment
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d t N : ℝ}

/-- Zero set with Lebesgue-distributed initial height. -/
def levelSet (W : ℝ≥0 → Ω → ℝ) (v : ℝ × Ω) (N : ℝ) : Set ℝ :=
  {t ∈ Icc 0 N | v.1 + W t.toNNReal v.2 = 0}

/-- Integrated cost per unit time. -/
def thinRate (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r : Bool) (N : ℝ) : ℝ :=
  (∫ v, thinCost r 1 (levelSet W v N) ∂(volume.prod P)) / N

def levelBlock (W : ℝ≥0 → Ω → ℝ) (v : ℝ × Ω) (a d : ℝ) : Set ℝ :=
  {t ∈ Icc a (a+d) | v.1 + W t.toNNReal v.2 = 0}

omit [MeasurableSpace Ω] in
theorem levelBlock_zero (W : ℝ≥0 → Ω → ℝ) (v : ℝ × Ω) (d : ℝ) :
    levelBlock W v 0 d = levelSet W v d := by simp [levelBlock,levelSet]

omit [MeasurableSpace Ω] in
theorem levelSet_restrict (W : ℝ≥0 → Ω → ℝ) (v : ℝ × Ω)
    (ha : 0 ≤ a) (hn : a+d ≤ N) :
    levelSet W v N ∩ Icc a (a+d) = levelBlock W v a d := by
  ext t
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Icc_subset_Icc ha hn h.1,h.2⟩,h.1⟩⟩

def levelK (v : ℝ × Path) : Compacts ℝ :=
  pathZerosK (ContinuousMap.const I v.1 + v.2)

theorem levelK_meas : Measurable levelK := by
  refine pathZerosK_meas.comp ?_
  exact ContinuousMap.measurable_iff_eval.mpr fun u =>
    measurable_fst.add ((ContinuousMap.measurable_iff_eval.mp measurable_snd u))

theorem levelK_subset (v : ℝ × Path) : (levelK v : Set ℝ) ⊆ Icc 0 1 :=
  pathZeros_subset _

theorem levelBlock_image (h : IsBrownianReal W P) (a : ℝ) (hd : 0 < d) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P, levelBlock W v a d =
      (fun x => d*x+a) '' (levelK (brownianBlock h a d v) : Set ℝ) := by
  filter_upwards [brownianBlock_ae h a d] with v hv
  ext t
  constructor
  · rintro ⟨⟨h1,h2⟩,he⟩
    let u : I := ⟨(t-a)/d, div_nonneg (sub_nonneg.mpr h1) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩
    have hu : d*u.val+a=t := by
      change d*((t-a)/d)+a=t
      field_simp
      ring
    refine ⟨u.val,⟨u,?_,rfl⟩,hu⟩
    change (brownianBlock h a d v).1 + (brownianBlock h a d v).2 u = 0
    rw [hv u,add_comm a,hu,he]
  rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
  change (brownianBlock h a d v).1 + (brownianBlock h a d v).2 u = 0 at hu
  rw [hv u,add_comm a] at hu
  exact ⟨⟨le_add_of_nonneg_left (mul_nonneg hd.le u.property.1),
    by linarith [mul_le_mul_of_nonneg_left u.property.2 hd.le]⟩,hu⟩

theorem levelBlock_compact (h : IsBrownianReal W P) (a : ℝ) (hd : 0 < d) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P, IsCompact (levelBlock W v a d) := by
  filter_upwards [levelBlock_image h a hd] with v hv
  rw [hv]
  exact (levelK (brownianBlock h a d v)).isCompact.image (by fun_prop)

theorem levelSet_compact (h : IsBrownianReal W P) (hd : 0 < d) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P, IsCompact (levelSet W v d) := by
  simpa only [levelBlock_zero] using levelBlock_compact h 0 hd

theorem thinVisit_meas : Measurable (fun K : Compacts ℝ => thinVisit K) := by
  have ho : IsOpen {K : Compacts ℝ | (K : Set ℝ).Nonempty} := by
    simpa only [inter_univ] using
      (Compacts.isOpen_inter_nonempty_of_isOpen (α := ℝ) isOpen_univ)
  exact Measurable.ite ho.measurableSet measurable_const measurable_const

theorem thinVisit_levelBlock_ae (h : IsBrownianReal W P) (a : ℝ) (hd : 0 < d) :
    (fun v => thinVisit (levelBlock W v a d)) =ᵐ[volume.prod P]
      (fun v => thinVisit (levelK v)) ∘ brownianBlock h a d := by
  filter_upwards [levelBlock_image h a hd] with v hv
  rw [hv]
  simp only [thinVisit,Function.comp_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (Set.image_nonempty.mp h1)).elim
  · exact (h1 (h2.image _)).elim
  rfl

def levelCost (r : Bool) (d : ℝ) (v : ℝ × Path) : ℝ :=
  d^3 * thinCost r (1/d^3) (levelK v)

theorem levelCost_meas (r : Bool) (hd : 0 < d) : Measurable (levelCost r d) :=
  measurable_const.mul ((thinCost_meas r (by positivity : 0 ≤ 1/d^3)).comp levelK_meas)

theorem thinCost_levelBlock_ae (h : IsBrownianReal W P) (r : Bool) (a : ℝ) (hd : 0 < d) :
    (fun v => thinCost r 1 (levelBlock W v a d)) =ᵐ[volume.prod P]
      levelCost r d ∘ brownianBlock h a d := by
  filter_upwards [levelBlock_image h a hd] with v hv
  rw [hv]
  have he := thinCost_scale r (1/d^3) hd a (levelK (brownianBlock h a d v))
  rw [mul_one_div_cancel (pow_ne_zero 3 hd.ne')] at he
  exact he

end OracleCount.PseudoRegular
