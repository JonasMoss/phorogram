module

public import PseudoRegular.PathSandwich
public import PseudoRegular.ThinScale
public import PseudoRegular.StageC
public import Budget.PriceScale
import Mathlib.Tactic

/-! # The finite path objective in unit coordinates -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure SharpRisk

variable {L s a : ℝ} {B : Bins}

theorem partOn_scale (hb : PartOn 0 L B) (ha : 0 < a) :
    PartOn 0 (a*L) (B.image (thinAffine a 0)) := by
  constructor
  · intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl,h,hr⟩ := hb.proper d hd
    simp only [thinAffine,add_zero]
    exact ⟨mul_nonneg ha.le hl,mul_lt_mul_of_pos_left h ha,mul_le_mul_of_nonneg_left hr ha.le⟩
  · intro e he f hf
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    rcases hb.sep d hd g hg with rfl|h|h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (add_le_add_left (mul_le_mul_of_nonneg_left h ha.le) _))
    exact Or.inr (Or.inr (add_le_add_left (mul_le_mul_of_nonneg_left h ha.le) _))
  intro t ht
  obtain ⟨e,he,h1,h2⟩ := hb.covers (t/a) ⟨div_nonneg ht.1 ha.le,
    (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact ht.2)⟩
  refine ⟨_,Finset.mem_image_of_mem _ he,?_⟩
  simp only [thinAffine,add_zero]
  rw [mul_comm a e.1,mul_comm a e.2]
  exact ⟨(le_div_iff₀ ha).mp h1,(div_lt_iff₀ ha).mp h2⟩

def pathUnit (r : Bool) (s L : ℝ) (w : ℝ → ℝ) :=
  ⨅ B : {B : Bins // FreePartition B}, (∑ e ∈ B.val, pathCost 1 1 L w e) + s * thinCount r B.val

theorem pathUnit_run (s L : ℝ) (w : ℝ → ℝ) : pathUnit true s L w = pathValue s 1 1 L w := rfl

def pathRescale (L : ℝ) (w : ℝ → ℝ) (t : ℝ) := (√L)⁻¹ * w (L*t)

theorem pathCost_rescale (hL : 0 < L) (w : ℝ → ℝ) (e : ℝ × ℝ) :
    pathCost 1 1 1 w (thinAffine L 0 e) = pathCost 1 1 L (pathRescale L w) e := by
  simp only [pathCost,one_pow,one_mul,mul_one,thinAffine,add_zero,pathRescale,
    ← mul_sub,inv_mul_eq_div]
  rw [← sub_div,div_pow,sq_sqrt hL.le,div_div,mul_comm L (e.2-e.1)]

theorem pathPay_rescale (r : Bool) (s : ℝ) (hL : 0 < L) (w : ℝ → ℝ) (B : Bins) :
    pathPay r s w (B.image (thinAffine L 0)) =
      (∑ e ∈ B, pathCost 1 1 L (pathRescale L w) e) + s * thinCount r B := by
  rw [pathPay,thinCount_affine r B hL,Finset.sum_image (thinAffine_injective hL _).injOn]
  simp only [pathCost_rescale hL]

theorem pathBest_unit (r : Bool) (s : ℝ) (hL : 0 < L) (w : ℝ → ℝ) :
    pathBest r s w L = pathUnit r s L (pathRescale L w) := by
  let F := fun B : {B : Bins // FreePartition B} =>
    (⟨B.val.image (thinAffine L 0), by simpa using partOn_scale (PartOn.free.mpr B.2) hL⟩ :
      {B : Bins // PartOn 0 L B})
  have hf : Function.Surjective F := by
    intro D
    have ht : PartOn 0 1 (D.val.image (thinAffine L⁻¹ 0)) := by
      simpa [hL.ne'] using partOn_scale D.2 (inv_pos.mpr hL)
    refine ⟨⟨_,PartOn.free.mp ht⟩,Subtype.ext ?_⟩
    simpa [F] using thinAffine_image_inv D.val hL 0
  unfold pathBest pathUnit
  refine (hf.iInf_congr F ?_).symm
  intro b
  exact pathPay_rescale r s hL w b.val

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem gridLaw_rescale (h : IsBrownianReal W P) (hL : 0 < L) :
    GridLaw P (fun ω => pathRescale L (fun t => W t.toNNReal ω)) := by
  have hw := gridLaw_brownian (h.smul (Real.toNNReal_pos.mpr hL).ne').toIsPreBrownianReal
  unfold pathRescale
  simpa only [Real.coe_toNNReal _ hL.le,Real.toNNReal_mul hL.le] using hw

theorem pathRescale_continuous (h : IsBrownianReal W P) (L : ℝ) :
    ∀ᵐ ω ∂P, Continuous (pathRescale L (fun t => W t.toNNReal ω)) := by
  filter_upwards [h.cont] with ω hw
  exact (hw.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).const_mul _

end OracleCount.PseudoRegular
