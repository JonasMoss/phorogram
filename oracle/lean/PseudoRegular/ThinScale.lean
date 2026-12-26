module

public import PseudoRegular.ThinSet
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D Z : Set ℝ} {B X Y : Bins} {a b s : ℝ} {r : Bool}

/-- Transport a bin under the change of coordinates x ↦ a*x+b. -/
def thinAffine (a b : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := (a*e.1+b, a*e.2+b)

theorem thinAffine_injective (ha : 0 < a) (b : ℝ) : Function.Injective (thinAffine a b) := by
  intro e f h
  simp only [thinAffine, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext (mul_left_cancel₀ ha.ne' h.1) (mul_left_cancel₀ ha.ne' h.2)

theorem ThinCover.affine (h : ThinCover Z B) (ha : 0 < a) (b : ℝ) :
    ThinCover ((fun x => a*x+b) '' Z) (B.image (thinAffine a b)) := by
  constructor
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ht,hl,hr⟩ := h.knots _ hf
    exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left ht ha) b,
      mem_image_of_mem _ hl, mem_image_of_mem _ hr⟩
  · intro e he f hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
    rcases h.sep _ hx _ hy with h1|h1|h1
    · exact Or.inl (congrArg _ h1)
    · exact Or.inr (Or.inl (add_le_add_left (mul_le_mul_of_nonneg_left h1 ha.le) b))
    exact Or.inr (Or.inr (add_le_add_left (mul_le_mul_of_nonneg_left h1 ha.le) b))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t h1 h2
  obtain ⟨e,he,hl,hr⟩ := h.covers x hx y hy ((t-b)/a)
    ((le_div_iff₀ ha).mpr (by linarith)) ((div_lt_iff₀ ha).mpr (by linarith))
  have hl' := (le_div_iff₀ ha).mp hl
  have hr' := (div_lt_iff₀ ha).mp hr
  refine ⟨thinAffine a b e,Finset.mem_image_of_mem _ he,?_,?_⟩ <;>
    simp only [thinAffine] <;> linarith

theorem thinCubes_affine (B : Bins) (ha : 0 < a) (b : ℝ) :
    thinCubes (B.image (thinAffine a b)) = a^3 * thinCubes B := by
  rw [thinCubes,Finset.sum_image (thinAffine_injective ha b).injOn,thinCubes,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [thinAffine]
  ring

theorem thinAffine_image_inv (B : Bins) (ha : 0 < a) (b : ℝ) :
    (B.image (thinAffine a⁻¹ (-(a⁻¹*b)))).image (thinAffine a b) = B := by
  have hf : thinAffine a b ∘ thinAffine a⁻¹ (-(a⁻¹*b)) = id := by
    funext e
    ext <;> simp [thinAffine, mul_add, ha.ne']
  rw [Finset.image_image,hf,Finset.image_id]

theorem thinCount_affine_le (r : Bool) (B : Bins) (a b : ℝ) :
    thinCount r (B.image (thinAffine a b)) ≤ thinCount r B := by
  cases r
  · exact Finset.card_image_le
  apply runs_image_le
  intro e _ _
  simp only [prev,thinAffine,Prod.mk.injEq]
  exact ⟨by ring,trivial⟩

theorem thinCount_affine (r : Bool) (B : Bins) (ha : 0 < a) (b : ℝ) :
    thinCount r (B.image (thinAffine a b)) = thinCount r B := by
  apply le_antisymm (thinCount_affine_le _ _ _ _)
  have h := thinCount_affine_le r (B.image (thinAffine a b)) a⁻¹ (-(a⁻¹*b))
  have hi := thinAffine_image_inv B (inv_pos.mpr ha) (-(a⁻¹*b))
  simp [ha.ne'] at hi
  rwa [hi] at h

/-- Scaling is exact, even without compactness or any sign condition on the price,
since affine transport is surjective on the covers and preserves both counts. -/
theorem thinRaw_scale (r : Bool) (s : ℝ) (ha : 0 < a) (b : ℝ) (Z : Set ℝ) :
    thinRaw r (a^3*s) ((fun x => a*x+b) '' Z) = a^3 * thinRaw r s Z := by
  let F : {B // ThinCover Z B} → {B // ThinCover ((fun x => a*x+b) '' Z) B} :=
    fun X => ⟨_, X.2.affine ha b⟩
  have hf : Function.Surjective F := by
    intro X
    have hi := X.2.affine (inv_pos.mpr ha) (-(a⁻¹*b))
    have hid : (fun x => a⁻¹ * (a*x+b) + -(a⁻¹*b)) = id := by
      funext x
      simp [mul_add,ha.ne']
    rw [image_image,hid,image_id] at hi
    exact ⟨⟨_,hi⟩,Subtype.ext (thinAffine_image_inv X.val ha b)⟩
  unfold thinRaw
  rw [Real.mul_iInf_of_nonneg (pow_nonneg ha.le 3)]
  refine (hf.iInf_congr F ?_).symm
  intro X
  simp only [F, thinCount_affine r _ ha, thinCubes_affine _ ha]
  ring

theorem thinCost_scale (r : Bool) (s : ℝ) (ha : 0 < a) (b : ℝ) (Z : Set ℝ) :
    thinCost r (a^3*s) ((fun x => a*x+b) '' Z) = a^3 * thinCost r s Z := by
  have h0 := thinRaw_scale false 0 ha b Z
  rw [mul_zero] at h0
  rw [thinCost,thinCost,thinRaw_scale r s ha b Z,h0,mul_sub]

theorem thinRaw_translate (r : Bool) (s b : ℝ) (Z : Set ℝ) :
    thinRaw r s ((fun x => x+b) '' Z) = thinRaw r s Z := by
  simpa using thinRaw_scale r s one_pos b Z

theorem thinCost_translate (r : Bool) (s b : ℝ) (Z : Set ℝ) :
    thinCost r s ((fun x => x+b) '' Z) = thinCost r s Z := by
  simpa using thinCost_scale r s one_pos b Z

end OracleCount.PseudoRegular
