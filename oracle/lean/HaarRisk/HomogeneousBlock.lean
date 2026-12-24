module
public import HaarRisk.BlockOracle
public import HaarRisk.RecursiveModel
public import SharpRisk.BlockBias
import Mathlib.Tactic

/-! Exact pathwise rescaling on an affine block. All competing shapes
are represented in one field, including their common noise increments. -/
open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

variable {S : Finset ℝ} {f B : ℝ → ℝ} {l t r m c a x K : ℝ}

theorem affine_bias (hf : Continuous f) (hlr : l < r)
    (ha : ∀ u ∈ Icc l r, f u = c + a*u) : bias f l r = a^2*(r-l)^3/12 := by
  have h := bias_near (b := c) (a := a) (e := 0) hf hlr (fun y hy => by
    rw [ha y hy,sub_self,abs_zero])
  simpa [sub_eq_zero] using h

def Shape.place (l r : ℝ) : Shape S → Tree
  | .leaf => .leaf
  | .fork p L R => .split (l+p.val*(r-l)) (L.place l (l+p.val*(r-l)))
      (R.place (l+p.val*(r-l)) r)

theorem Shape.place_allowed (T : Shape S) (l r : ℝ) :
    (T.place l r).Allowed (fractionCuts S) l r := by
  induction T generalizing l r with
  | leaf => trivial
  | fork p L R ih jh =>
    rw [Shape.place,Tree.Allowed]
    exact ⟨Finset.mem_image_of_mem _ p.property,ih _ _,jh _ _⟩

theorem Tree.Allowed.exists_shape {T : Tree} (h : T.Allowed (fractionCuts S) l r) :
    ∃ U : Shape S, U.place l r = T := by
  induction T generalizing l r with
  | leaf => exact ⟨.leaf,rfl⟩
  | split t L R ih jh =>
    rw [Tree.Allowed] at h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h.1
    obtain ⟨U,rfl⟩ := ih h.2.1
    obtain ⟨V,rfl⟩ := jh h.2.2
    exact ⟨.fork ⟨p,hp⟩ U V,rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem bias_scale {p : ℝ} (hp : 0 < p) (ht : t = p*(r-l))
    (hb : m^2*a^2*(r-l)^3 = K*exp (2*x)) :
    m^2*a^2*t^3 = (K*p)*exp (2*(x+log p)) := by
  rw [ht,mul_pow,mul_add,exp_add,two_mul (log p),exp_add,exp_log hp]
  linear_combination p^3 * hb

private theorem noise_scale {p : ℝ} (hp : 0 < p) :
    K*p*exp (-(x+log p)) = K*exp (-x) := by
  rw [neg_add,exp_add,exp_neg (log p),exp_log hp]
  field_simp

theorem homogeneous_shape (F : SplitField μ S) (ω : ℝ → ℝ → Ω)
    (hf : Continuous f) (hlr : l < r) (ha : ∀ u ∈ Icc l r, f u = c+a*u)
    (hb : m^2*a^2*(r-l)^3 = K*exp (2*x))
    (hZ : ∀ u v, l ≤ u → u < v → v ≤ r →
      (B v-B u)^2/(v-u) = K*exp (-x)*(F.Z (ω u v))^2)
    (hchild : ∀ u v, l ≤ u → u < v → v ≤ r → ∀ p : S,
      F.left p (ω u v) = ω u (u+p.val*(v-u)) ∧
      F.right p (ω u v) = ω (u+p.val*(v-u)) v) (T : Shape S) :
    (T.place l r).fold (fun _ _ _ => 0) (treeCost f B m) l r =
      K * F.cost x (ω l r) T := by
  induction T generalizing l r K x with
  | leaf =>
    rw [Shape.place,Tree.fold,treeCost,affine_bias hf hlr ha,
      hZ l r le_rfl hlr le_rfl,SplitField.cost]
    linear_combination hb / 12
  | fork p L R ih jh =>
    have hp := (F.interior p).1
    have hq := sub_pos.mpr (F.interior p).2
    let t := l+p.val*(r-l)
    have hl : l < t := lt_add_of_pos_right _ (mul_pos hp (sub_pos.mpr hlr))
    have hr : t < r := by
      unfold t
      linarith [mul_pos hq (sub_pos.mpr hlr)]
    have h1 := ih (l := l) (r := t) (K := K*p.val) (x := x+log p.val) hl
      (fun u hu => ha u ⟨hu.1,hu.2.trans hr.le⟩) (bias_scale hp (by unfold t; ring) hb)
      (fun u v hu huv hv => by rw [noise_scale hp]; exact hZ u v hu huv (hv.trans hr.le))
      (fun u v hu huv hv => hchild u v hu huv (hv.trans hr.le))
    have h2 := jh (l := t) (r := r) (K := K*(1-p.val)) (x := x+log (1-p.val)) hr
      (fun u hu => ha u ⟨hl.le.trans hu.1,hu.2⟩) (bias_scale hq (by unfold t; ring) hb)
      (fun u v hu huv hv => by rw [noise_scale hq]; exact hZ u v (hl.le.trans hu) huv hv)
      (fun u v hu huv hv => hchild u v (hl.le.trans hu) huv hv)
    rw [Shape.place,Tree.fold,zero_add,SplitField.cost,
      (hchild l r le_rfl hlr le_rfl p).1,(hchild l r le_rfl hlr le_rfl p).2,
      h1,h2,mul_add,← mul_assoc,← mul_assoc]

/-- The homogeneous block optimum is exactly a positive multiple of
the recursive split-field optimum at the appropriate log length. -/
theorem homogeneous_block (F : SplitField μ S) (ω : ℝ → ℝ → Ω)
    (hf : Continuous f) (hlr : l < r) (ha : ∀ u ∈ Icc l r, f u = c+a*u)
    (hK : 0 < K) (hb : m^2*a^2*(r-l)^3 = K*exp (2*x))
    (hZ : ∀ u v, l ≤ u → u < v → v ≤ r →
      (B v-B u)^2/(v-u) = K*exp (-x)*(F.Z (ω u v))^2)
    (hchild : ∀ u v, l ≤ u → u < v → v ≤ r → ∀ p : S,
      F.left p (ω u v) = ω u (u+p.val*(v-u)) ∧
      F.right p (ω u v) = ω (u+p.val*(v-u)) v) :
    blockValue (fractionCuts S) f B m l r = K * F.best x (ω l r) := by
  let U := {T : Tree // T.Valid 0 l r ∧ T.Allowed (fractionCuts S) l r}
  have : Nonempty U := ⟨⟨.leaf,hlr,trivial⟩⟩
  let cost := fun T : U => T.val.fold (fun _ _ _ => 0) (treeCost f B m) l r
  have hn (T : U) : 0 ≤ cost T :=
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hlr.le)).trans (increment_le_fold B T.property.1)
  have hcost : BddBelow (range cost) := ⟨0,forall_mem_range.mpr hn⟩
  obtain ⟨η,_,hη⟩ := fraction_balance S (fun p hp => F.interior ⟨p,hp⟩)
  let place := fun T : Shape S => (⟨T.place l r,(hη _ l r hlr (T.place_allowed l r)).zero_balance,
    T.place_allowed l r⟩ : U)
  have he (T : Shape S) : cost (place T) = K * F.cost x (ω l r) T :=
    homogeneous_shape F ω hf hlr ha hb hZ hchild T
  have hlow : BddBelow (range (F.cost x (ω l r))) := by
    refine ⟨0,forall_mem_range.mpr fun T => ?_⟩
    exact nonneg_of_mul_nonneg_right ((he T) ▸ hn (place T)) hK
  change (⨅ T, cost T) = K * ⨅ T, F.cost x (ω l r) T
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ hK]
    refine le_ciInf fun T => (div_le_iff₀ hK).mpr ?_
    rw [mul_comm,← he]
    exact ciInf_le hcost _
  · refine le_ciInf fun T => ?_
    obtain ⟨P,hP⟩ := T.property.2.exists_shape
    have heq : place P = T := Subtype.ext hP
    rw [← heq,he]
    exact mul_le_mul_of_nonneg_left (ciInf_le hlow _) hK.le

end OracleCount.HaarRisk
