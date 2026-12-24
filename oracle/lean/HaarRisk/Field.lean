module
public import HaarRisk.Tree
public import HaarRisk.Potential
public import SharpRisk.BlockCounts
import Mathlib.Tactic

/-! # Telescoping a score in the band of statistically relevant lengths

The field averages the score over the first subtree of scaled width at most b.
This permits a different comparison slope and density at every point x.
-/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

def Tree.Fine (m a l r : ℝ) : Tree → Prop
  | .leaf => m*(r-l) ≤ a
  | .split t L R => L.Fine m a l t ∧ R.Fine m a t r

def Tree.field (s : ℝ → ℝ → ℝ → ℝ) (m b l r : ℝ) : Tree → ℝ → ℝ
  | .leaf => fun _ => 0
  | .split t L R => fun x => if m*(r-l) ≤ b then
      (Tree.split t L R).fold s (fun _ _ => 0) l r / (m*(r-l))
    else if x < t then L.field s m b l t x else R.field s m b t r x

def LocalBound (s : ℝ → ℝ → ℝ → ℝ) (m a b η c d ε x : ℝ) : Prop :=
  ∀ l t r : ℝ, 0 ≤ l → l < t → t < r → r ≤ 1 → |l-x| ≤ b/m → |r-x| ≤ b/m →
    a ≤ m*(r-l) → m*(r-l) ≤ b → η*a ≤ m*(t-l) → η*a ≤ m*(r-t) →
    G c d (m*(r-l)) - G c d (m*(t-l)) - G c d (m*(r-t)) ≤ s l t r + ε

def meanNode (f : ℝ → ℝ) (n : ℕ) (m a b M l t r : ℝ) :=
  ∫ X, nodeScore f m a b M X l t r ∂iidLaw (densLaw f) n

variable {f g : ℝ → ℝ} {T : Tree} {s : ℝ → ℝ → ℝ → ℝ}
  {l r t m a b η c d ε x M : ℝ}

private theorem node_bounds (hf : Continuous f) (hM : 0 ≤ M)
    (hl : l < t) (hr : t < r) {n : ℕ} (X : Fin n → ℝ) :
    nodeScore f m a b M X l t r ∈ Icc (0:ℝ) M := by
  unfold nodeScore
  split
  · exact ⟨le_min (trueEnergy_nonneg hf _ hl hr) (le_min (noiseEnergy_nonneg f X hl hr) hM),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  exact ⟨le_rfl,hM⟩

theorem meanNode_nonneg (hD : Dens f g) (n : ℕ) (m a b : ℝ) (hM : 0 ≤ M)
    (l t r : ℝ) (hl : l < t) (hr : t < r) : 0 ≤ meanNode f n m a b M l t r :=
  integral_nonneg fun X => (node_bounds hD.cont hM hl hr X).1

theorem mean_fold (hD : Dens f g) (n : ℕ) (m a b : ℝ) (hM : 0 ≤ M)
    (hv : T.Valid η l r) :
    Integrable (fun X => T.score f m a b M X l r) (iidLaw (densLaw f) n) ∧
    (∫ X, T.score f m a b M X l r ∂iidLaw (densLaw f) n) =
      T.fold (meanNode f n m a b M) (fun _ _ => 0) l r := by
  have := hD.prob
  induction T generalizing l r with
  | leaf => simp [Tree.score, Tree.fold]
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    obtain ⟨il,el⟩ := ih hL
    obtain ⟨ir,er⟩ := jh hR
    have hs : Measurable (fun X : Fin n → ℝ => nodeScore f m a b M X l t r) := by
      simpa [Tree.score, Tree.fold] using
        (score_measurable f m a b M n l r (.split t .leaf .leaf))
    have ii : Integrable (fun X => nodeScore f m a b M X l t r) (iidLaw (densLaw f) n) :=
      Integrable.of_mem_Icc _ _ hs.aemeasurable (ae_of_all _ (node_bounds hD.cont hM hl hr))
    refine ⟨(ii.add il).add ir, ?_⟩
    have iil : Integrable (fun X => nodeScore f m a b M X l t r + L.score f m a b M X l t)
        (iidLaw (densLaw f) n) := ii.add il
    change (∫ X, nodeScore f m a b M X l t r + L.score f m a b M X l t +
      R.score f m a b M X t r ∂iidLaw (densLaw f) n) = _
    rw [integral_add iil ir, integral_add ii il, el, er]
    rfl

private theorem fold_nonneg (hv : T.Valid η l r)
    (hs : ∀ l t r : ℝ, l < t → t < r → 0 ≤ s l t r) :
    0 ≤ T.fold s (fun _ _ => 0) l r := by
  induction T generalizing l r with
  | leaf => simp [Tree.fold]
  | split t L R ih jh =>
    obtain ⟨hl,hr,_,_,hL,hR⟩ := (Tree.Valid.eq_2 .. ▸ hv)
    exact add_nonneg (add_nonneg (hs l t r hl hr) (ih hL)) (jh hR)

theorem field_nonneg (hv : T.Valid η l r)
    (hs : ∀ l t r : ℝ, l < t → t < r → 0 ≤ s l t r) (hm : 0 < m) (x : ℝ) :
    0 ≤ T.field s m b l r x := by
  induction T generalizing l r with
  | leaf => exact le_rfl
  | split t L R ih jh =>
    rw [Tree.field]
    split
    · exact div_nonneg (fold_nonneg hv hs) (mul_pos hm (sub_pos.mpr hv.lt)).le
    rw [Tree.Valid] at hv
    simp only
    split
    · exact ih hv.2.2.2.2.1
    · exact jh hv.2.2.2.2.2

theorem field_fold (hm : 0 < m) (hv : T.Valid η l r)
    (hz : ∀ l t r, b < m*(r-l) → s l t r = 0) :
    IntegrableOn (T.field s m b l r) (Ico l r) ∧
    (∫ x in Ico l r, T.field s m b l r x) = T.fold s (fun _ _ => 0) l r / m := by
  induction T generalizing l r with
  | leaf => simp [Tree.field,Tree.fold]
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    rw [Tree.field]
    by_cases hw : m*(r-l) ≤ b
    · simp only [ite_eq_left hw]
      refine ⟨integrableOn_const, ?_⟩
      have hw' := sub_pos.mpr (hl.trans hr)
      rw [setIntegral_const, Real.volume_real_Ico, max_eq_left hw'.le, smul_eq_mul]
      field_simp
    simp only [ite_eq_right hw]
    obtain ⟨il,el⟩ := ih hL
    obtain ⟨ir,er⟩ := jh hR
    let g := fun x => if x < t then L.field s m b l t x else R.field s m b t r x
    have left : EqOn (L.field s m b l t) g (Ico l t) := fun x hx => (ite_eq_left hx.2).symm
    have right : EqOn (R.field s m b t r) g (Ico t r) := fun x hx => (ite_eq_right hx.1.not_gt).symm
    have il' := il.congr_fun left measurableSet_Ico
    have ir' := ir.congr_fun right measurableSet_Ico
    have dis : Disjoint (Ico l t) (Ico t r) :=
      Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (le_max_right _ _))
    rw [← Ico_union_Ico_eq_Ico hl.le hr.le]
    refine ⟨integrableOn_union.mpr ⟨il',ir'⟩,?_⟩
    change ∫ x in Ico l t ∪ Ico t r, g x = _
    rw [setIntegral_union dis measurableSet_Ico il' ir',
      setIntegral_congr_fun measurableSet_Ico left.symm,
      setIntegral_congr_fun measurableSet_Ico right.symm, el, er, Tree.fold, hz l t r (lt_of_not_ge hw)]
    ring

theorem field_mean (hD : Dens f g) (n : ℕ) (a b : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hv : T.Valid η l r) :
    IntegrableOn (T.field (meanNode f n m a b M) m b l r) (Ico l r) ∧
    (∫ x in Ico l r, T.field (meanNode f n m a b M) m b l r x) =
    (∫ X, T.score f m a b M X l r ∂iidLaw (densLaw f) n) / m := by
  rw [(mean_fold hD n m a b hM hv).2]
  apply field_fold hm hv
  intro x t y h
  simp [meanNode,nodeScore,h.not_ge]

private theorem child_width (hη : 0 < η) (hm : 0 < m) {w y : ℝ}
    (hw : a ≤ m*w) (hy : η*w ≤ y) : η*a ≤ m*y := by
  calc
    _ ≤ η*(m*w) := mul_le_mul_of_nonneg_left hw hη.le
    _ = m*(η*w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hm.le

/-- The extra ε on the left pays for the split above a child. At the first
cell of width at most a the width is still at least ηa, so it covers this
extra amount even when ε is positive. -/
private theorem short_charge (hv : T.Valid η l r)
    (hs : ∀ l t r : ℝ, l < t → t < r → 0 ≤ s l t r)
    (hm : 0 < m) (ha : 0 < a) (hη : 0 < η) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hw : η*a ≤ m*(r-l)) (hshort : m*(r-l) ≤ a) :
    G c d (m*(r-l)) + ε ≤ T.fold s (fun _ _ => 0) l r +
      (c^2*a^2/12 + ε/(η*a)) * (m*(r-l)) := by
  have hp := mul_pos hm (sub_pos.mpr hv.lt)
  have hsq := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le hshort 2) (show 0 ≤ c^2*(m*(r-l)) by positivity)
  have hε : ε ≤ ε/(η*a) * (m*(r-l)) := by
    apply (le_of_eq (div_mul_cancel₀ ε (mul_pos hη ha).ne').symm).trans
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  linarith [G_upper c hd hp.le, fold_nonneg hv hs]

theorem subtree_charge (hv : T.Valid η l r) (hf : T.Fine m a l r)
    (hs : ∀ l t r : ℝ, l < t → t < r → 0 ≤ s l t r)
    (hm : 0 < m) (ha : 0 < a) (hη : 0 < η) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hx : |l-x| ≤ b/m) (hy : |r-x| ≤ b/m)
    (hw : η*a ≤ m*(r-l)) (hw' : m*(r-l) ≤ b)
    (h : LocalBound s m a b η c d ε x) :
    G c d (m*(r-l)) + ε ≤ T.fold s (fun _ _ => 0) l r +
      (c^2*a^2/12 + ε/(η*a)) * (m*(r-l)) := by
  induction T generalizing l r with
  | leaf => exact short_charge hv hs hm ha hη hd he hw hf
  | split t L R ih jh =>
    by_cases hshort : m*(r-l) ≤ a
    · exact short_charge hv hs hm ha hη hd he hw hshort
    rw [Tree.Valid] at hv
    obtain ⟨hlt,htr,hL,hR,hVl,hVr⟩ := hv
    rw [Tree.Fine] at hf
    have hwL := child_width hη hm (le_of_not_ge hshort) hL
    have hwR := child_width hη hm (le_of_not_ge hshort) hR
    have ht : |t-x| ≤ b/m := abs_le.mpr
      ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hy).2]⟩
    have il := ih hVl hf.1 hl (htr.le.trans hr) hx ht hwL
      ((mul_le_mul_of_nonneg_left (by linarith : t-l ≤ r-l) hm.le).trans hw')
    have ir := jh hVr hf.2 (hl.trans hlt.le) hr ht hy hwR
      ((mul_le_mul_of_nonneg_left (by linarith : r-t ≤ r-l) hm.le).trans hw')
    have hn := h l t r hl hlt htr hr hx hy (le_of_not_ge hshort) hw' hwL hwR
    rw [Tree.fold]
    linarith


private theorem small_field (hv : T.Valid η l r) (hf : T.Fine m a l r)
    (hs : ∀ l t r : ℝ, l < t → t < r → 0 ≤ s l t r)
    (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hx : x ∈ Ico l r) (hw : η*b ≤ m*(r-l))
    (h : LocalBound s m a b η c d ε x) (hsmall : m*(r-l) ≤ b) :
    haarK*(d*|c|)^(2/3:ℝ)-d/(η*b)-c^2*a^2/12-ε/(η*a) ≤ T.field s m b l r x := by
  have eq : T.field s m b l r x =
      T.fold s (fun _ _ => 0) l r / (m*(r-l)) := by
    cases T with
    | leaf => simp [Tree.field, Tree.fold]
    | split t L R => simp [Tree.field, hsmall]
  have hwidth := mul_pos hm (sub_pos.mpr hv.lt)
  have hb := ha.trans_le hab
  have hlen : r-l ≤ b/m := (le_div_iff₀ hm).mpr (by rwa [mul_comm])
  have hxl : |l-x| ≤ b/m := abs_le.mpr
    ⟨by linarith [hx.2],by linarith [hx.1,hx.2]⟩
  have hxr : |r-x| ≤ b/m := abs_le.mpr
    ⟨by linarith [hx.1,hx.2],by linarith [hx.1]⟩
  have hf' := subtree_charge hv hf hs hm ha hη hd he hl hr hxl hxr
    ((mul_le_mul_of_nonneg_left hab hη.le).trans hw) hsmall h
  have he' : d ≤ d/(η*b) * (m*(r-l)) := by
    apply (le_of_eq (div_mul_cancel₀ d (mul_pos hη hb).ne').symm).trans
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  rw [eq, le_div_iff₀ hwidth]
  linarith [G_lower c hd hwidth.le]

theorem field_lower (hv : T.Valid η l r) (hf : T.Fine m a l r)
    (hs : ∀ l t r : ℝ, l < t → t < r → 0 ≤ s l t r)
    (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hx : x ∈ Ico l r) (hw : η*b ≤ m*(r-l))
    (h : LocalBound s m a b η c d ε x) :
    haarK*(d*|c|)^(2/3:ℝ)-d/(η*b)-c^2*a^2/12-ε/(η*a) ≤ T.field s m b l r x := by
  induction T generalizing l r with
  | leaf => exact small_field hv hf hs hm ha hab hη hd he hl hr hx hw h (le_trans hf hab)
  | split t L R ih jh =>
    by_cases hsmall : m*(r-l) ≤ b
    · exact small_field hv hf hs hm ha hab hη hd he hl hr hx hw h hsmall
    rw [Tree.Valid] at hv
    obtain ⟨hlt,htr,hL,hR,hVl,hVr⟩ := hv
    rw [Tree.Fine] at hf
    rw [Tree.field]
    by_cases hxt : x < t
    · simpa only [ite_eq_right hsmall,ite_eq_left hxt] using
        ih hVl hf.1 hl (htr.le.trans hr) ⟨hx.1,hxt⟩ (child_width hη hm (le_of_not_ge hsmall) hL)
    · simpa only [ite_eq_right hsmall,ite_eq_right hxt] using
        jh hVr hf.2 (hl.trans hlt.le) hr ⟨le_of_not_gt hxt,hx.2⟩
          (child_width hη hm (le_of_not_ge hsmall) hR)


end OracleCount.HaarRisk
