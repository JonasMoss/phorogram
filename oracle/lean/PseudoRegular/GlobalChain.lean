module

public import PseudoRegular.ChainRobust
import Mathlib.Tactic

/-! # Robust midpoint hits on one continuous path

A common positive radius bounds both the amplitude and the Lipschitz
constant of the perturbation. It also keeps every recovered time away
from the complement of the prescribed open window and from 0 and 1. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {k : ℕ} {η δ L : ℝ} {U : ChainRow k → Set ℝ} {X : Path}

def smallShift (η : ℝ) (v : Path) : Prop :=
  (∀ t, |v t| ≤ η) ∧ ∀ s t, |v s - v t| ≤ η * |s.val-t.val|

def insetTimes (U : ChainRow k → Set ℝ) (η : ℝ) : Set (ChainRow k → I) :=
  {u | midpointTimes u ∧ ∀ i y, y ∉ U i ∩ Ioo 0 1 → η ≤ |(u i).val - y|}

def robustHit (U : ChainRow k → Set ℝ) (η : ℝ) : Set Path :=
  {X | ∀ v : Path, smallShift η v →
    ∃ u ∈ insetTimes U η, ∀ i, X (u i) = v (u i)}

def globalChain (U : ChainRow k → Set ℝ) : Set Path :=
  {X | ∃ η : ℝ, 0 < η ∧ X ∈ robustHit U η}

theorem insetTimes_closed : IsClosed (insetTimes U η) := by
  unfold insetTimes midpointTimes
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem robustHit_closed : IsClosed (robustHit U η) := by
  unfold robustHit
  rw [ofPred_forall]
  refine isClosed_iInter fun v => ?_
  by_cases hv : smallShift η v
  · let S := {p : Path × (ChainRow k → I) | p.2 ∈ insetTimes U η ∧
      ∀ i, p.1 (p.2 i) = v (p.2 i)}
    have hs : IsClosed S := by
      simp only [S,ofPred_and,ofPred_forall]
      exact (insetTimes_closed.preimage continuous_snd).inter
        (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
    convert isClosedMap_fst_of_compactSpace S hs using 1
    ext x
    simp [S,hv,mem_image]
  simp [hv]

theorem robustHit_anti (h : δ ≤ η) : robustHit U η ⊆ robustHit U δ := by
  intro X hx v hv
  have hv' : smallShift η v := ⟨fun t => (hv.1 t).trans h,
    fun s t => (hv.2 s t).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩
  obtain ⟨u,hu,he⟩ := hx v hv'
  exact ⟨u,⟨hu.1,fun i y hy => h.trans (hu.2 i y hy)⟩,he⟩

theorem globalChain_meas (U : ChainRow k → Set ℝ) : MeasurableSet (globalChain U) := by
  have h : globalChain U = ⋃ q : {q : ℚ // 0 < (q:ℝ)}, robustHit U q.val := by
    ext X
    rw [mem_iUnion]
    constructor
    · rintro ⟨η,hη,hx⟩
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hη
      exact ⟨⟨q,hq⟩,robustHit_anti hq'.le hx⟩
    · rintro ⟨q,hq⟩
      exact ⟨_,q.property,hq⟩
  rw [h]
  exact MeasurableSet.iUnion fun _ => robustHit_closed.measurableSet

theorem globalChain_hit (hx : X ∈ globalChain U) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : Path, smallShift η v →
      ∃ u : ChainRow k → I, midpointTimes u ∧
        (∀ i, (u i).val ∈ U i ∩ Ioo 0 1) ∧ ∀ i, X (u i) = v (u i) := by
  obtain ⟨η,hη,he⟩ := hx
  refine ⟨η,hη,fun v hv => ?_⟩
  obtain ⟨u,hu,hv'⟩ := he v hv
  refine ⟨u,hu.1,fun i => ?_,hv'⟩
  by_contra hn
  have h := hu.2 i _ hn
  simpa using not_le_of_gt hη (by simpa using h)

open Real

/-- Rescale one global perturbation onto the shorter windows. Its
amplitude is divided by the square root of the width and its Lipschitz
constant is multiplied by that same square root. -/
theorem globalChain_of_local {q : ChainRow k → ℝ} {d : ℝ} {Y : ChainPaths k}
    (hd : 0 < d) (hδ : 0 < δ) (hL : 0 < L)
    (hq : ∀ i : Fin k, 2 * q (.inr i) = q (.inl i.castSucc) + q (.inl i.succ))
    (hu : ∀ i, Icc (q i-d/2) (q i+d/2) ⊆ U i ∩ Ioo 0 1)
    (h : Y ∈ chainRobust k δ L 0)
    (he : ∀ i (u : I), X (projIcc 0 1 zero_le_one (q i + d * (u.val-1/2))) = √d * Y i u) :
    X ∈ globalChain U := by
  let τ : ChainRow k → C(I,I) := fun i =>
    ⟨fun u => projIcc 0 1 zero_le_one (q i+d*(u.val-1/2)), by fun_prop⟩
  have hτ (i) (u : I) : (τ i u).val = q i + d*(u.val-1/2) := by
    have hm : q i+d*(u.val-1/2) ∈ Icc (q i-d/2) (q i+d/2) := by
      constructor <;> nlinarith [u.property.1,u.property.2]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hu i hm).2))
  let η := min (d/4) (min (δ * √d) (L * √d / d))
  have hη : 0 < η := by unfold η; positivity
  have h1 : η ≤ d/4 := min_le_left _ _
  have h2 : η ≤ δ * √d := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : η*d ≤ L * √d :=
    (le_div_iff₀ hd).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η,hη,fun v hv => ?_⟩
  let w : ChainPaths k := fun i => ⟨fun u => v (τ i u) / √d, by fun_prop⟩
  have hw : permittedShift δ L w := by
    intro i
    constructor
    · intro u
      change |v (τ i u) / √d| ≤ δ
      rw [abs_div,abs_of_pos (by positivity : 0 < √d),div_le_iff₀ (by positivity)]
      exact (hv.1 _).trans h2
    intro u t
    change |v (τ i u) / √d - v (τ i t) / √d| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < √d),div_le_iff₀ (by positivity)]
    refine (hv.2 _ _).trans ?_
    rw [hτ,hτ,add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hd]
    linarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (u.val-t.val))]
  obtain ⟨u,ht,hw'⟩ := h w hw
  refine ⟨fun i => τ i (u i),⟨?_,?_⟩,?_⟩
  · intro j
    simp only [hτ]
    linear_combination hq j + d * (ht.1 j)
  · intro i y hy
    by_contra! hlt
    rw [hτ,abs_lt] at hlt
    have ha := abs_le.mp (ht.2 i)
    apply hy
    apply hu i
    constructor <;> nlinarith [ha.1,ha.2]
  · intro i
    have hi : Y i (u i) = v (τ i (u i)) / √d := sub_eq_zero.mp (abs_nonpos_iff.mp (hw' i))
    exact (he i _).trans (by rw [hi,mul_div_cancel₀ _ (by positivity : √d ≠ 0)])

end OracleCount.PseudoRegular
