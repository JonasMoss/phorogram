module

public import PseudoRegular.SkeletonMargin
public import PseudoRegular.ChainRows
import Mathlib.Tactic

/-! # Rational midpoint configurations in good skeleton cells -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open scoped Topology
variable {k : ℕ}

/-- A common shift vector gives deterministic cells with room for a rational
midpoint configuration. Each cell is contained in its prescribed window. -/
def skeletonCells (U : ChainRow k → Set ℝ) (b : ChainRow k → Bool) (j : ℕ)
    (l : ChainRow k → ℤ) (q : ChainRow k → ℚ) : Prop :=
  (∀ i : Fin k, 2*q (.inr i) = q (.inl i.castSucc) + q (.inl i.succ)) ∧
  ∀ i, let L := skeletonPoint j (b i) (l i)
       let R := skeletonPoint j (b i) (l i + 1)
       Icc L R ⊆ U i ∩ Ioo 0 1 ∧
       L + skeletonWidth j/8 < q i ∧ (q i:ℝ) < R - skeletonWidth j/8

/-- Only the values at the lattice endpoints enter this test. -/
def skeletonTest (w : ℝ → ℝ) (c D : ℝ) (b : ChainRow k → Bool) (j : ℕ)
    (l : ChainRow k → ℤ) : Prop :=
  ∀ i, |w (skeletonPoint j (b i) (l i)) - c| < D * Real.sqrt (skeletonWidth j) ∧
    |w (skeletonPoint j (b i) (l i + 1)) - c| < D * Real.sqrt (skeletonWidth j)

/-- Approximate only the vertices and then take the exact midpoints. -/
theorem rational_midpoints {x : ChainRow k → ℝ}
    (hx : ∀ i : Fin k, 2*x (.inr i) = x (.inl i.castSucc) + x (.inl i.succ))
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : ChainRow k → ℚ, (∀ i : Fin k, 2*q (.inr i) = q (.inl i.castSucc) + q (.inl i.succ)) ∧
      ∀ i, |(q i:ℝ) - x i| < ε := by
  choose v hv using fun i : Fin (k+1) => exists_rat_btwn
    (show x (.inl i) - ε < x (.inl i) + ε by linarith)
  let q : ChainRow k → ℚ := Sum.elim v (fun i => (v i.castSucc + v i.succ)/2)
  refine ⟨q,fun i => ?_,?_⟩
  · simp [q]; ring
  rintro (i|i)
  · simp only [q,Sum.elim_inl,abs_lt]; constructor <;> linarith [(hv i).1,(hv i).2]
  · simp only [q,Sum.elim_inr,abs_lt]
    push_cast
    constructor <;> linarith [(hv i.castSucc).1,(hv i.castSucc).2,(hv i.succ).1,(hv i.succ).2,hx i]

theorem skeleton_chain_centers {w : ℝ → ℝ} {D c : ℝ} {x : ChainRow k → ℝ}
    {U : ChainRow k → Set ℝ} {b : ChainRow k → Bool}
    (hx : ∀ i : Fin k, 2*x (.inr i) = x (.inl i.castSucc) + x (.inl i.succ))
    (hz : ∀ i, w (x i) = c) (hu : ∀ i, IsOpen (U i))
    (hi : ∀ i, x i ∈ U i ∩ Ioo 0 1)
    (hg : ∃ᶠ j in atTop, GoodSkeleton w D x b j) :
    ∃ᶠ j in atTop, ∃ l q, skeletonCells U b j l q ∧ skeletonTest w c D b j l := by
  have he : ∀ᶠ j in atTop, ∀ i, ∀ y : ℝ,
      |y-x i| ≤ skeletonWidth j → y ∈ U i ∩ Ioo 0 1 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ((hu i).inter isOpen_Ioo) _ (hi i)
    filter_upwards [skeletonWidth_small.eventually_lt_const hε] with j hj y hy
    exact he (by rw [Metric.mem_ball,Real.dist_eq]; exact hy.trans_lt hj)
  refine (hg.and_eventually he).mono ?_
  rintro j ⟨⟨l,hl⟩,h⟩
  have hw := skeletonWidth_pos j
  obtain ⟨q,hq,hv⟩ := rational_midpoints hx (show 0 < skeletonWidth j/24 by positivity)
  refine ⟨l,q,⟨hq,?_⟩,?_⟩
  · intro i
    obtain ⟨h1,h2,-⟩ := hl i
    have hh := abs_lt.mp (hv i)
    dsimp only
    refine ⟨?_,by linarith [hh.1],by linarith [hh.2]⟩
    intro y hy
    apply h i y
    have h3 := skeletonPoint_succ j (b i) (l i)
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2]
  · intro i
    rw [← hz i]
    exact (hl i).2.2

/-- On a hit there are arbitrarily fine skeletons with a rational
configuration visible inside the cells and with small endpoint values. -/
theorem chain_skeleton (h : IsBrownianReal W P) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ ω ∂P, ∀ (x : ChainRow k → ℝ) (c : ℝ) (U : ChainRow k → Set ℝ),
      (∀ i : Fin k, 2*x (.inr i) = x (.inl i.castSucc) + x (.inl i.succ)) →
      (∀ i, W (x i).toNNReal ω = c) → (∀ i, IsOpen (U i)) → (∀ i, x i ∈ U i ∩ Ioo 0 1) →
      ∃ b : ChainRow k → Bool, ∃ᶠ j in atTop,
        ∃ l q, skeletonCells U b j l q ∧ skeletonTest (fun t => W t.toNNReal ω) c D b j l := by
  obtain ⟨D,hd,hw⟩ := recurrent_skeleton h (ChainRow k)
  refine ⟨D,hd,?_⟩
  filter_upwards [hw] with ω hω x c U hx hz hu hi
  obtain ⟨b,hb⟩ := hω x fun i => ⟨(hi i).2.1.le,(hi i).2.2⟩
  exact ⟨b,skeleton_chain_centers hx hz hu hi hb⟩

end OracleCount.PseudoRegular
