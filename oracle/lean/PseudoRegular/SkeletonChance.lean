module

public import PseudoRegular.SkeletonGlobal
public import PseudoRegular.SkeletonLift
public import PseudoRegular.BridgeRobust
public import PseudoRegular.BridgeWindowExterior
public import PseudoRegular.ExteriorSuccess
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real
local notation "I" => unitInterval
local notation "Path" => C(unitInterval, ℝ)
variable {k M : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {Y : Ω → Path} {c : ℝ} {U : ChainRow k → Set ℝ} {b : ChainRow k → Bool} {j : ℕ}
    {l : ChainRow k → ℤ} {q : ChainRow k → ℚ}

namespace skeletonCells

def node (hc : skeletonCells U b j l q) (i : ChainRow k)
    (n : ℤ) (hn : n = l i ∨ n = l i + 1) : skeletonTimes U b j :=
  ⟨projIcc 0 1 zero_le_one (skeletonPoint j (b i) n),by
    have hm : skeletonPoint j (b i) n ∈ U i ∩ Ioo 0 1 := by
      rcases hn with rfl|rfl
      · exact (hc.endpoints i).1
      · exact (hc.endpoints i).2
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm.2)]
    exact Or.inr (Or.inr (Or.inr ⟨i,n,hm.1,rfl⟩))⟩

theorem indep (hc : skeletonCells U b j l q) (h : IsBrownianReal W P)
    (hw : ∀ᵐ ω ∂P, ∀ u : I, Y ω u = W u.val.toNNReal ω - c)
    (hd : Pairwise fun i m => Disjoint (U i) (U m)) :
    IndepFun (skeletonValues Y U b j)
      (fun ω i => bridgeWindow h (skeletonPoint j (b i) (l i)) (skeletonWidth j) ω) P := by
  have hi := bridgeWindow_exterior h (t := fun u : skeletonTimes U b j => u.val.val)
    (fun i => (hc.interior i).1.le) (fun _ => (skeletonWidth_pos j).le) (hc.exterior hd)
  let f := fun (x : skeletonTimes U b j → ℝ) u => x u - c
  have hf : Measurable f := by unfold f; fun_prop
  refine (hi.symm.comp hf measurable_id).congr ?_ EventuallyEq.rfl
  filter_upwards [hw] with ω hw using funext fun u => (hw u.val).symm

theorem interpolate (hc : skeletonCells U b j l q) (h : IsBrownianReal W P)
    (hw : ∀ᵐ ω ∂P, ∀ u : I, Y ω u = W u.val.toNNReal ω - c) :
    ∀ᵐ ω ∂P, ∀ i (u : I),
      Y ω (projIcc 0 1 zero_le_one (skeletonPoint j (b i) (l i) + skeletonWidth j * u.val)) =
      √(skeletonWidth j) * pinnedPaths
        (fun i => skeletonValues Y U b j ω (hc.node i (l i) (.inl rfl)) / √(skeletonWidth j))
        (fun i => skeletonValues Y U b j ω (hc.node i (l i + 1) (.inr rfl)) / √(skeletonWidth j))
        (fun i => bridgeWindow h (skeletonPoint j (b i) (l i)) (skeletonWidth j) ω) i u := by
  have hd := skeletonWidth_pos j
  filter_upwards [hw,ae_all_iff.mpr fun i =>
    bridgeWindow_interpolation h (skeletonPoint j (b i) (l i)) hd] with ω hw hb i u
  have hx := hc.inside i (show skeletonPoint j (b i) (l i) + skeletonWidth j * u.val ∈
      Icc (skeletonPoint j (b i) (l i)) (skeletonPoint j (b i) (l i) + skeletonWidth j)
      from ⟨le_add_of_nonneg_right (mul_nonneg hd.le u.property.1),
        add_le_add_right (mul_le_of_le_one_right hd.le u.property.2) _⟩)
  dsimp only [pinnedPaths, ContinuousMap.coe_mk, skeletonValues, node]
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx.2),
      projIcc_of_mem _ (Ioo_subset_Icc_self (hc.endpoints i).1.2),
      projIcc_of_mem _ (Ioo_subset_Icc_self (hc.endpoints i).2.2),hw,hw,hw]
  dsimp only
  rw [hb,skeletonPoint_succ]
  have hne := (sqrt_pos.mpr hd).ne'
  field_simp
  ring

end skeletonCells

/-- A chance of robust success bounded away from zero on every observable
part of every good endpoint test, uniformly over the choice of cells. -/
theorem skeleton_chance (h : IsBrownianReal W P) (hy : Measurable Y)
    (hw : ∀ᵐ ω ∂P, ∀ u : I, Y ω u = W u.val.toNNReal ω - c)
    (hd : Pairwise fun i m => Disjoint (U i) (U m)) (D : ℝ) (hD : 0 < D) :
    ∃ p : ℝ, 0 < p ∧
      ∀ (b : ChainRow k → Bool) (j : ℕ) (l : ChainRow k → ℤ) (q : ChainRow k → ℚ),
      skeletonCells U b j l q →
      ∀ A : Set Ω, MeasurableSet[skeletonFilter hy U b j] A →
      A ⊆ {ω | skeletonTest (fun t => Y ω (projIcc 0 1 zero_le_one t)) 0 D b j l} →
      p * P.real A ≤ P.real (A ∩ (Y ⁻¹' globalChain U)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨δ,L,r,hδ,hL,hr,hf⟩ := bridge_robust h k
  obtain ⟨p,hp,hprob⟩ := pinnedBound.crop_left h hf.pinned hr hD
    (by norm_num : 0 < (1/16:ℝ)) (by norm_num : 0 < (1/16:ℝ))
  refine ⟨p,hp,fun b j l q hc A ha ht => ?_⟩
  let a := fun i => skeletonPoint j (b i) (l i)
  have h0 : ∀ i, 0 ≤ a i := fun i => (hc.interior i).1.le
  let z := fun ω i => bridgeWindow h (a i) (skeletonWidth j) ω
  have hz : Measurable z := Measurable.of_eval fun i => bridgeWindow_meas h _ _
  let f := fun (y : skeletonTimes U b j → ℝ) i => y (hc.node i (l i) (.inl rfl)) / √(skeletonWidth j)
  let g := fun (y : skeletonTimes U b j → ℝ) i => y (hc.node i (l i+1) (.inr rfl)) / √(skeletonWidth j)
  let B := {p : (skeletonTimes U b j → ℝ) × ChainPaths k |
    cropRows (skeletonCrop b j l q) (1/16) (pinnedPaths (f p.1) (g p.1) p.2) ∈ chainRobust k δ L 0}
  have hfg : Measurable (fun p : (skeletonTimes U b j → ℝ) × ChainPaths k =>
      ((f p.1,g p.1),p.2)) := by unfold f g; fun_prop
  have hB : MeasurableSet B := ((cropRows_meas _ _).comp
    (pinnedPaths_continuous.measurable.comp hfg)) chainRobust_closed.measurableSet

  refine exterior_success (skeletonValues_meas hy U b j) hz (hc.indep h hw hd) ha hB hp.le ?_ ?_
  · have hmap : P.map z = Measure.pi
        (fun _ : ChainRow k => (P.map (windowMk h 0 1)).map unitBridge) := by
      unfold z
      rw [bridgeWindow_product h h0 (fun _ => skeletonWidth_pos j) (hc.separated hd),
        Measure.map_congr (brownianWindow_meas h 0 1).ae_eq_mk]
      rfl
    rw [hmap]
    refine Eventually.of_forall fun ω hω =>
      hprob (f (skeletonValues Y U b j ω)) (g (skeletonValues Y U b j ω)) ?_ ?_
        (skeletonCrop b j l q) hc.crop_bounds
    · intro i
      have h1 := (ht hω i).1
      rw [sub_zero] at h1
      dsimp only [f]
      rw [abs_div, abs_of_pos (sqrt_pos.mpr (skeletonWidth_pos j)),
        div_le_iff₀ (sqrt_pos.mpr (skeletonWidth_pos j))]
      exact h1.le
    · intro i
      have h1 := (ht hω i).2
      rw [sub_zero] at h1
      dsimp only [g]
      rw [abs_div, abs_of_pos (sqrt_pos.mpr (skeletonWidth_pos j)),
        div_le_iff₀ (sqrt_pos.mpr (skeletonWidth_pos j))]
      exact h1.le
  · filter_upwards [hc.interpolate h hw] with ω he hs using hc.lift hδ hL hs he

/-- Simultaneous persistence of all interior chains of distinct zeros
at a fixed level under small shifts. -/
theorem brownian_persistence (h : IsBrownianReal W P) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ k, chainPersistence k (windowMk h 0 1 ω - ContinuousMap.const I c) := by
  let Y := fun ω => windowMk h 0 1 ω - ContinuousMap.const I c
  have hy : Measurable Y := (windowMk_meas h 0 1).sub measurable_const
  have hw : ∀ᵐ ω ∂P, ∀ u : I, Y ω u = W u.val.toNNReal ω - c := by
    filter_upwards [windowMk_ae h 0 1,h.eval_zero_ae_eq_zero] with ω he h0 u
    simp [Y,he,h0]
  exact ae_all_iff.mpr fun k => robust_approx (Y := Y) fun U hu hd =>
    robust_of_skeleton h hy hw hu (skeleton_chance h hy hw hd)

end OracleCount.PseudoRegular
