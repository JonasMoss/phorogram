module
public import GridCounts.TieProbability
import Mathlib.Tactic

/-! # Expected near ties for the independent path and slope

For oracle/notes/ratio-one-general.md, §5, Step 3a(d).
Sum over the finite grid at fixed slope, then average over any
independent slope law. Endpoints contribute zero.
-/

open MeasureTheory Real ProbabilityTheory Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {n k : ℕ} {l r T G x R m w ε p d : ℝ} {f q : ℝ → ℝ}
  {t : Fin (k+1) → Icc l r} {S : Set ℝ} {P : Measure (WindowPath l r)}

theorem tieSites_congr (hs : (S ∩ Icc l r).Finite) {M N : ℝ → ℝ}
    (he : EqOn M N (S ∩ Icc l r)) :
    tieSites hs d ε (tieFee n M q) = tieSites hs d ε (tieFee n N q) := by
  have hc (A : (ℕ → ℝ) → ℕ → Prop) :
      routeCosts S l r A (tieFee n M q) = routeCosts S l r A (tieFee n N q) := by
    ext v
    rw [mem_routeCosts,mem_routeCosts]
    refine exists_congr fun y => exists_congr fun j => and_congr_right fun hy => ?_
    rw [hy.cost_eq (F := tieFee n M q) (G := tieFee n N q)
      fun a ha b hb _ => by simp only [tieFee,histogramFee,he ha,he hb]]
  ext u
  unfold tieSites
  rw [Finset.mem_filter,Finset.mem_filter]
  unfold SiteTie
  rw [hc,hc]

def nearCount (hs : (latticeSites l (1/G) ∩ Icc l r).Finite)
    (n : ℕ) (T x w ε : ℝ) (f : ℝ → ℝ) (z : WindowPath l r × ℝ) : ℝ :=
  (tieSites hs (w/T) ε (tieFee n (stepGaussian f T z.1) (stepLine f x z.2))).card

private theorem near_meas {a b : ℝ} (hab : a < b) :
    Measurable (fun z : WindowPath l r × ℝ =>
      tieFee n (stepGaussian f T z.1) (stepLine f x z.2) a b) := by
  have h (u : ℝ) : Measurable fun z : WindowPath l r × ℝ => stepGaussian f T z.1 u := by
    unfold stepGaussian
    split <;> exact Continuous.measurable (by fun_prop)
  exact measurable_tieFee (M := fun z : WindowPath l r × ℝ => stepGaussian f T z.1)
    (q := fun z => stepLine f x z.2) hab (h a) (h b)
    (by unfold Function.uncurry stepLine; fun_prop)

theorem measurable_nearCount (hs : (latticeSites l (1/G) ∩ Icc l r).Finite) :
    Measurable (nearCount hs n T x w ε f) :=
  measurable_tieSites_card (F := fun z : WindowPath l r × ℝ =>
    tieFee n (stepGaussian f T z.1) (stepLine f x z.2)) hs (fun _ _ _ _ h => near_meas h)

theorem integrable_nearCount (hs : (latticeSites l (1/G) ∩ Icc l r).Finite)
    (μ : Measure (WindowPath l r × ℝ)) [IsFiniteMeasure μ] :
    Integrable (nearCount hs n T x w ε f) μ :=
  integrable_tieSites_card (F := fun z : WindowPath l r × ℝ =>
    tieFee n (stepGaussian f T z.1) (stepLine f x z.2)) hs (fun _ _ _ _ h => near_meas h) μ

theorem WindowGaussian.near_mean [IsProbabilityMeasure P] (hp : WindowGaussian f l r T P)
    (ht : WindowGrid T (G/T) x R t) (hs : (latticeSites l (1/G) ∩ Icc l r).Finite)
    (hf : H1Density f) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hn : T^3 = (n:ℝ)) (hw : 0 < w) (he : 0 ≤ ε) (s : ℝ) :
    (∫ Z, nearCount hs n T x w ε f (Z,s) ∂P) ≤ tieMeanBound (G/T) R m w ε := by
  let q := stepLine f x s
  have hq : Continuous q := by unfold q stepLine; fun_prop
  let F := fun u => tieFee n (gridMass f T t u) q
  let Y := gridIncrements t (fun _ => 0)
  let μ := normalProduct (fun _ => 0) (gridVariance f T t)
  have hY : Measurable Y := measurable_gridIncrements ..
  have hlaw : P.map Y = μ := (hp.grid_law hf ht.left ht.right ht.increasing.monotone _).map_eq
  have hF : ∀ a ∈ latticeSites l (1/G) ∩ Icc l r, ∀ b ∈ latticeSites l (1/G) ∩ Icc l r,
      a < b → Measurable (fun u => F u a b) := fun a _ b _ hab =>
    measurable_tieFee (q := fun _ => q) (M := gridMass f T t) hab
      (measurable_gridMass ..) (measurable_gridMass ..) (hq.measurable.comp measurable_snd)
  have eq : (∫ Z, nearCount hs n T x w ε f (Z,s) ∂P) =
      ∫ u, ((tieSites hs (w/T) ε (F u)).card:ℝ) ∂μ := by
    rw [← hlaw,integral_map hY.aemeasurable
      (measurable_tieSites_card hs hF).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ht.gridMass_ae hp] with Z hZ
    exact congrArg (fun A : Finset ℝ => (A.card:ℝ)) (tieSites_congr hs hZ.symm)
  rw [eq,integral_tieSites_card hs hF]
  have hf' : ContinuousOn f (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hf.ac.continuousOn
  have hbound := ht.tie_probability hs hf' hm hmin hn hw he hq
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hbound i)).trans ?_
  rw [nsmul_eq_mul,tieMeanBound]
  refine mul_le_mul_of_nonneg_right ?_ (by have := ht.mesh; positivity)
  exact (Nat.cast_le.mpr (ht.sites_card hs)).trans (by push_cast; gcongr; exact ht.size)

theorem WindowGaussian.ideal_near_mean [IsProbabilityMeasure P] (hp : WindowGaussian f l r T P)
    (ht : WindowGrid T (G/T) x R t) (hs : (latticeSites l (1/G) ∩ Icc l r).Finite)
    (hf : H1Density f) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hn : T^3 = (n:ℝ)) (hw : 0 < w) (he : 0 ≤ ε) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫ z, nearCount hs n T x w ε f z ∂P.prod ν) ≤ tieMeanBound (G/T) R m w ε := by
  have hi := integrable_nearCount (n := n) (T := T) (x := x) (w := w) (ε := ε) (f := f)
    hs (P.prod ν)
  rw [integral_prod_symm _ hi]
  exact (integral_mono hi.integral_prod_right (integrable_const _)
    (hp.near_mean ht hs hf hm hmin hn hw he)).trans_eq (by simp)

end OracleCount.GridCone
