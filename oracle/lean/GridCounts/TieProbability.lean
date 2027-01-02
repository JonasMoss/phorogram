module
public import GridCounts.TieGrid
public import GridCounts.TieSlice
public import GridCounts.TieMeasurable
public import GridCounts.TieNormal
public import GridCounts.TieNeighbors
public import GridCounts.TieRate
public import GridCounts.ConeDensityLimit
import Mathlib.Tactic

/-! # Probability of a near tie at a specified site

For oracle/notes/ratio-one-general.md, §5, Step 3a(c,d).
An opposite shift of adjacent increments varies just one physical mass.
The bound holds for each fixed continuous target, with the same constant.
-/

open MeasureTheory Real ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {n k : ℕ} {l r T G x R m w ε p : ℝ} {f q : ℝ → ℝ}
  {t : Fin (k+1) → Icc l r}

theorem measurable_tieFee {Ω : Type*} [MeasurableSpace Ω] {M q : Ω → ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (ha : Measurable fun u => M u a)
    (hb : Measurable fun u => M u b) (hq : Measurable (Function.uncurry q)) :
    Measurable fun u => tieFee n (M u) (q u) a b := by
  simp only [tieFee,histogramFee,add_zero,intervalIntegral.integral_of_le hab.le]
  apply measurable_const.mul
  have h : Measurable (fun z : Ω × ℝ => ((M z.1 b - M z.1 a)/(b-a) - q z.1 z.2)^2) :=
    ((((hb.comp measurable_fst).sub (ha.comp measurable_fst)).div_const _).sub hq).pow_const 2
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem WindowGrid.variance_lower (ht : WindowGrid T (G/T) x R t)
    (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (i : Fin k) : m/(G/T) ≤ (gridVariance f T t i : ℝ) := by
  have := densLaw_atomless f
  have hab : (t i.castSucc).val ≤ (t i.succ).val := (ht.increasing Fin.castSucc_lt_succ).le
  have h := densLaw_lower hf hm hmin (ht.left.trans (t i.castSucc).property.1)
    hab ((t i.succ).property.2.trans ht.right)
  rw [← measureReal_congr Ico_ae_eq_Ioc] at h
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h ht.time.le)
  rw [← mul_assoc,ht.step]
  exact le_of_eq (by ring)

theorem WindowGrid.tie_probability (ht : WindowGrid T (G/T) x R t)
    (hs : (latticeSites l (1/G) ∩ Icc l r).Finite)
    (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hn : T^3 = (n:ℝ)) (hw : 0 < w) (he : 0 ≤ ε) (hq : Continuous q) (p : ℝ) :
    let Λ := G/T
    let P := normalProduct (fun _ => 0) (gridVariance f T t)
    P.real {u | SiteTie (latticeSites l (1/G)) l r p (w/T) ε
      (tieFee n (gridMass f T t u) q)} ≤
      exp 1 * (2*((Λ*w+1)+(Λ*w+1)) * (4*√(ε*w))) / √(m/Λ) := by
  intro Λ P
  have hΛ : 0 < Λ := ht.mesh
  have hG : 0 < G := by simpa using (lt_div_iff₀ ht.time).mp ht.mesh
  let E := {u | SiteTie (latticeSites l (1/G)) l r p (w/T) ε (tieFee n (gridMass f T t u) q)}
  by_cases h : E.Nonempty
  · obtain ⟨u,hu⟩ := h
    have hp := (SiteTie.sites hu hs).1
    obtain ⟨i,j,hij,hz⟩ := ht.gridMass_shift f hp
    have hvar := ht.variance_lower hf hm hmin
    have hv (i : Fin k) : 0 < gridVariance f T t i :=
      NNReal.coe_pos.mp ((div_pos hm hΛ).trans_le (hvar i))
    have hE : MeasurableSet E := measurableSet_siteTie
      (F := fun u => tieFee n (gridMass f T t u) q) hs fun a _ b _ hab =>
        measurable_tieFee (q := fun _ => q) (M := gridMass f T t) hab
          (measurable_gridMass ..) (measurable_gridMass ..) (hq.measurable.comp measurable_snd)
    apply (ENNReal.toReal_le_of_le_ofReal (by positivity))
    apply normalProduct_fiber hv (div_pos hm hΛ) (hvar i) (hvar j) hij hE
    intro v
    refine (tie_height_volume hs ht.time hn hw he hq
      (fun z => gridMass f T t (fun h => v h + if h=i then z else if h=j then -z else 0))
      (gridMass f T t v) (hz v)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (tie_card_left hs hG ht.time hw p)
        (tie_card_right hs hG ht.time hw p)) (by norm_num)) (by positivity))
  change P.real E ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,measureReal_empty]
  positivity

end OracleCount.GridCone
