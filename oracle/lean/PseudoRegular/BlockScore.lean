module

public import PseudoRegular.WalkSample
public import PseudoRegular.UnitMax
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real SharpRisk PriceLimit SharpCount.Mesh
open scoped Topology
local notation "Path" => C(unitInterval, ℝ)

/-- Normalized score of one block with a given starting offset. -/
structure BlockScore (X : ℝ → Path → ℝ) (B : ℝ) : Prop where
  pos : 1 ≤ B
  meas : ∀ z, AEMeasurable (X z) unitBrownianLaw
  bound : ∀ z w, X z w ∈ Icc (0:ℝ) B
  far : ∀ z w, ‖w‖ + 1 < |z| → X z w = 0

def scoreIndex (δ x : ℝ) : ℤ := ⌊x/δ⌋
def scoreLevel (δ x : ℝ) := (scoreIndex δ x : ℝ) * δ

variable {δ B τ x : ℝ} {X : ℝ → Path → ℝ}

theorem scoreLevel_close (hd : 0 < δ) (x : ℝ) : |x - scoreLevel δ x| ≤ δ := by
  have h1 := (le_div_iff₀ hd).mp (Int.floor_le (x/δ))
  have h2 := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/δ))
  rw [scoreLevel,scoreIndex,abs_le]
  constructor <;> linarith

theorem BlockScore.int (h : BlockScore X B) (x : ℝ) : Integrable (X x) unitBrownianLaw :=
  integrable_of_le_of_le (h.meas x).aestronglyMeasurable
    (Eventually.of_forall fun w => (h.bound x w).1)
    (Eventually.of_forall fun w => (h.bound x w).2) (integrable_const _) (integrable_const _)

theorem BlockScore.mean (h : BlockScore X B) {y : ℝ} (hy : |x-y| ≤ 1) :
    (∫ w, X y w ∂unitBrownianLaw) ≤ B * (2 * exp 3) * exp (-|x|) := by
  let a := max 0 (|x| - 2)
  let S := {w : Path | a ≤ ‖w‖}
  have hm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hb : 0 ≤ B := zero_le_one.trans h.pos
  have h1 (w) : X y w ≤ S.indicator (fun _ => B) w := by
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      exact (h.bound y w).2
    have hw' : ‖w‖ < |x|-2 := by
      by_contra! h1
      exact hw (max_le (norm_nonneg w) h1)
    rw [indicator_of_notMem hw,h.far y w (by linarith [abs_sub_abs_le_abs_sub x y])]
  apply (integral_mono (h.int y) ((integrable_const B).indicator hm) h1).trans
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
  have ha : 0 ≤ a := le_max_left _ _
  have hs : unitBrownianLaw.real S ≤ 2*exp (3 - |x|) := by
    apply (unitBrownian_max ha).trans
    gcongr
    nlinarith [show |x|-2 ≤ a from le_max_right _ _]
  rw [sub_eq_add_neg,exp_add] at hs
  linarith [mul_le_mul_of_nonneg_left hs hb]

def scoreBand (δ τ : ℝ) : Finset ℤ :=
  Finset.Icc (scoreIndex δ (-(8*lgt τ))) (scoreIndex δ (8*lgt τ))

theorem scoreBand_mem (hd : 0 < δ) (hx : |x| ≤ 8*lgt τ) :
    scoreIndex δ x ∈ scoreBand δ τ := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hd.le),
    Int.floor_mono (div_le_div_of_nonneg_right hr hd.le)⟩

def scoreGrid (δ τ : ℝ) {j : ℕ} (f : ℤ → (blockTimes j → ℝ) → ℝ)
    (x : ℝ) (w : blockTimes j → ℝ) : ℝ :=
  if |x| ≤ 8*lgt τ then f (scoreIndex δ x) w else 0

variable {j : ℕ} {f : ℤ → (blockTimes j → ℝ) → ℝ}

theorem scoreGrid_meas (δ τ : ℝ) (hf : ∀ z, Measurable (f z)) :
    Measurable (Function.uncurry (scoreGrid δ τ f)) := by
  have h : Measurable (fun p : ℤ × (blockTimes j → ℝ) => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  have hs : Measurable (scoreIndex δ) := (measurable_id.div_const δ).floor
  exact Measurable.ite (measurableSet_le measurable_fst.norm measurable_const)
    (h.comp ((hs.comp measurable_fst).prodMk measurable_snd)) measurable_const

def scoreErr (X : ℝ → Path → ℝ) (δ τ B : ℝ) (f : ℤ → (blockTimes j → ℝ) → ℝ) (w : Path) :=
  {w : Path | 4*lgt τ ≤ ‖w‖}.indicator (fun _ => B) w +
    ∑ z ∈ scoreBand δ τ, |f z (blockValues j w) - X (z*δ) w|

theorem scoreErr_all (h : BlockScore X B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hl : 1 ≤ lgt τ) (f : ℤ → (blockTimes j → ℝ) → ℝ) (x : ℝ) (w : Path) :
    |scoreGrid δ τ f x (blockValues j w) - X (scoreLevel δ x) w| ≤ scoreErr X δ τ B f w := by
  have hb := zero_le_one.trans h.pos
  unfold scoreGrid scoreErr
  split
  · next hx =>
    apply le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ => hb) _)
    exact Finset.single_le_sum (f := fun z => |f z (blockValues j w) - X (z*δ) w|)
      (fun _ _ => abs_nonneg _) (scoreBand_mem hd hx)
  · next hx =>
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [zero_sub,abs_neg,abs_of_nonneg (h.bound _ _).1]
    by_cases hw : 4*lgt τ ≤ ‖w‖
    · rw [indicator_of_mem hw]
      exact (h.bound _ _).2
    rw [indicator_of_notMem hw, h.far _ _ (by
      linarith [scoreLevel_close hd x,abs_sub_abs_le_abs_sub x (scoreLevel δ x)])]

structure ScoreFit (X : ℝ → Path → ℝ) (δ τ B : ℝ)
    (f : ℤ → (blockTimes j → ℝ) → ℝ) : Prop where
  meas : ∀ z, Measurable (f z)
  bound : ∀ z y, f z y ∈ Icc (0:ℝ) B
  integrable : Integrable (scoreErr X δ τ B f) unitBrownianLaw
  mean : (∫ w, scoreErr X δ τ B f w ∂unitBrownianLaw) ≤ 3*B*exp (-(8*lgt τ))

theorem BlockScore.fit (h : BlockScore X B) (δ : ℝ) (hl : 1 ≤ lgt τ) :
    ∀ᶠ j in atTop, ∃ f : ℤ → (blockTimes j → ℝ) → ℝ, ScoreFit X δ τ B f := by
  classical
  let S := scoreBand δ τ
  let a := exp (-(8*lgt τ))
  have ha : 0 < a := exp_pos _
  have hb : 0 ≤ B := zero_le_one.trans h.pos
  let ε := a / ((S.card:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have hu := eventually_all.mpr fun z : S =>
    block_approx (h.meas (z.val*δ)) hb (h.bound (z.val*δ)) he

  filter_upwards [hu] with j hj
  choose F hF hF' hF'' using hj
  let f := fun z : ℤ => if hz : z ∈ S then F ⟨z,hz⟩ else fun _ => 0
  have hf (z) : Measurable (f z) := by
    unfold f
    split
    · exact hF _
    exact measurable_const
  have hb' (z y) : f z y ∈ Icc (0:ℝ) B := by
    unfold f
    split
    · exact hF' _ _
    exact ⟨le_rfl,hb⟩
  let E := fun z w => |f z (blockValues j w) - X (z*δ) w|
  have hi (z) : Integrable (E z) unitBrownianLaw := by
    have hh : Integrable (fun w => f z (blockValues j w)) unitBrownianLaw :=
      integrable_of_le_of_le ((hf z).comp (blockValues_meas j)).aestronglyMeasurable
        (Eventually.of_forall fun w => (hb' _ _).1) (Eventually.of_forall fun w => (hb' _ _).2)
        (integrable_const _) (integrable_const _)
    exact (hh.sub (h.int _)).abs
  let T := {w : Path | 4*lgt τ ≤ ‖w‖}
  have hT : MeasurableSet T := measurableSet_le measurable_const measurable_norm
  have h1 : Integrable (T.indicator (fun _ => B)) unitBrownianLaw := (integrable_const B).indicator hT
  have h2 : Integrable (fun w => ∑ z ∈ S, E z w) unitBrownianLaw :=
    integrable_finsetSum _ fun z _ => hi z

  refine ⟨f,hf,hb',h1.add h2,?_⟩
  have ht : unitBrownianLaw.real T ≤ 2*a := by
    apply (unitBrownian_max (show 0 ≤ 4*lgt τ by linarith)).trans
    unfold a
    gcongr
    nlinarith
  have hsum : (∑ z ∈ S, ∫ w, E z w ∂unitBrownianLaw) ≤ a := by
    calc
      _ ≤ ∑ _z ∈ S, ε := by
        refine Finset.sum_le_sum fun z hz => ?_
        simpa only [E,f,dite_eq_left hz] using (hF'' ⟨z,hz⟩).le
      _ = (S.card:ℝ)*ε := by simp
      _ ≤ a := by unfold ε; field_simp; linarith
  change (∫ w, T.indicator (fun _ => B) w + ∑ z ∈ S, E z w ∂unitBrownianLaw) ≤ 3*B*a
  rw [integral_add h1 h2,integral_indicator hT,setIntegral_const,smul_eq_mul,
    integral_finsetSum S (fun z _ => hi z)]
  nlinarith [h.pos]

end OracleCount.PseudoRegular
