module
public import Penalised.FastRigidityConcentration
public import Penalised.FastRigidityComb
import Mathlib.Tactic

/-! Two separated phase classes with a common revealed normal. Clipping the bridge coordinates leaves the comparison in the revealed direction unchanged. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityConditional
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalMenu RigidityClass RigidityLabels RigidityComb RigidityConcentration RigidityStein RefreshNormal
open scoped Classical

variable {m n : ℕ} {G : Grid m} {T : ℝ → Vec n → Vec m}

/-- The other revealed data are fixed. T takes the comb coordinate and independent bridges. -/
structure Pair (G : Grid m) (T : ℝ → Vec n → Vec m) where
  x : ℝ
  y : ℝ
  b : ℝ
  w : ℝ
  v : ℝ
  l : ℝ
  r : ℝ
  A : ℝ
  t : ℝ
  c : ℝ
  full : Full G
  first : (menu G x y b w).Nonempty
  second : (menu G x y b v).Nonempty
  sep : ¬ Near (10*b) v w
  lo : 0 ≤ x
  hi : y ≤ m*G.step
  long : 8 < y-x
  pos : 0 < c
  frame : ∀ a, Frame G (T a) l r A t
  cont : Continuous (fun p : ℝ × Vec n => paths G (T p.1) t p.2)
  comb : ∀ a a', a ≤ a' → ∀ z, Comb x y (c*(a'-a)) b w
    (fun u => paths G (T a) t z u - paths G (T a') t z u)

variable (P : Pair G T) {M D : ℝ}

def scoreAt {w : ℝ} (h : (menu G P.x P.y P.b w).Nonempty) (a : ℝ) (z : Vec n) :=
  value h (paths G (T a) P.t z)

def avg {w : ℝ} (h : (menu G P.x P.y P.b w).Nonempty) (M a : ℝ) :=
  RigidityStein.center M (scoreAt P h a)

def speed := (P.y-P.x-8)*P.c

theorem positive : 0 < speed P := mul_pos (sub_pos.mpr P.long) P.pos

theorem averages (hm : 0 ≤ M) {a a' : ℝ} (h : a ≤ a') :
    avg P P.first M a + speed P*(a'-a) ≤ avg P P.first M a' ∧
    avg P P.second M a = avg P P.second M a' := by
  have hc (z : Vec n) := comparison P.full P.first P.second P.lo P.hi (by linarith [P.long])
    (P.comb a a' h (RigidityStein.truncate M z)) P.sep
    (Y := paths G (T a) P.t (RigidityStein.truncate M z))
    (Z := paths G (T a') P.t (RigidityStein.truncate M z)) (fun _ => rfl)
  unfold avg RigidityStein.center scoreAt speed
  constructor
  · have h₁ := RigidityConcentration.integrable P.first (P.frame a).affine hm
    have h₂ := RigidityConcentration.integrable P.first (P.frame a').affine hm
    have hi := integral_mono (h₁.add (integrable_const ((P.y-P.x-8)*(P.c*(a'-a))))) h₂
      (fun z => (hc z).1)
    simp only [Pi.add_apply] at hi
    rw [integral_add h₁ (integrable_const _)] at hi
    simpa only [integral_const,probReal_univ,one_smul,mul_assoc] using hi
  exact integral_congr_ae (ae_of_all _ fun z => (hc z).2)

theorem growth (hm : 0 ≤ M) : Monotone (avg P P.first M) := by
  intro a a' h
  exact (le_add_of_nonneg_right (mul_nonneg (positive P).le (sub_nonneg.mpr h))).trans
    (averages P hm h).1

theorem flat (hm : 0 ≤ M) (a a' : ℝ) : avg P P.second M a = avg P P.second M a' :=
  (le_total a a').elim (fun h => (averages P hm h).2) (fun h => (averages P hm h).2.symm)


def cost (M D : ℝ) := n*(2*exp (-(M^2)/2)) + (2*M)^2 * (scale P.l P.r P.A P.t)^2 / D^2

def misses {w : ℝ} (h : (menu G P.x P.y P.b w).Nonempty) (M D : ℝ) : Set (ℝ × Vec n) :=
  {p | D ≤ |scoreAt P h p.1 p.2 - avg P h M p.1|}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {X : Ω → Vec n}

omit [IsProbabilityMeasure μ] in
theorem miss_bound {w : ℝ} (h : (menu G P.x P.y P.b w).Nonempty)
    (hm : 0 ≤ M) (hd : 0 < D) (ha : Measurable (avg P h M))
    (hx : HasLaw (fun ω => (Z ω,X ω)) (normal.prod (joint (Fin n))) μ) :
    μ.real ((fun ω => (Z ω,X ω)) ⁻¹' misses P h M D) ≤ cost P M D := by
  have h₁ : Measurable (fun p : ℝ × Vec n => scoreAt P h p.1 p.2) :=
    ((continuous_value h).comp P.cont).measurable
  have he : MeasurableSet (misses P h M D) :=
    by simpa [misses,Real.norm_eq_abs,Function.comp_def] using
      (measurableSet_le (measurable_const (a := D)) (h₁.sub (ha.comp measurable_fst)).norm)
  have ht : 0 ≤ cost P M D := by unfold cost; positivity
  have hb : (normal.prod (joint (Fin n))) (misses P h M D) ≤ ENNReal.ofReal (cost P M D) := by
    rw [Measure.prod_apply he]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (cost P M D)) ?_).trans_eq (by simp)
    intro a
    have hh : (joint (Fin n)).real (Prod.mk a ⁻¹' misses P h M D) ≤ cost P M D :=
      deviation P.full h (P.frame a) hm hd
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hh)
  refine (hx.measureReal_eq (p := fun p => p ∈ misses P h M D) he).trans_le ?_
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal ht)


def bad (M D : ℝ) (Z : Ω → ℝ) (X : Ω → Vec n) :=
  (fun ω => (Z ω,X ω)) ⁻¹' misses P P.first M D ∪
  (fun ω => (Z ω,X ω)) ⁻¹' misses P P.second M D

omit [IsProbabilityMeasure μ] in
theorem bad_bound (hm : 0 ≤ M) (hd : 0 < D)
    (hx : HasLaw (fun ω => (Z ω,X ω)) (normal.prod (joint (Fin n))) μ) :
    μ.real (bad P M D Z X) ≤ 2 * cost P M D := by
  have h₂ : Measurable (avg P P.second M) := by
    rw [show avg P P.second M = fun _ => avg P P.second M 0 from
      funext fun a => flat P hm a 0]
    exact measurable_const
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    (miss_bound P P.first hm hd (growth P hm).measurable hx)
    (miss_bound P P.second hm hd h₂ hx))

theorem disagreement {X' : Ω → Vec n} {E : Set Ω} (hm : 0 ≤ M) (hd : 0 < D)
    (hn : MeasurePreserving Z μ normal)
    (hx : HasLaw (fun ω => (Z ω,X ω)) (normal.prod (joint (Fin n))) μ)
    (hx' : HasLaw (fun ω => (Z ω,X' ω)) (normal.prod (joint (Fin n))) μ)
    (wins : ∀ ω ∈ E, scoreAt P P.second (Z ω) (X ω) ≤ scoreAt P P.first (Z ω) (X ω) ∧
      scoreAt P P.first (Z ω) (X' ω) ≤ scoreAt P P.second (Z ω) (X' ω)) :
    μ.real E ≤ 4 * cost P M D + 4*D/speed P * (√(2*π))⁻¹ := by
  have h : μ.real (bad P M D Z X ∪ bad P M D Z X') ≤ 4 * cost P M D :=
    (measureReal_union_le _ _).trans (by linarith only [bad_bound P hm hd hx,bad_bound P hm hd hx'])
  refine le_trans ?_ (add_le_add_left h _)
  refine LongResponse.Phase.two_winners hn (positive P) hd.le
    (fun _ _ h => (averages P hm h).1) (flat P hm)
    (A₁ := fun ω => scoreAt P P.first (Z ω) (X ω))
    (B₁ := fun ω => scoreAt P P.second (Z ω) (X ω))
    (A₂ := fun ω => scoreAt P P.first (Z ω) (X' ω))
    (B₂ := fun ω => scoreAt P P.second (Z ω) (X' ω))
    (fun ω he _ => wins ω he) ?_
  intro ω h'
  exact ⟨le_of_not_ge (fun he => h' (Or.inl (Or.inl he))),
    le_of_not_ge (fun he => h' (Or.inl (Or.inr he))),
    le_of_not_ge (fun he => h' (Or.inr (Or.inl he))),
    le_of_not_ge (fun he => h' (Or.inr (Or.inr he)))⟩

end OracleCount.Penalised.Extreme.Fast.RigidityConditional
