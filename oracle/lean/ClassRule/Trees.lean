module
public import ClassRule.Basic
public import Patterns
import Mathlib.Tactic

/-! # One rule computed from the sample

The estimate is the cross-validated linear spline of `GeneralPilot`. The rules below depend on the
sample and on the class, not on the density. For recursive partitions with a finite menu of
patterns the rule has the limit of the tree oracle. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.ClassRule
open GeneralPilot SharpRisk Information HaarRisk Patterns

/-- **One estimate serves every class of partitions and every density.** g is computed from the
sample. Take any countable classes of partitions of [0,1], which may change with n, and any
measurable rule that picks a member closest to g up to n^(-3). Its risk is that of the oracle of the
class: the root risks differ by o(n^(-1/3)), uniformly over the classes, and the ratio tends to one
if the density is not uniform. -/
theorem class_data_driven : ∃ g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ, (∀ n, L2Pilot (g n)) ∧
    ∀ f : ℝ → ℝ, H1Density f → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ (κ : ℕ → Type) [∀ n, Countable (κ n)] [∀ n, Nonempty (κ n)] (Q : ∀ n, κ n → Bins)
        (R : ∀ n : ℕ, (Fin n → ℝ) → κ n), (∀ n i, FreePartition (Q n i)) →
        (∀ n i, MeasurableSet {X | R n X = i}) →
        (∀ n X, Near (Q n) (g n X) X ((max n 1 : ℝ)^(-3:ℝ)) (R n X)) →
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (Q n (R n X))) (sampleLaw f n) ∧
          classRisk Q f n ≤ ruleRisk Q R f n ∧
          √(ruleRisk Q R f n) ≤ √(classRisk Q f n) + e n) ∧
        ((∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) →
          Tendsto (fun n => ruleRisk Q R f n / classRisk Q f n) atTop (𝓝 1)) := by
  obtain ⟨s,B,hs,-,-,hmin,-,-⟩ := data_driven_histogram
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (max n 1 : ℝ)^(-3:ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(7/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [max_eq_left hn',← Real.rpow_add (by linarith)]; norm_num
  refine ⟨fun n => cvSpline n (s n),fun n => l2Pilot_hatSum fun _ => cvSpline_coef (hs n) _,
    fun f h => ?_⟩
  obtain ⟨e,he,H⟩ := class_sharp h (cvSpline_risk h hs hmin) (fun n => by positivity) ht
  refine ⟨e,he,fun κ _ _ Q R hQ hR hN => ?_⟩
  have h1 := H κ Q R hQ hR hN
  exact ⟨h1,fun hne => class_ratio h hne hQ he (h1.mono fun n hn => hn.2)⟩

variable {ι : Type} [Finite ι] {S : ι → Pattern} {f : ℝ → ℝ}

theorem histLoss_free (h : H1Density f) {n : ℕ} (X : Fin n → ℝ) {B : Bins}
    (hB : FreePartition B) : histLoss f X B = lossOf f X B := by
  rw [← histLoss_ext,PartitionOn.histLoss_cont hB X h.dens.cont]
  refine Finset.sum_congr rfl fun e he => intervalIntegral.integral_congr fun x hx => ?_
  obtain ⟨hl,hw,hr⟩ := hB.proper _ he
  rw [uIcc_of_le hw.le] at hx
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

omit [Finite ι] in
theorem tree_classRisk (S : ι → Pattern) (h : H1Density f) (n : ℕ) :
    classRisk (fun _ (T : PTree S) => T.bins 0 1) f n = patternRisk S f n := by
  have hw : widthScale n^2 = (n:ℝ)^(2/3:ℝ) := (cube_scale n).2.2
  rw [classRisk,patternRisk,← integral_const_mul]
  congr 1
  funext X
  rw [classOracle,patternLoss,Real.mul_iInf_of_nonneg (by positivity),← hw]
  exact iInf_congr fun T => congrArg _ (histLoss_free h X T.free)

/-- The scaled mean loss of a rule that picks trees. -/
def treeRisk (T : ∀ n : ℕ, (Fin n → ℝ) → PTree S) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X ((T n X).bins 0 1) ∂sampleLaw f n

/-- **A tree histogram computed from the sample, as good as the tree oracle.** For every finite
menu of patterns there is one rule for all densities. It picks a finite tree from the sample.
No rule that picks such trees has a smaller risk than the oracle, and this one has the same risk to
first order. -/
theorem tree_rule [Nonempty ι] (S : ι → Pattern) :
    ∃ T : ∀ n : ℕ, (Fin n → ℝ) → PTree S, (∀ n U, MeasurableSet {X | T n X = U}) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X ((T n X).bins 0 1)) (sampleLaw f n) ∧
          patternRisk S f n ≤ treeRisk T f n) ∧
        Tendsto (fun n => treeRisk T f n - patternRisk S f n) atTop (𝓝 0) := by
  obtain ⟨g,hg,H⟩ := class_data_driven
  choose T hT hN using fun n : ℕ => exists_near (fun T : PTree S => T.bins 0 1) (hg n)
    (show 0 < (max n 1 : ℝ)^(-3:ℝ) by positivity)
  refine ⟨T,hT,fun f h => ?_⟩
  obtain ⟨e,he,h1⟩ := H f h
  have h2 := (h1 (fun _ => PTree S) (fun _ T => T.bins 0 1) T (fun _ T => T.free) hT hN).1
  simp only [tree_classRisk S h] at h2
  refine ⟨h2.mono fun n hn => ⟨hn.1,hn.2.1⟩,?_⟩
  obtain ⟨K,hK⟩ : ∃ K : ℝ, ∀ᶠ n in atTop, patternRisk S f n ≤ K := by
    obtain ⟨η,hη1,hS⟩ := exists_fine S
    refine ⟨slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) + 1/η + 1,?_⟩
    filter_upwards [(empirical_transfer S h (count_approximation h)).eventually
      (gt_mem_nhds zero_lt_one),scale_top.eventually (eventually_ge_atTop 1)] with n h3 hm
    have h4 : whiteRisk S f (widthScale n) ≤ _ :=
      hS.mean_bound hη1 h.dens.toSignal (density_clock h _ hm) (white_mass h _).le hm
    linarith
  exact excess_tendsto (fun n => integral_nonneg fun _ => loss_nonneg _ _ _) he hK
    (h2.mono fun n hn => hn.2)

/-- The same rule in the words of `pattern_limit`. Either all pieces are powers of one number, or
the risk of the rule has a limit with one constant for all densities, the constant of the oracle. -/
theorem tree_rule_limit [Nonempty ι] (S : ι → Pattern) :
    (∃ r ∈ Ioo (0:ℝ) 1, ∀ i j, ∃ a : ℕ, (S i).p j = r^a) ∨
      ∃ L : ℝ, sharpC < L ∧ ∃ T : ∀ n : ℕ, (Fin n → ℝ) → PTree S,
        (∀ n U, MeasurableSet {X | T n X = U}) ∧ ∀ f : ℝ → ℝ, H1Density f →
          Tendsto (patternRisk S f) atTop (𝓝 (L * J f)) ∧
          Tendsto (treeRisk T f) atTop (𝓝 (L * J f)) := by
  refine (pattern_limit S).imp_right fun ⟨L,hL,h⟩ => ?_
  obtain ⟨T,hT,H⟩ := tree_rule S
  refine ⟨L,hL,T,hT,fun f hf => ⟨h f hf,?_⟩⟩
  simpa using (H f hf).2.add (h f hf)

end OracleCount.ClassRule
