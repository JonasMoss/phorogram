module
public import HistogramAIC.LikelihoodGapBudget
public import Count.Blocks
public import Count.Condition
import Mathlib.Tactic

/-! Independent records on the physical histogram grid.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.PoissonGrid

variable {n j : ℕ}

abbrev law (n : ℕ) := poissonSample linearLaw n
def atom (n : ℕ) := (poissonMeasure (n:ℝ≥0)).real {n}

theorem atom_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → 1 ≤ C*√n*atom n := by
  obtain ⟨C,hC,h⟩ := poisson_atom_bounds
  exact ⟨C,hC,fun n hn => (h n hn).1⟩

def sample (n : ℕ) (w : Batch) : Sample n :=
  if he : w.1 = n then he ▸ w.2 else 0

@[simp] theorem sample_draw (X : Sample n) : sample n (draw n X) = X := by
  simp [sample,draw]

theorem sample_meas (n : ℕ) : Measurable (sample n) := by
  apply measurable_batch
  intro m
  by_cases he : m = n
  · subst m
    simp only [sample_draw]
    exact measurable_id
  · simp [sample,draw,he,measurable_const]

theorem condition (n : ℕ) (s : Set (Sample n)) (hs : MeasurableSet s) :
    (law n).real ({w | w.1 = n} ∩ sample n ⁻¹' s) = atom n * (iid n).real s := by
  rw [inter_comm,law,poissonSample_event ((sample_meas n) hs)]
  have he : draw n ⁻¹' (sample n ⁻¹' s) = s := by ext; simp
  rw [he]
  rfl

def cell (i : Fin (j+1)) (t : ℝ) := Ioc (start i) (min (stop i) t)
def record (i : Fin (j+1)) (w : Batch) (t : ℝ) := countIn (cell i t) w

theorem record_meas (i : Fin (j+1)) : Measurable (record i) :=
  Measurable.of_eval fun _ => measurable_countIn measurableSet_Ioc

theorem disjoint : Pairwise (fun i k : Fin (j+1) =>
    Disjoint (Ioc (start i) (stop i)) (Ioc (start k) (stop k))) := by
  have h (i k : Fin (j+1)) (hik : i < k) : stop i ≤ start k :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show i.val + 1 ≤ k.val by omega)) (by positivity)
  intro i k hik
  apply Set.disjoint_left.mpr
  intro x hi hk
  rcases lt_or_gt_of_ne hik with hl|hl
  · exact hk.1.not_ge (hi.2.trans (h i k hl))
  · exact hi.1.not_ge (hk.2.trans (h k i hl))

theorem independent (n j : ℕ) : iIndepFun (record (j:=j)) (law n) :=
  independent_regions linearLaw n (S:=cell) disjoint (fun _ _ => measurableSet_Ioc)
    (fun _ _ _ hx => ⟨hx.1,hx.2.trans (min_le_left _ _)⟩)

abbrev Score (j : ℕ) := Fin (j+1) → (ℝ → ℕ) → ℝ

def total (S : Score j) (X : Sample n) := ∑ i, S i (record i (draw n X))

def mean (n : ℕ) (S : Score j) :=
  ∑ i, ∫ w, S i (record i w) ∂law n

/-- A bounded score can be any measurable function of the whole local
count process. The exceptional set is needed only for matching the
fixed-sample statistic to the sum. -/
theorem representation {R : ℝ} {A : Set (Sample n)} {f : Sample n → ℝ}
    (S : Score j) (hm : ∀ i, Measurable (S i))
    (hb : ∀ i w, |S i (record i w)| ≤ R)
    (hf : Measurable f) (eq : ∀ X ∉ A, f X = total S X - mean n S) :
    IndependentSum A (j+1) (2*R) (atom n) f := by
  let Z := fun i w => S i (record i w)
  let μ := law n
  let c := fun i => ∫ w, Z i w ∂μ
  let Y := fun i w => Z i w - c i
  have zm (i) : Measurable (Z i) := (hm i).comp (record_meas i)
  have zb (i) : ∀ᵐ w ∂μ, ‖Z i w‖ ≤ R :=
    ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb i w
  have zc (i) : |c i| ≤ R := by
    simpa [μ,c,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (zb i)
  refine ⟨hf,Batch,inferInstance,μ,inferInstance,{w | w.1 = n},sample n,Y,
    condition n,?_,?_,?_,?_,?_⟩
  · exact (independent n j).comp (fun i z => S i z - c i)
      (fun i => (hm i).sub measurable_const)
  · exact fun i => ((zm i).sub measurable_const).aemeasurable
  · intro i
    exact ae_of_all _ fun w => by
      change Z i w - c i ∈ Icc (- (2*R)) (2*R)
      obtain ⟨h1,h2⟩ := abs_le.mp (show |Z i w| ≤ R from hb i w)
      obtain ⟨h3,h4⟩ := abs_le.mp (zc i)
      exact ⟨by linarith,by linarith⟩
  · intro i
    have h := Integrable.of_bound (zm i).aestronglyMeasurable R (zb i)
    unfold Y
    rw [integral_sub h (integrable_const _)]
    simp [c,μ]
  · apply ae_of_all
    rintro ⟨m,X⟩ he hx
    change m = n at he
    subst m
    change sample n (draw n X) ∉ A at hx
    rw [sample_draw] at hx
    change f (sample n (draw n X)) = _
    rw [sample_draw,eq X hx,total,mean,← Finset.sum_sub_distrib]
    rfl

structure Family (j : ℕ) where
  mesh : Finset ℝ
  nonempty : mesh.Nonempty
  step : ℝ
  pos : 0 < step
  score : Fin 3 → ℝ → Score j
  meas : ∀ k p i, Measurable (score k p i)
  bound : ℝ
  nonneg : 0 ≤ bound
  bounded : ∀ k p, p ∈ mesh → ∀ i w, |score k p i (record i w)| ≤ bound

namespace Family
variable (F : Family j)

def blocks (n : ℕ) : BlocksAt n :=
  let opt := fun k : ℕ => Finset.exists_min_image F.mesh
    (fun p => mean n (F.score 0 p) + p*(k+1:ℕ)) F.nonempty
  { mesh := F.mesh
    step := F.step
    pos := F.pos
    base := fun X p => total (F.score 0 p) X
    plus := fun X p => total (F.score 1 p) X
    minus := fun X p => total (F.score 2 p) X
    w := fun p => mean n (F.score 0 p)
    wp := fun p => mean n (F.score 1 p)
    wm := fun p => mean n (F.score 2 p)
    price := fun k => (opt k).choose
    mem := fun k => (opt k).choose_spec.1
    opt := fun k => (opt k).choose_spec.2 }

theorem residual (A : Set (Sample n)) (i : ↥(F.blocks n).mesh × Fin 3) :
    IndependentSum A (j+1) (2*F.bound) (atom n) ((F.blocks n).residuals i) := by
  obtain ⟨p,k⟩ := i
  have eq (X : Sample n) : (F.blocks n).residuals (p,k) X =
      total (F.score k p) X - mean n (F.score k p) := by
    fin_cases k <;> simp [BlocksAt.residuals,blocks]
  apply representation (F.score k p) (F.meas k p) (F.bounded k p p.property) _ (fun X _ => eq X)
  simp_rw [funext eq]
  exact (Finset.measurable_sum _ (fun i _ =>
    (F.meas k p i).comp ((record_meas i).comp (measurable_draw n)))).sub measurable_const

theorem concentrate (n : ℕ) (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    let D := F.blocks n
    ∃ B : Set (Sample n), MeasurableSet B ∧
      (iid n).real B ≤ D.budget (j+1) (2*F.bound) (atom n) e ∧
      ∀ X ∉ B, (∀ p ∈ D.mesh, |D.base X p-D.w p| ≤ D.step*e) ∧
        (∀ p ∈ D.mesh, D.plus X p ≤ D.wp p+D.step*e) ∧
        (∀ p ∈ D.mesh, D.minus X p ≤ D.wm p+D.step*e) := by
  have hp : 0 < atom n := poissonMeasure_real_singleton_pos n (by positivity : 0 < (n:ℝ≥0))
  obtain ⟨B,hm,hb,h⟩ := BlocksAt.concentrate MeasurableSet.empty
    (mul_nonneg (by norm_num) F.nonneg) hp he (F.residual (n:=n) ∅)
  exact ⟨B,hm,hb,fun X => h X (notMem_empty _)⟩

end Family
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.PoissonGrid
