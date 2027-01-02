module
public import RegularSecond.AIC.Secants
public import RegularSecond.AIC.Mixing

/-! # Regular likelihood scores on the actual sample space
See oracle/notes/regular-ranking.md section 15.1. -/
open MeasureTheory Filter Finset Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {n m : ℕ}

def data (m : ℕ) (X : Fin n → ℝ) : Fin m → Fin (n+1) :=
  fun j => ⟨count (1 / m) 0 X (j.val:ℤ), Nat.lt_succ_of_le (count_le _ _ X _)⟩

def masses (v : Fin m → Fin (n+1)) (j : ℕ) : ℝ :=
  if h : j < m then (v ⟨j,h⟩).val / (n:ℝ) else 0

theorem statistic (hf : UnitH1 f f') (g : (ℕ → ℝ) → ℝ) :
    Integrable (fun X : Fin n → ℝ => g (masses (data m X))) (sampleLaw f n) := by
  have := hf.isProbability_sample n
  have h : Measurable (@data n m) := by
    apply Measurable.of_eval
    intro j
    let g : ℕ → Fin (n+1) := fun i => ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    convert (measurable_of_countable g).comp (measurable_count (1/m) 0 n (j.val:ℤ)) using 1
    funext X
    exact Fin.ext (min_eq_left (count_le _ _ X _)).symm
  let a := fun v : Fin m → Fin (n+1) => g (masses v)
  refine Integrable.of_bound ((measurable_of_countable a).comp h).aestronglyMeasurable
    (∑ v, ‖a v‖) (.of_forall fun X => ?_)
  exact single_le_sum (f := fun v => ‖a v‖) (fun _ _ => norm_nonneg _) (mem_univ (data m X))

theorem normalized (hm : 0 < m) (hn : 0 < n) {X : Fin n → ℝ} (hx : Inside X) :
    ∑ j ∈ range m, masses (data m X) j = 1 := by
  have e (j : ℕ) (hj : j ∈ range m) :
      masses (data m X) j = cells m X j / n := by
    simp [masses, data, cells, mem_range.mp hj]
  rw [sum_congr rfl e, ← sum_div, div_eq_iff (by positivity : (n:ℝ) ≠ 0), one_mul]
  simp only [cells, count_eq_sum]
  rw [sum_comm]
  have eq (i : Fin n) : ∃ j ∈ range m, (j:ℤ) = bin (1/m) 0 (X i) := by
    by_contra! h
    exact cell_outside hm h ((bin_eq_iff (by positivity)).mp rfl) (hx i)
  have a (i : Fin n) : ∑ j ∈ range m,
      (if bin (1/m) 0 (X i) = (j:ℤ) then (1:ℝ) else 0) = 1 := by
    obtain ⟨j,hj,h⟩ := eq i
    simp only [← h, Nat.cast_inj, sum_ite_eq, hj, ite_true]
  simp only [a]
  simp

def train (matched : Bool) (m : ℕ) (X : Fin n → ℝ) :=
  let u := masses (data m X);
  -empirical m u (if matched then evaluated n m u else u)

def test (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  -empirical m (pr f m) (evaluated n m (masses (data m X)))

def kl (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  (∫ x in (0:ℝ)..1, f x * log (f x)) + test f m X

def classical (m : ℕ) (X : Fin n → ℝ) :=
  train false m X + (m - 1 : ℝ)/n

def ideal (f : ℝ → ℝ) (matched : Bool) (m : ℕ) (X : Fin n → ℝ) :=
  corrected (sampleLaw f n) (train matched m) (test f m) X

theorem ideal_difference (hf : UnitH1 f f') (hn : 1 < n) :
    ∀ᵐ X ∂sampleLaw f n, ∀ m : ℕ, 0 < m →
      |ideal f true m X - ideal f false m X| ≤ 2 / (n-1:ℝ) := by
  have := hf.isProbability_sample n
  apply ae_all_iff.mpr
  intro m
  by_cases hm : 0 < m
  · refine Eventually.mono (perfect_mixing (μ := sampleLaw f n)
      (u := fun X => masses (data m X)) (test := test f m) hn hm ?_ ?_ ?_ ?_)
      (fun X h _ => h)
    · filter_upwards [hf.ae_mem n] with X hx
      exact ⟨fun j hj => by simp only [masses, dite_eq_left (mem_range.mp hj)]; positivity,
        normalized hm (by omega) hx⟩
    · exact statistic hf (fun u => -empirical m u (evaluated n m u))
    · exact statistic hf (fun u => -empirical m u u)
    · exact statistic hf (fun u => -empirical m (pr f m) (evaluated n m u))
  · exact .of_forall fun _ h => (hm h).elim

end OracleCount.RegularSecond.AIC.LogScore
