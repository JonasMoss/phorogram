module

public import TautString.Basic
public import SharpRisk.BlockCounts

/-! # Joint limit of finitely many counts

`cells_weak`: the scaled count errors of m adjacent cells near a point converge jointly in law to
independent standard normal variables, if the scaled cell probabilities tend to 1. This is
`cellVec_tendsto` of `SharpRisk/BlockCounts.lean` for a general mesh. `cells_closed` is the bound
for closed sets that follows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {m n : ℕ} {f g : ℝ → ℝ} {z : ℕ → ℕ → ℝ} {s : ℕ → ℝ}

/-- Scaled count errors of the first m cells of the mesh z. -/
def errVec (f : ℝ → ℝ) {n : ℕ} (s : ℝ) (z : ℕ → ℝ) (m : ℕ) (X : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun l : Fin m => s * (n * massErr f X (z l) (z (l+1)))

theorem errVec_measurable (f : ℝ → ℝ) (n : ℕ) (s : ℝ) (z : ℕ → ℝ) (m : ℕ) :
    Measurable (errVec f (n := n) s z m) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun l => ?_)
  exact ((measurable_massErr_left f n _ _).const_mul _).const_mul _

theorem errVec_inner (f : ℝ → ℝ) (s : ℝ) (z : ℕ → ℝ) (X : Fin n → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    ⟪errVec f s z m X, t⟫ = ∑ i, s * cellLin f z (fun l => t l) (X i) := by
  rw [← Finset.mul_sum, cellLin_sum, Finset.mul_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [errVec, RCLike.inner_apply, conj_trivial]
  ring

/-- **Joint limit of the counts.** -/
theorem cells_weak (hD : Dens f g) (hz : ∀ n, Monotone (z n)) (hs0 : ∀ n, 0 ≤ s n)
    (hs : Tendsto s atTop (𝓝 0)) (h01 : ∀ᶠ n in atTop, 0 ≤ z n 0 ∧ z n m ≤ 1)
    (hp : ∀ l < m, Tendsto (fun n : ℕ => n * s n ^ 2 * cellProb f (z n) l) atTop (𝓝 1))
    (hp0 : ∀ l < m, Tendsto (fun n : ℕ => cellProb f (z n) l) atTop (𝓝 0))
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin m))) =
      (iidLaw (densLaw f) n).map (errVec f (s n) (z n) m))
    (hν : (ν : Measure (EuclideanSpace ℝ (Fin m))) = gaussLaw.map (limitVec 1 m)) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  have := hD.prob
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [hμ, hν]
  rw [limitVec_charFun zero_le_one, one_mul]
  let s' (n : ℕ) : ℝ := if 0 ≤ z n 0 ∧ z n m ≤ 1 then s n else 0
  have hs' : ∀ᶠ n in atTop, s' n = s n := h01.mono fun n h => ite_eq_left h
  have hs'0 (n : ℕ) : 0 ≤ s' n := by simp only [s']; split_ifs <;> simp [hs0]
  have hsl : Tendsto s' atTop (𝓝 0) := (tendsto_congr' hs').mpr hs
  have hβ : Tendsto (fun n => s' n * ∑ l, |t l|) atTop (𝓝 0) := by simpa using hsl.mul_const _
  have hvar : Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, (s' n * cellLin f (z n) (fun l => t l) u)^2
      ∂densLaw f) atTop (𝓝 (∑ l, t l ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ => ∑ l : Fin m, t l ^ 2 * (n * s n ^ 2 * cellProb f (z n) l) -
        (∑ l : Fin m, t l * cellProb f (z n) l) *
          ∑ l : Fin m, t l * (n * s n ^ 2 * cellProb f (z n) l)) atTop
        (𝓝 (∑ l, t l ^ 2 * 1 - (∑ l, t l * 0) * ∑ l, t l * 1)) :=
      (tendsto_finsetSum _ fun (l : Fin m) _ => (hp l l.isLt).const_mul _).sub
        ((tendsto_finsetSum _ fun (l : Fin m) _ => (hp0 l l.isLt).const_mul _).mul
          (tendsto_finsetSum _ fun (l : Fin m) _ => (hp l l.isLt).const_mul _))
    simp only [mul_one, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [h01, hs'] with n hn hn'
    simp only [hn', mul_pow]
    rw [integral_const_mul, cellLin_sq hD (hz n) hn.1 hn.2]
    have e1 : ∑ l : Fin m, t l ^ 2 * (n * s n ^ 2 * cellProb f (z n) l) =
        n * s n ^ 2 * ∑ l : Fin m, t l ^ 2 * cellProb f (z n) l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ l : Fin m, t l * (n * s n ^ 2 * cellProb f (z n) l) =
        n * s n ^ 2 * ∑ l : Fin m, t l * cellProb f (z n) l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2]; ring
  refine (tendsto_congr' ?_).mp (charFun_row (μ := densLaw f)
    (Y := fun n u => s' n * cellLin f (z n) (fun l => t l) u)
    (fun n => (cellLin_measurable f _ _).const_mul _) (fun n u => ?_) hβ (fun n => ?_) hvar)
  · filter_upwards [hs'] with n hn
    rw [charFun_apply, integral_map (errVec_measurable f n _ _ _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [errVec_inner, hn]
    rw [mul_comm]
  · rw [abs_mul, abs_of_nonneg (hs'0 n)]
    by_cases h : 0 ≤ z n 0 ∧ z n m ≤ 1
    · exact mul_le_mul_of_nonneg_left (cellLin_bound hD (hz n) h.1 h.2 u) (hs'0 n)
    · simp [s', h]
  · rw [integral_const_mul]
    by_cases h : 0 ≤ z n 0 ∧ z n m ≤ 1
    · rw [cellLin_mean hD (hz n) h.1 h.2, mul_zero]
    · simp [s', h]

/-- The probability that the scaled count errors are in a closed set. -/
theorem cells_closed (hD : Dens f g) (hz : ∀ n, Monotone (z n)) (hs0 : ∀ n, 0 ≤ s n)
    (hs : Tendsto s atTop (𝓝 0)) (h01 : ∀ᶠ n in atTop, 0 ≤ z n 0 ∧ z n m ≤ 1)
    (hp : ∀ l < m, Tendsto (fun n : ℕ => n * s n ^ 2 * cellProb f (z n) l) atTop (𝓝 1))
    (hp0 : ∀ l < m, Tendsto (fun n : ℕ => cellProb f (z n) l) atTop (𝓝 0))
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : IsClosed A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real {X | errVec f (s n) (z n) m X ∈ A} ≤
      gaussLaw.real {g | limitVec 1 m g ∈ A} + ε := by
  have := hD.prob
  have hmap (n : ℕ) : IsProbabilityMeasure
      ((iidLaw (densLaw f) n).map (errVec f (s n) (z n) m)) := inferInstance
  have hL := limitVec_measurable 1 m
  have hmap' : IsProbabilityMeasure (gaussLaw.map (limitVec 1 m)) := inferInstance
  have h := cells_weak hD hz hs0 hs h01 hp hp0 (μ := fun n => ⟨_, hmap n⟩) (ν := ⟨_, hmap'⟩)
    (fun _ => rfl) rfl
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hA
  have h2 : limsup (fun n => (iidLaw (densLaw f) n).map (errVec f (s n) (z n) m) A) atTop <
      ENNReal.ofReal (gaussLaw.real {g | limitVec 1 m g ∈ A} + ε) := by
    refine lt_of_le_of_lt h1 ?_
    change gaussLaw.map (limitVec 1 m) A < _
    rw [Measure.map_apply hL hA.measurableSet]
    change gaussLaw {g | limitVec 1 m g ∈ A} < _
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  filter_upwards [eventually_lt_of_limsup_lt h2] with n hn
  rw [Measure.map_apply (errVec_measurable f n _ _ _) hA.measurableSet] at hn
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hn.le

end OracleCount.TautString
