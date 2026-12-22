module

public import Count.ListedTail

/-! Arbitrary countably many fixed state thresholds are allowed.
For each threshold and pre-jump count there is at most one possible hit
time, which is a deterministic time regardless of the path. -/

open MeasureTheory Set Filter Real ProbabilityTheory OracleCount.Dyadic
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} {ε R y : ℝ} {j k : ℕ} {g g' : ℝ → ℝ}

def FewBreaks (g : ℝ → ℝ) : Prop := {x | ¬ ContinuousAt g x}.Countable

theorem fewBreaks_of_continuous (h : Continuous g) : FewBreaks g := by
  exact (Set.countable_empty.mono fun x hx => (hx h.continuousAt).elim)

theorem fewBreaks_sign (b : ℝ) : FewBreaks (fun x => if b < x then 1 else 0) := by
  refine (countable_singleton b).mono ?_
  intro x hx
  by_contra hne
  apply hx
  rcases lt_or_gt_of_ne (show x ≠ b from hne) with h | h
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [Iio_mem_nhds h] with t ht
    exact (ite_eq_right (not_lt.mpr (le_of_lt (show t < b from ht)))).symm
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact (ite_eq_left (show b < t from ht)).symm

/-- Countability holds even after taking the union over all finite paths. -/
theorem FewBreaks.countable_hits (h : FewBreaks g) (he : 0 < ε) (z : ℝ) :
    {t : ℝ | ∃ τ : Finset ℝ, ¬ ContinuousAt g (preState ε τ t - z)}.Countable := by
  let S (n : ℕ) := (fun b : ℝ => ε * (ε * n - (b + z))) '' {b | ¬ ContinuousAt g b}
  have hs : (⋃ n, S n).Countable := countable_iUnion fun n => Set.Countable.image h _
  refine hs.mono ?_
  rintro t ⟨τ, ht⟩
  refine mem_iUnion.mpr ⟨(τ.filter (· < t)).card, preState ε τ t - z, ht, ?_⟩
  rw [preState, Finset.sum_boole]
  field_simp
  ring

/-- One countable exceptional set includes every mesh point, every dyadic
endpoint and every possible state discontinuity for the fixed code. -/
theorem listed_exceptional_times (he : 0 < ε) (hg : FewBreaks g) (hg' : FewBreaks g')
    (c : ListCode R y j k) :
    ∃ S : Set ℝ, S.Countable ∧ (∀ n i : ℕ, (i:ℝ)/n ∈ S) ∧
      ∀ t ∉ S, ∀ τ : Finset ℝ, Tendsto (listed g g' c (preState ε τ)) (𝓝[<] t)
        (𝓝 (listed g g' c (preState ε τ) t)) := by
  let A := range fun p : ℕ × ℕ => (p.2:ℝ)/p.1
  let B := ⋃ i, {t : ℝ | ∃ τ : Finset ℝ,
    ¬ ContinuousAt g (preState ε τ t - (c i).fine)}
  let C := ⋃ i, {t : ℝ | ∃ τ : Finset ℝ,
    ¬ ContinuousAt g' (preState ε τ t - (c i).coarse)}
  have hs : (A ∪ (B ∪ C)).Countable := (countable_range _).union
    ((countable_iUnion fun i => hg.countable_hits he (c i).fine).union
      (countable_iUnion fun i => hg'.countable_hits he (c i).coarse))
  refine ⟨_, hs, fun n i => Or.inl ⟨(n,i), rfl⟩, ?_⟩
  intro t ht τ
  apply listed_left_at c _ _ (preState_left _ _ _)
  · intro d i heq
    apply ht
    refine Or.inl ⟨(2^d,i), ?_⟩
    simp [heq, left, width, div_eq_mul_inv]
  · intro i
    by_contra hi
    exact ht (Or.inr (Or.inl (mem_iUnion.mpr ⟨i, τ, hi⟩)))
  · intro i
    by_contra hi
    exact ht (Or.inr (Or.inr (mem_iUnion.mpr ⟨i, τ, hi⟩)))

theorem listed_bernstein_off [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → Finset ℝ} (he : 0 < ε)
    (hx : ∀ n k, k < n → Measurable (cellData τ n k))
    (hlaw : ∀ n k, k < n → P.map (cellData τ n k) = poissonMeasure (cellRate ε n k))
    (hi : ∀ n, iIndepFun (fun k : Fin n => cellData τ n k.val) P)
    (hτ : ∀ᵐ w ∂P, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1)
    (hg : FewBreaks g) (hg' : FewBreaks g') (c : ListCode R y j k) :
    ∀ v x : ℝ, 0 < v → 0 < x →
      P.real {w | boundary ε v x < |realization ε (τ w) (listed g g' c (preState ε (τ w)))| ∧
        timeVariance (listed g g' c (preState ε (τ w))) ≤ v} ≤ 2 * exp (-x) := by
  intro v x hv hp
  refine realization_bernstein (H := fun w => listed g g' c (preState ε (τ w)))
    (τ := τ) (A := listedPolicy ε g g' c) he hv hp hx hlaw hi
    (fun n i _ u => listed_abs _ _ _ _ _) ?_
  obtain ⟨S, hs, hm, ht⟩ := listed_exceptional_times he hg hg' c
  have htime : ∀ᵐ t ∂volume, t ∉ S := by
    rw [ae_iff]
    simpa using hs.measure_zero volume
  have ha : ∀ᵐ w ∂P, ∀ t ∈ S, t ∉ τ w :=
    (ae_ball_iff hs).mpr fun t _ => cellData_no_fixed_jump hx hlaw hτ t
  filter_upwards [hτ, ha] with w hu hn
  exact meshPath_of_finset hu (listed_abs _ _ _ _)
    (htime.mono fun t h _ => ht t h (τ w)) (fun t h => ht t (fun h' => hn t h' h) (τ w))
    (fun n i h => listedPolicy_eq hu h (hn _ (hm n i)) ε g g' c) (fun _ _ _ => rfl)

end OracleCount
