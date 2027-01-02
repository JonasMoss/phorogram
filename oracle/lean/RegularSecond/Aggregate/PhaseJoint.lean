module

public import RegularSecond.Aggregate.PhaseRate

/-! # Quantitative transfer from the pilot score to recovery and expected regret -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineGap

variable {f f' : ℝ → ℝ}


/-- A common comparison with one hindsight pair. No measurability of the
witness or of the event is needed. -/
def accurate (f : ℝ → ℝ) (t : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ j ∈ menu n, ∃ q : Fin 8, loss f (1/j) (edge j q) X = bestLoss eightGrids f X ∧
    ∀ a ∈ lineMultipliers, errorAt f a X j q -
      errorAt f a X (pick X) (phase (pick X) X) ≤ t

def pilotTail (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  (sampleLaw f n).real {X | ¬ accurate f t X}

def fluctuation (f' : ℝ → ℝ) (n : ℕ) := √(lineCount f' n) / n

theorem accurate_le (hf : LineH1 univ f f') :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) t, accurate f t X →
      selected f X - bestLoss eightGrids f X ≤ t := by
  filter_upwards [Origins.pick_spec edge,menu_pos,eventually_gt_atTop 0] with n hp hm hn X t h
  obtain ⟨j,hj,q,he,ha⟩ := h
  obtain ⟨hw,hs⟩ := hp X
  obtain ⟨a,hi,hu⟩ := Origins.compare_grids edge hf.sq hn X (hm _ hw) (hm _ hj)
    (phase (pick X) X) q (hs j hj q).1
  rw [← he]
  exact hu.trans (ha a hi)

theorem failure_rate (hf : LineH1 univ f f') :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ η ∈ Icc (0:ℝ) 1,
      (sampleLaw f n).real {X | ¬ Recovers f X} ≤
        pilotTail f n (η * gapScale f' n) + K * (η + (n:ℝ)^(-(1/400):ℝ)) := by
  obtain ⟨K,hK,h⟩ := gap_eight_rate hf
  refine ⟨K,hK,?_⟩
  filter_upwards [h,accurate_le hf,Origins.pick_spec edge,menu_pos] with n ht hu hp hm η he
  have := (hf.weak domain).isProbability_sample n
  have hη := he.1
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    (le_refl (pilotTail f n (η * gapScale f' n)))
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (ht η he))))
  intro X hX
  by_cases ha : accurate f (η * gapScale f' n) X
  · right
    have hsel := sub_le_iff_le_add'.mp (hu X _ ha)
    have hpos := hm _ (hp X).1
    by_contra hno
    apply hX
    refine ⟨hpos,fun k hk p hne => ?_⟩
    by_contra! hle
    exact hno ⟨pick X,k,phase (pick X) X,p,hpos,hk,hne,hsel,hle.trans hsel⟩
  · exact .inl ha

private theorem two_events {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {L : α → ℝ} (hi : Integrable L μ) (E F : Set α) {t M : ℝ} (ht : 0 ≤ t) (_hM : 0 ≤ M)
    (h0 : ∀ x ∉ E, L x ≤ 0) (h1 : ∀ x ∉ F, L x ≤ t) (h2 : ∀ x, L x ≤ M) :
    ∫ x, L x ∂μ ≤ t * μ.real E + M * μ.real F := by
  let A := toMeasurable μ E
  let B := toMeasurable μ F
  have ia := (integrable_const (μ := μ) t).indicator (measurableSet_toMeasurable μ E)
  have ib := (integrable_const (μ := μ) M).indicator (measurableSet_toMeasurable μ F)
  refine (integral_mono hi (ia.add ib) ?_).trans_eq ?_
  · intro x
    change L x ≤ A.indicator (fun _ => t) x + B.indicator (fun _ => M) x
    by_cases hb : x ∈ B
    · rw [indicator_of_mem hb]
      exact (h2 x).trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => ht) _))
    rw [indicator_of_notMem hb,add_zero]
    by_cases ha : x ∈ A
    · rw [indicator_of_mem ha]
      exact h1 x (fun h => hb (subset_toMeasurable μ F h))
    rw [indicator_of_notMem ha]
    exact h0 x (fun h => ha (subset_toMeasurable μ E h))
  · simp only [Pi.add_apply]
    rw [integral_add ia ib,integral_indicator (measurableSet_toMeasurable μ E),
      integral_indicator (measurableSet_toMeasurable μ F),setIntegral_const,setIntegral_const]
    simp only [Measure.real,measure_toMeasurable,smul_eq_mul,mul_comm]

private theorem zero_if_recovers {n : ℕ} {X : Fin n → ℝ} (h : Recovers f X) :
    selected f X - bestLoss eightGrids f X ≤ 0 := by
  have : Nonempty eightGrids := ⟨⟨_,eight_covers _ h.1 0⟩⟩
  apply sub_nonpos.mpr
  apply le_ciInf
  rintro ⟨G,hG⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hG
  obtain ⟨m,hm,rfl⟩ := hp
  by_cases he : (pick X,phase (pick X) X) = (m,p)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact le_rfl
  exact (h.2 m hm p he).le

/-- At the coarser threshold only the probability of an unusually large
pilot error is charged the worst-case loss. -/
theorem mean_rate (hf : LineH1 univ f f') :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 0 ≤ A →
      (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) / fluctuation f' n ≤
        A * (sampleLaw f n).real {X | ¬ Recovers f X} +
        2 * (n:ℝ)^2 * pilotTail f n (A * fluctuation f' n) := by
  filter_upwards [hf.scale_facts domain 1,Origins.selected_integrable edge hf,accurate_le hf,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ x, f x ^ 2),menu_le,menu_pos,Origins.pick_spec edge]
    with n ⟨hn,hM,_,_,_⟩ hi hu hq hle hp hw A hA
  have := (hf.weak domain).isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < fluctuation f' n := div_pos (sqrt_pos.mpr (by linarith)) hn'
  have htop : 2*(n:ℝ) ≤ 2*n^2 * fluctuation f' n := by
    have h1 := Real.one_le_sqrt.mpr hM.le
    unfold fluctuation
    field_simp
    linarith
  rw [div_le_iff₀ hs]
  refine (two_events (hi.sub (eight_integrable hf n)) {X | ¬ Recovers f X}
    {X | ¬ accurate f (A * fluctuation f' n) X} (mul_nonneg hA hs.le)
    (show 0 ≤ 2*(n:ℝ) by positivity) (fun X h => zero_if_recovers (not_not.mp h))
    (fun X h => hu X _ (not_not.mp h)) ?_).trans ?_
  · intro X
    have hmem := (hw X).1
    have hpos := hp _ hmem
    have hmn : (pick X:ℝ) ≤ n := by exact_mod_cast hle _ hmem
    have hb := loss_le_weak (a := edge (pick X) (phase (pick X) X))
      (h := 1 / pick X) (hf.weak domain) (by positivity) hn X
    rw [one_div_one_div] at hb
    change selected f X - bestLoss eightGrids f X ≤ _
    unfold selected Origins.selected
    linarith only [hb,hq,hmn,bestLoss_nonneg eightGrids f X]
  · unfold pilotTail
    rw [add_mul]
    apply add_le_add
    · exact le_of_eq (by ring)
    · rw [mul_right_comm (2*(n:ℝ)^2)]
      exact mul_le_mul_of_nonneg_right htop measureReal_nonneg

/-- Joint finite-sample reduction. The tolerance can depend on n. -/
theorem joint_rate (hf : LineH1 univ f f') :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ η ∈ Icc (0:ℝ) 1, ∀ A : ℝ, 0 ≤ A →
      (sampleLaw f n).real {X | ¬ Recovers f X} +
        (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) / fluctuation f' n ≤
      (1+A) * (pilotTail f n (η * gapScale f' n) + K * (η + (n:ℝ)^(-(1/400):ℝ))) +
        2 * (n:ℝ)^2 * pilotTail f n (A * fluctuation f' n) := by
  obtain ⟨K,hK,h⟩ := failure_rate hf
  refine ⟨K,hK,?_⟩
  filter_upwards [h,mean_rate hf] with n hp hm η he A hA
  linarith only [hm A hA, mul_le_mul_of_nonneg_left (hp η he) (show 0 ≤ 1+A by positivity)]

end OracleCount.RegularSecond.Aggregate.Phases
