module

public import Count.JointShift

/-! The dyadic chain for tests multiplied by a fixed weight, such as the
indicator of a deterministic set of times. The weight never increases the
variance of an increment, so the entropy argument is unchanged. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- A deterministic weight bounded by one and continuous off a countable set. -/
structure Weight (χ : ℝ → ℝ) : Prop where
  bound : ∀ t, |χ t| ≤ 1
  breaks : {t | ¬ ContinuousAt χ t}.Countable

variable {Ω : Type*} {ε R y C : ℝ} {j k : ℕ} {g g' χ : ℝ → ℝ}

theorem Weight.mul_le (h : Weight χ) {a : ℝ} (ha : |a| ≤ 1) (t : ℝ) : |χ t * a| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.bound t)).trans ha

theorem weighted_bernstein [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ) (hχ : Weight χ)
    (hg : FewBreaks g) (hg' : FewBreaks g') (c : ListCode R y j k) :
    ∀ v x : ℝ, 0 < v → 0 < x →
      P.real {w | boundary ε v x <
          |realization ε (τ w) (fun t => χ t * listed g g' c (preState ε (τ w)) t)| ∧
        timeVariance (fun t => χ t * listed g g' c (preState ε (τ w)) t) ≤ v} ≤ 2 * exp (-x) := by
  intro v x hv hp
  refine realization_bernstein (H := fun w t => χ t * listed g g' c (preState ε (τ w)) t)
    (τ := τ) (A := fun n i p => χ ((i:ℝ)/n) * listedPolicy ε g g' c n i p) h.positive hv hp
    h.measurable h.law h.independent
    (fun n i _ u => hχ.mul_le (listed_abs _ _ _ _ _) _) ?_
  obtain ⟨S, hs, hm, ht⟩ := listed_exceptional_times h.positive hg hg' c
  have hs' : (S ∪ {t | ¬ ContinuousAt χ t}).Countable := hs.union hχ.breaks
  have hl (t : ℝ) (h' : t ∉ S ∪ {t | ¬ ContinuousAt χ t}) (s : Finset ℝ) :
      Tendsto (fun t => χ t * listed g g' c (preState ε s) t) (𝓝[<] t)
        (𝓝 (χ t * listed g g' c (preState ε s) t)) := by
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at h'
    exact (h'.2.tendsto.mono_left nhdsWithin_le_nhds).mul (ht t h'.1 s)
  have htime : ∀ᵐ t ∂volume, t ∉ S ∪ {t | ¬ ContinuousAt χ t} :=
    measure_eq_zero_iff_ae_notMem.mp (hs'.measure_zero volume)
  have ha : ∀ᵐ w ∂P, ∀ t ∈ S ∪ {t | ¬ ContinuousAt χ t}, t ∉ τ w :=
    (ae_ball_iff hs').mpr fun t _ => cellData_no_fixed_jump h.measurable h.law h.times t
  filter_upwards [h.times, ha] with w hu hn
  exact meshPath_of_finset hu (fun t => hχ.mul_le (listed_abs _ _ _ _ _) _)
    (htime.mono fun t h _ => hl t h (τ w)) (fun t h => hl t (fun h' => hn t h' h) (τ w))
    (fun n i h => congrArg (χ ((i:ℝ)/n) * ·)
      (listedPolicy_eq hu h (hn _ (Or.inl (hm n i))) ε g g' c)) (fun _ _ _ => rfl)

/-- The simultaneous event with the weight inserted in the catalogue only. -/
structure WeightedEvent (χ z : ℝ → ℝ) (τ : Finset ℝ) (g : Rules) (C ε y : ℝ) : Prop where
  windows : WindowControl z ε y
  catalogue : ∀ j k (c : ListCode (codeRadius C) y j k),
    |realization ε τ (fun t => χ t * listed (g j) (previous g j) c z t)| ≤
      boundary ε (2 * timeVariance (fun t => χ t * listed (g j) (previous g j) c z t) + (1/2:ℝ)^j)
        (y + (listExponent C + 2) * ((k:ℝ) + 1) * (y+j+1))

theorem weighted_event [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → Finset ℝ} {g : Rules} (h : MeshLaws P ε τ) (hχ : Weight χ)
    (hy : 1 ≤ y) (hC : 1 ≤ C) (hg : ∀ j, FewBreaks (g j)) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ w ∈ G, (∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1) ∧
        WeightedEvent χ (preState ε (τ w)) (τ w) g C ε y := by
  have hr : 0 ≤ codeRadius C := by unfold codeRadius; linarith
  have hp (j) : FewBreaks (previous g j) := by
    cases j with
    | zero => exact fewBreaks_of_continuous continuous_const
    | succ j => exact hg j
  have hw := preState_windowTail h.positive h.measurable h.law h.independent h.times
  obtain ⟨W,hm,hb,hw'⟩ := window_event hw hy
  obtain ⟨F,hf,hp,hs⟩ := entropy_catalogue (P := P) (ε := ε)
    (I := ListCode (codeRadius C) y)
    (fun j _ c w => realization ε (τ w)
      (fun t => χ t * listed (g j) (previous g j) c (preState ε (τ w)) t))
    (fun j _ c w => timeVariance
      (fun t => χ t * listed (g j) (previous g j) c (preState ε (τ w)) t))
    hy (by positivity : 0 ≤ 32 * codeRadius C + 17) (listCode_card hr hy)
    (fun j k c => weighted_bernstein h hχ (hg j) (hp j) c)
  let bad := {w | ¬ ∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1}
  have hn : P bad = 0 := ae_iff.mp h.interior
  refine ⟨(W ∩ F) ∩ (toMeasurable P bad)ᶜ,
    (hm.inter hf).inter (measurableSet_toMeasurable _ _).compl, ?_, fun w hω => ⟨?_, hw' w hω.1.1,
      fun j k c => hs w hω.1.2 j k c
        (timeVariance_mem (fun t _ => hχ.mul_le (listed_abs _ _ _ _ t) _))⟩⟩
  · rw [compl_inter, compl_compl, compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    have h0 : P.real (toMeasurable P bad) = 0 := by
      simp [measureReal_def, measure_toMeasurable, hn]
    rw [h0, add_zero]
    exact (measureReal_union_le _ _).trans ((add_le_add hb hp).trans_eq (by ring))
  · exact Classical.byContradiction fun hb => hω.2 (subset_toMeasurable P bad hb)

variable {z u : ℝ → ℝ} {τ : Finset ℝ} {A Q : ℝ} {g : Rules} {v : ℕ → ℝ → ℝ}

def weightedValue (ε : ℝ) (χ : ℝ → ℝ) (τ : Finset ℝ) (g : Rules) (v : ℕ → ℝ → ℝ)
    (z : ℝ → ℝ) (j : ℕ) :=
  realization ε τ (fun t => χ t * evaluated g v z j t)

theorem Weight.integrable (hχ : Weight χ) {H : ℝ → ℝ} (hH : IntervalIntegrable H volume 0 1) :
    IntervalIntegrable (fun t => χ t * H t) volume 0 1 := by
  have hm : AEStronglyMeasurable χ (volume.restrict (uIoc (0:ℝ) 1)) := by
    obtain hc := hχ.breaks
    have ho : MeasurableSet {t | ContinuousAt χ t} := by
      have : {t | ContinuousAt χ t} = {t | ¬ ContinuousAt χ t}ᶜ := by ext; simp
      rw [this]; exact hc.measurableSet.compl
    have h1 : ContinuousOn χ {t | ContinuousAt χ t} :=
      fun t ht => ContinuousAt.continuousWithinAt ht
    have h2 := h1.aestronglyMeasurable (μ := volume) ho
    have h3 : volume.restrict {t | ContinuousAt χ t} = volume := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      rw [ae_iff]
      exact hc.measure_zero volume
    rw [h3] at h2
    exact h2.restrict
  refine hH.mono_fun (hm.mul hH.def'.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  change ‖χ t * H t‖ ≤ ‖H t‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.bound t)

theorem WeightedEvent.increment (h : WeightedEvent χ z τ g C ε y) (hχ : Weight χ)
    (hC : 1 ≤ C) (hy : 1 ≤ y) (hA : 1 ≤ A) (hQ : 1 ≤ Q)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (he : ε ≤ 1) (hz : z 0 = 0)
    (hε : ε ≤ C * width (j+1))
    (hu : HasEnergyOn u 0 1 1) (hv : Rounded u (j+1) (v (j+1))) (hv' : Rounded u j (v j))
    (hg : RuleBand (g (j+1)) (C * width (j+1))) (hg' : RuleBand (g j) (C * width j))
    (ht : TimeTube z u (width (j+1)) (A * Q))
    (hi : IntervalIntegrable (evaluated g v z (j+1)) volume 0 1)
    (hi' : IntervalIntegrable (evaluated g v z j) volume 0 1) :
    |weightedValue ε χ τ g v z (j+1) - weightedValue ε χ τ g v z j| ≤
      incrementConstant C A * y^2 * Q^(5/6:ℝ) * (1 + ((j+1:ℕ):ℝ))^3 *
        ((1/2:ℝ)^(1/6:ℝ))^(j+1) := by
  let H := fun t => evaluated g v z (j+1) t - evaluated g v z j t
  have hC0 : 0 ≤ C := by linarith
  have hB : 1 ≤ 2*(C+1) := by linarith
  have hH : SupportedDiff z u (width (j+1)) (2*(C+1)) H := by
    apply SupportedDiff.of_rules (width_pos _).le hC0 hg
    · rw [← width_succ]; exact hg'
    · intro x hx; rw [abs_sub_comm]; exact hv.approx x hx
    · intro x hx; rw [abs_sub_comm, ← width_succ]; exact hv'.approx x hx
  have hH' : SupportedDiff z u (width (j+1)) (2*(C+1)) (fun t => χ t * H t) := fun x hx =>
    ⟨hχ.mul_le (hH x hx).1 x, fun hn => (hH x hx).2 (right_ne_zero_of_mul hn)⟩
  obtain ⟨c, hc⟩ : Encodes (codeRadius C) y u z H (g (j+1)) (previous g (j+1)) (j+1) :=
    encode_increment hu hv hv' hy hB le_rfl (fun _ ht => h.windows.global hy he hz ht)
      (fun t => rfl) hH
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hb := live_budget (D := 240*C) (L := 1000*(C+1)) hu hH ht
    (by linarith) hB (by positivity) (by positivity) hy (by linarith)
    (fun _ hd _ hk _ hx _ ht => h.windows.at_scale hy hC hε hd hk ht hx)
  have hV : timeVariance (fun t => χ t * H t) ≤ cellConstant C A * Q * width (j+1) := by
    refine (ht.variance (width_pos _).le hB hH').trans ?_
    unfold cellConstant
    have hwidth := width_pos (j+1)
    linarith only [mul_le_mul_of_nonneg_right
      (show 2*(C+1) ≤ 1000*(C+1) by linarith) (by positivity : 0 ≤ A*Q*width (j+1))]
  have hc' : EqOn (fun t => χ t * listed (g (j+1)) (previous g (j+1)) c z t)
      (fun t => χ t * H t) (Ico 0 1) := fun t ht => congrArg (χ t * ·) (hc ht)
  have h0 := h.catalogue _ _ c
  rw [realization_congr hτ hc', timeVariance_congr hc'] at h0
  have hL : 1000 * (C+1) ≤ cellConstant C A :=
    le_mul_of_one_le_right (by linarith) hA
  have heq : weightedValue ε χ τ g v z (j+1) - weightedValue ε χ τ g v z j =
      realization ε τ (fun t => χ t * H t) := by
    unfold weightedValue
    rw [← realization_sub (hχ.integrable hi) (hχ.integrable hi')]
    congr 1; funext t; simp only [H]; ring
  rw [heq]
  apply h0.trans
  apply (hb.rescale (by linarith) hA).bernstein (L := cellConstant C A) (by linarith) hy hQ
    _ _ _ hV
  · unfold listExponent codeRadius; linarith
  · unfold listExponent codeRadius; linarith
  · exact hε.trans (mul_le_mul_of_nonneg_right (by linarith) (width_pos _).le)

/-- A coarse approximation by a constant on the grid of its own scale. -/
theorem rounded_const {m : ℕ} (a : ℤ)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |u x - (a:ℝ) * width m / 8| ≤ width m) :
    Rounded u m (fun _ => (a:ℝ) * width m / 8) := by
  refine ⟨fun _ => ⟨a, fun _ _ => rfl⟩, fun _ _ => rfl, h, ?_⟩
  intro ι _ s t _
  simp

/-- On the weighted event every fine sign test is close to the test against
a constant, once the curve stays within the coarse scale of that constant. -/
theorem weighted_shift (l : ℕ) {B δ : ℝ} (hC : 1 ≤ C) (hy : 1 ≤ y) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (J : ℕ) (b ε : ℝ) (s : Finset ℝ) (z χ : ℝ → ℝ),
      m < J+l → ε ≤ 1 → ε ≤ C * width (J+l) → |b| ≤ C * width (J+l) → Weight χ →
      (∀ t ∈ s, t ∈ Ico (0:ℝ) 1) → z 0 = 0 → Measurable z →
      WeightedEvent χ z s (terminalSign (J+l) b) C ε y → timePeak z J ≤ B →
      ∀ u, HasEnergyOn u 0 1 1 → ∀ a : ℤ,
        (∀ t ∈ Icc (0:ℝ) 1, |u t - (a:ℝ) * width m / 8| ≤ width m) →
      ∀ v, Rounded u (J+l) v →
      |realization ε s (fun t => χ t * if b < z t - v t then 1 else 0) -
       realization ε s (fun t => χ t * if 0 < z t - (a:ℝ) * width m / 8 then 1 else 0)| < δ := by
  have hC0 := zero_le_one.trans hC
  have hB0 := zero_le_one.trans hB
  have hk : 0 ≤ incrementConstant C (roundingCost l) := by
    unfold incrementConstant cellConstant roundingCost; positivity
  have hδ2 := half_pos hδ
  obtain ⟨m₀,hm₀⟩ := uniform_chain_tail
    (show 0 ≤ incrementConstant C (roundingCost l) * y^2 * B^(5/6:ℝ) by positivity) hδ2
  refine ⟨m₀, ?_⟩
  intro m hmm J b ε s z χ hmn he1 he hb hχ hτ hz hmz h hq u hu a hsmall v hv
  obtain ⟨w,hw⟩ := rounded_chain hu
  let r (j : ℕ) := if j = J+l then v else if j = m then (fun _ => (a:ℝ) * width m / 8) else w j
  have ha (j : ℕ) (_ : j ≤ J+l) : Rounded u j (r j) := by
    unfold r
    split
    · subst j; exact hv
    · split
      · subst j; exact rounded_const a hsmall
      · exact hw j
  have hg := terminalSign_admissible hC hb
  obtain ⟨hQ,_,ht⟩ := timePeak_bounds z J
  have hi (p : ℕ) (hₘ : p ≤ J+l) :
      IntervalIntegrable (evaluated (terminalSign (J+l) b) r z p) volume 0 1 :=
    (ha p hₘ).rule_integrable hu (hg.meas p hₘ) (hg.band p hₘ).1 hmz
  have hh (N : ℕ) (hN : m₀ ≤ N) (hN' : N ≤ J+l) := hm₀ N hN
    (fun j => weightedValue ε χ s (terminalSign (J+l) b) r z (min j (J+l))) (by
      intro j hj
      have hj1 : j+1 ≤ J+l := Nat.succ_le_of_lt (lt_of_lt_of_le hj hN')
      simp only [min_eq_left hj1, min_eq_left (Nat.le_of_succ_le hj1)]
      have hε := he.trans (mul_le_mul_of_nonneg_left (width_anti.antitone hj1) hC0)
      refine (h.increment hχ hC hy (roundingCost_ge l) hQ hτ he1 hz hε hu
        (ha _ hj1) (ha _ (Nat.le_of_succ_le hj1)) (hg.band _ hj1)
        (hg.band _ (Nat.le_of_succ_le hj1))
        (timeTube_extra hQ hj1 (ht u hu)) (hi _ hj1) (hi _ (Nat.le_of_succ_le hj1))).trans ?_
      have hq0 := zero_le_one.trans hQ
      gcongr)
  have h1 := hh (J+l) (hmm.le.trans hmn.le) le_rfl
  have h2 := hh m hmm hmn.le
  simp only [min_self, min_eq_left hmn.le] at h1 h2
  have hf : weightedValue ε χ s (terminalSign (J+l) b) r z (J+l) =
      realization ε s (fun t => χ t * if b < z t - v t then 1 else 0) := by
    simp [weightedValue, evaluated, terminalSign, r]
  have hf' : weightedValue ε χ s (terminalSign (J+l) b) r z m =
      realization ε s (fun t => χ t * if 0 < z t - (a:ℝ) * width m / 8 then 1 else 0) := by
    simp [weightedValue, evaluated, terminalSign, r, hmn.ne]
  rw [← hf, ← hf']
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

end OracleCount
