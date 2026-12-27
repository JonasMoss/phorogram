module
public import GridCounts.ConeTip
public import GridCounts.ConeLaw
public import Count.Condition
public import Count.LocalCounts

/-!
# The cone estimate for empirical counts

Use the same centered counts under two laws. Under a Poisson sample the
disjoint increments are independent. Under a fixed sample, a local event
costs only a constant factor when the window has mass at most one half.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The grid may be uneven. Only its first N cells are used. -/
def empirical (P : Measure ℝ) (n : ℕ) (g : ℕ → ℝ) (c : ℝ) (j : ℕ) (w : Batch) : ℝ :=
  c * ((countIn (Ioc (g 0) (g j)) w : ℝ) - n * P.real (Ioc (g 0) (g j)))

variable {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℕ → ℝ} {n N M : ℕ} {c B A : ℝ}

theorem empirical_diff (hg : Monotone g) {a b : ℕ} (hab : a ≤ b) (w : Batch) :
    empirical P n g c b w - empirical P n g c a w =
      c * ((countIn (Ioc (g a) (g b)) w : ℝ) - n * P.real (Ioc (g a) (g b))) := by
  let S := Ioc (g 0) (g a)
  let T := Ioc (g a) (g b)
  have hd : Disjoint S T := Ioc_disjoint_Ioc_of_le le_rfl
  have hadd : countIn (S ∪ T) w = countIn S w + countIn T w := by
    unfold countIn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.2 i ∈ S
    · simp [hi, Set.disjoint_left.mp hd hi]
    · simp [hi]
  unfold empirical
  rw [← Ioc_union_Ioc_eq_Ioc (hg (Nat.zero_le a)) (hg hab), hadd,
    measureReal_union hd measurableSet_Ioc, Nat.cast_add]
  unfold S T
  ring

theorem empirical_indep (hg : Monotone g) :
    (∀ j, Measurable (step (empirical P n g c) j)) ∧
      iIndepFun (step (empirical P n g c)) (poissonSample P n) := by
  let S := fun j => Ioc (g j) (g (j+1))
  let F := fun j (k : ℕ) => c * ((k:ℝ) - n * P.real (S j))
  have he : step (empirical P n g c) = fun j => F j ∘ countIn (S j) :=
    funext fun _ => funext fun _ => empirical_diff hg (by omega) _
  rw [he]
  refine ⟨fun j => Measurable.of_discrete.comp (measurable_countIn measurableSet_Ioc), ?_⟩
  suffices iIndepFun (fun j => countIn (S j)) (poissonSample P n) from
    this.comp F (fun _ => Measurable.of_discrete)
  apply iIndepFun_iff_finset.mpr
  intro s
  refine countIn_independent P n (S := fun j : s => S j) (fun _ => measurableSet_Ioc) ?_
  intro i j hne
  rcases lt_or_gt_of_ne (Subtype.val_injective.ne hne) with h|h
  · exact Ioc_disjoint_Ioc_of_le (hg h)
  · exact (Ioc_disjoint_Ioc_of_le (hg h)).symm

/-- Every segment of k cells has normalized variance between k/B and Bk. -/
def ComparableMass (P : Measure ℝ) (n N : ℕ) (g : ℕ → ℝ) (c B : ℝ) : Prop :=
  ∀ a b, a < b → b ≤ N →
    n * P.real (Ioc (g a) (g b)) * c^2 ∈ Icc (((b-a : ℕ) : ℝ)/B) (B*((b-a : ℕ) : ℝ))

theorem empirical_poisson_cone (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {P : Measure ℝ} [IsProbabilityMeasure P] {n N M : ℕ}
      {g : ℕ → ℝ} {c A : ℝ}, Monotone g → 0 < c → c ≤ 1 → ComparableMass P n N g c B →
      0 < M → 128*M ≤ N → 0 ≤ A →
      (poissonSample P n).real (badTip (empirical P n g c) N M A) ≤ D * (A*√M+c) := by
  obtain ⟨K, hK⟩ := poisson_walk_inputs B hB
  refine ⟨800*(96*K^2)^5, by positivity, ?_⟩
  intro P _ n N M g c A hg hc hc' hv hM hN hA
  obtain ⟨hm,hi⟩ := empirical_indep (P := P) (n := n) (c := c) hg
  have hw : WalkInputs (poissonSample P n) (empirical P n g c) N K c := by
    refine hK hc hc' hm hi ?_
    intro a b hab hb
    let S := Ioc (g a) (g b)
    let r := (n:ℝ≥0)*(P S).toNNReal
    have he : (r:ℝ) = n*P.real S := by simp [r, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]
    refine ⟨countIn S, r, ⟨(measurable_countIn measurableSet_Ioc).aemeasurable,
      countIn_law P n measurableSet_Ioc⟩, ?_, ?_⟩
    · rw [he]; exact empirical_diff hg hab.le
    · rw [he]; exact hv a b hab hb
  exact (hw.coneInputs (by omega)).cone_bound hM hN hA

theorem badTip_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hm : ∀ j ≤ N, Measurable (X j)) : MeasurableSet (badTip X N M A) := by
  unfold badTip
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases h : N ≤ 4*i ∧ 4*i ≤ 3*N ∧ j ≤ N ∧ i ≠ j ∧ Nat.dist i j ≤ M
  · obtain ⟨hl,hr,hj,hn,hd⟩ := h
    have hi := hm i (by omega)
    simp only [hl,hr,hj,ne_eq,hn,not_false_eq_true,hd,true_and]
    simp only [ofPred_and,ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter
      fun hk => measurableSet_le hi (hm k hk)) ?_
    exact measurableSet_le (hm j hj) (hi.add measurable_const)
  · have he : ¬ (N ≤ 4*i ∧ 4*i ≤ 3*N ∧ j ≤ N ∧ i ≠ j ∧ Nat.dist i j ≤ M) := h
    simp only [← and_assoc] at he ⊢
    simp [he]

/-- The transfer also applies to joint failures anywhere in a fixed window.
The event may use all the counts up to site N. -/
theorem local_sample_transfer (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n N : ℕ} {g : ℕ → ℝ}, 0 < n → Monotone g →
      P.real (Ioc (g 0) (g N)) ≤ 1/2 →
      ∀ E : Set Batch, MeasurableSet[MeasurableSpace.comap
        (fun w (j : ℕ) => countIn (Ioc (g 0) (g (min j N))) w) inferInstance] E →
        (iidLaw P n).real (draw n ⁻¹' E) ≤ C * (poissonSample P n).real E := by
  obtain ⟨C,hC,h⟩ := iid_transfer P
  refine ⟨C,hC,?_⟩
  intro n N g hn hg hhalf E hE
  let S := fun j => Ioc (g 0) (g (min j N))
  let T := Ioc (g 0) (g N)
  have ht : MeasurableSet T := measurableSet_Ioc
  have hs : ∀ i, MeasurableSet (S i) := fun _ => measurableSet_Ioc
  have hu : ∀ i, S i ⊆ T := fun i => Ioc_subset_Ioc le_rfl (hg (min_le_right i N))
  let F := fun w j => countIn (S j) w
  obtain ⟨V,hV,rfl⟩ := hE
  change MeasurableSet V at hV
  let E := F ⁻¹' V
  have hE : MeasurableSet E :=
    hV.preimage (measurable_pi_iff.mpr fun i => measurable_countIn (hs i))
  let f := E.indicator (1 : Batch → ℝ)
  have hind : IndepFun (fun w => (f w, countIn T w)) (countIn Tᶜ) (poissonSample P n) := by
    have hv : Measurable (V.indicator (1 : (ℕ → ℕ) → ℝ)) := measurable_const.indicator hV
    have hw : Measurable (fun x : ℕ → ℕ => x N) := measurable_pi_apply _
    have h' := (indep_complement P n ht hs hu).comp
      (φ := fun x => (V.indicator (1 : (ℕ → ℕ) → ℝ) x, x N)) (ψ := id)
      (hv.prodMk hw) measurable_id
    have ht' : T = S N := by simp [T,S]
    have e : (fun w => (f w, countIn T w)) = fun w => (f w, countIn (S N) w) := by rw [ht']
    rw [e]
    exact h'
  have hrate : (n:ℝ)/2 ≤ ((n:ℝ≥0) * (P Tᶜ).toNNReal : ℝ≥0) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal,
      ← measureReal_def, measureReal_compl ht, probReal_univ]
    change P.real T ≤ 1/2 at hhalf
    nlinarith
  have h' := ((h n hn).2 f (countIn T) (countIn Tᶜ) _
    (measurable_const.indicator hE) ((integrable_const _).indicator hE)
    (fun w => indicator_nonneg (fun _ _ => zero_le_one) _)
    (measurable_countIn ht) (measurable_countIn ht.compl) (ae_of_all _ (size_partition T))
    (countIn_law P n ht.compl) hrate hind).2
  change (∫ x, (draw n ⁻¹' E).indicator (1 : (Fin n → ℝ) → ℝ) x ∂iidLaw P n) ≤
    C * ∫ w, E.indicator 1 w ∂poissonSample P n at h'
  rw [integral_indicator_one (hE.preimage (measurable_draw n)), integral_indicator_one hE] at h'
  exact h'

/-- Cone failure for a fixed sample of n independent observations. For a regular
grid take c = √(G/n), A = Λ/√λ, M = ⌊κλ⌋. Then A√M ≤ Λ√κ, c = √λ/T. -/
theorem empirical_fixed_cone (P : Measure ℝ) [IsProbabilityMeasure P] (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n N M : ℕ} {g : ℕ → ℝ} {c A : ℝ}, 0 < n →
      Monotone g → P.real (Ioc (g 0) (g N)) ≤ 1/2 → 0 < c → c ≤ 1 →
      ComparableMass P n N g c B → 0 < M → 128*M ≤ N → 0 ≤ A →
      (iidLaw P n).real (draw n ⁻¹' badTip (empirical P n g c) N M A) ≤ D * (A*√M+c) := by
  obtain ⟨C,hC,hl⟩ := local_sample_transfer P
  obtain ⟨D,hD,hp⟩ := empirical_poisson_cone B hB
  have hc0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C*D, mul_nonneg hc0 hD, ?_⟩
  intro n N M g c A hn hg hhalf hc hc' hv hM hN hA
  rw [mul_assoc]
  refine le_trans (hl hn hg hhalf _ ?_) (mul_le_mul_of_nonneg_left
    (hp hg hc hc' hv hM hN hA) hc0)
  let F := fun w (j : ℕ) => countIn (Ioc (g 0) (g (min j N))) w
  let _ : MeasurableSpace Batch := MeasurableSpace.comap F inferInstance
  have hm : Measurable F := Measurable.of_comap_le le_rfl
  refine badTip_meas fun j hj => ?_
  have hi := measurable_pi_iff.mp hm j
  simp only [F, min_eq_left hj] at hi
  exact Measurable.of_discrete.comp (g := fun x : ℕ =>
    c * ((x:ℝ) - n * P.real (Ioc (g 0) (g j)))) hi

end OracleCount.GridCone
