import Greedy.FewWindow

/-!
# Many windows are tame

Tame windows far apart depend on disjoint stretches of a Brownian path if the growth outside is only
asked for on finitely many scales. So their number is at least half its mean, up to a small probability
(`many_true`). On the other scales the growth fails for few windows (`many_tame`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GreedyFew
open GrownNoise

section count
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem integral_event {E : Set Ω} (hE : NullMeasurableSet E P) : ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = P.real E := by
  rw [integral_indicator₀ hE]; simp

open Classical in
/-- The number of events that happen. -/
def hits (E : ℕ → Set Ω) (m : ℕ) (ω : Ω) : ℕ := ((Finset.range m).filter fun i => ω ∈ E i).card

/-- Chebyshev for events that are independent in pairs. -/
theorem many_true {E : ℕ → Set Ω} {m : ℕ} {p : ℝ} (hp : 0 < p) (hm : 0 < m) (hE : ∀ i < m, NullMeasurableSet (E i) P)
    (hi : ∀ i < m, ∀ j < m, i < j → P (E i ∩ E j) = P (E i) * P (E j)) (h : ∀ i < m, p ≤ P.real (E i)) :
    P.real {ω | (hits E m ω : ℝ) ≤ p*m/2} ≤ 4/(p*m) := by
  classical
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let Y (i : ℕ) : Ω → ℝ := (E i).indicator 1
  have hY (i : ℕ) (hi : i < m) : MemLp (Y i) 2 P := 
    MemLp.of_bound (aestronglyMeasurable_one.indicator₀ (hE i hi)) 1 (ae_of_all _ fun ω => by
      simp only [Y, indicator]; split_ifs <;> simp)
  have eY (i : ℕ) (hi : i < m) : ∫ ω, Y i ω ∂P = P.real (E i) := integral_event (hE i hi)
  have cov (i : ℕ) (h1 : i < m) (j : ℕ) (h2 : j < m) (hij : i < j) : cov[Y i, Y j; P] = 0 := by
    rw [covariance_eq_sub (hY i h1) (hY j h2), eY i h1, eY j h2]
    have : Y i * Y j = (E i ∩ E j).indicator 1 := by
      ext ω; simp only [Y, Pi.mul_apply, indicator, mem_inter_iff, Pi.one_apply]; split_ifs <;> simp_all
    have e : ∫ ω, (Y i * Y j) ω ∂P = P.real (E i ∩ E j) := by
      rw [this]; exact integral_event ((hE i h1).inter (hE j h2))
    rw [e, measureReal_def, hi i h1 j h2 hij, ENNReal.toReal_mul]; exact sub_self _
  have var (i : ℕ) (hi : i < m) : Var[Y i; P] ≤ P.real (E i) := by
    refine (variance_le_expectation_sq (hY i hi).aestronglyMeasurable).trans_eq ?_
    rw [← eY i hi]; congr 1; ext ω; simp only [Y, Pi.pow_apply, indicator]; split_ifs <;> simp
  set S := ∑ i ∈ Finset.range m, P.real (E i)
  have hS : p*m ≤ S := by
    have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range m) => h i (Finset.mem_range.mp hi)
    simpa [mul_comm] using this
  have hpm : 0 < p*m := by positivity
  let N : Ω → ℝ := ∑ i ∈ Finset.range m, Y i
  have hN : MemLp N 2 P := memLp_finsetSum' _ fun i hi => hY i (Finset.mem_range.mp hi)
  have eN : ∫ ω, N ω ∂P = S := by
    simp only [N, Finset.sum_apply]
    rw [integral_finsetSum _ fun i hi => (hY i (Finset.mem_range.mp hi)).integrable (by norm_num)]
    exact Finset.sum_congr rfl fun i hi => eY i (Finset.mem_range.mp hi)
  have vN : Var[N; P] ≤ S := by
    simp only [N]
    rw [variance_sum' fun i hi => hY i (Finset.mem_range.mp hi)]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Finset.sum_eq_single i (fun j hj hne => ?_) (fun hno => absurd hi hno), covariance_self (hY i hi').aemeasurable]
    · exact var i hi'
    · rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [covariance_comm]; exact cov j (Finset.mem_range.mp hj) i hi' h1
      · exact cov i hi' j (Finset.mem_range.mp hj) h1
  have cheb := meas_ge_le_variance_div_sq hN (by linarith : 0 < S/2)
  have hits_eq (ω : Ω) : (hits E m ω : ℝ) = N ω := by
    simp only [hits, N, Finset.sum_apply, Y, indicator, Pi.one_apply, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have key : P.real {ω | (hits E m ω : ℝ) ≤ p*m/2} ≤ Var[N; P]/(S/2)^2 := by
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) (le_trans (measure_mono fun ω hω => ?_) cheb)
    have h1 : N ω ≤ p*m/2 := by rw [← hits_eq]; exact hω
    change S/2 ≤ |N ω - ∫ ω, N ω ∂P|
    rw [eN, abs_of_nonpos (by linarith)]; linarith
  refine key.trans ?_
  have hS0 : 0 < S := by linarith
  calc Var[N; P]/(S/2)^2 ≤ S/(S/2)^2 := by gcongr
    _ = 4/S := by field_simp; norm_num
    _ ≤ _ := by gcongr
end count

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- An event that looks only at the increments from a to b. -/
def Local (a b : ℕ) (E : Set (ℕ → ℝ)) : Prop :=
  ∀ x x' : ℕ → ℝ, ∀ c : ℝ, (∀ i, a ≤ i → i ≤ b → x' i = x i + c) → x ∈ E → x' ∈ E

theorem local_indep (h : IsPreBrownianReal X P) {a b a' b' : ℕ} {E E' : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (hE' : MeasurableSet E') (hl : Local a b E) (hl' : Local a' b' E') (hb : b ≤ a') :
    P ({ω | walk X ω ∈ E} ∩ {ω | walk X ω ∈ E'}) = P {ω | walk X ω ∈ E} * P {ω | walk X ω ∈ E'} := by
  have e1 : {ω | walk X ω ∈ E} = before X b ⁻¹' {z | (fun i => z (b-i)) ∈ E} := by
    ext ω
    have (i : ℕ) (hi : i ≤ b) : before X b ω (b-i) = walk X ω i - X b ω := by
      simp only [before, walk]; rw [Nat.sub_sub_self hi]
    constructor
    · exact fun h => hl _ _ (-X b ω) (fun i _ hi => by rw [this i hi]; ring) h
    · exact fun h => hl _ _ (X b ω) (fun i _ hi => by rw [this i hi]; ring) h
  have e2 : {ω | walk X ω ∈ E'} = after X b ⁻¹' {z | (fun i => z (i-b)) ∈ E'} := by
    ext ω
    have (i : ℕ) (hi : b ≤ i) : after X b ω (i-b) = walk X ω i - X b ω := by
      simp only [after, walk]; rw [Nat.add_sub_cancel' hi]
    constructor
    · exact fun h => hl' _ _ (-X b ω) (fun i hi _ => by rw [this i (hb.trans hi)]; ring) h
    · exact fun h => hl' _ _ (X b ω) (fun i hi _ => by rw [this i (hb.trans hi)]; ring) h
  rw [e1, e2]
  exact (sides_indep h b).symm.measure_inter_preimage_eq_mul _ _
    ((measurable_pi_iff.mpr fun i => measurable_pi_apply _ : Measurable fun (z : ℕ → ℝ) i => z (b-i)) hE)
    ((measurable_pi_iff.mpr fun i => measurable_pi_apply _ : Measurable fun (z : ℕ → ℝ) i => z (i-b)) hE')

variable {n V0 I0 I1 k0 k1 W : ℕ} {Ks : Set ℕ} {T θ : ℝ} {y : ℕ → ℝ}

theorem tame_measurable : MeasurableSet {x : ℕ → ℝ | Tame n V0 Ks I0 I1 T θ y x} := by
  have e : {x : ℕ → ℝ | Tame n V0 Ks I0 I1 T θ y x} =
      {x | ∀ i, I0 ≤ i → i ≤ I1 → |x i - x I0 - (y i - y I0)| ≤ θ*T} ∩
        ({x | ∀ k ∈ Ks, ∀ v ≤ 2^k*V0, I1+v ≤ n → |x (I1+v) - x I1| ≤ θ*T*(5/3)^k} ∩
          {x | ∀ k ∈ Ks, ∀ v ≤ 2^k*V0, v ≤ I0 → |x (I0-v) - x I0| ≤ θ*T*(5/3)^k}) := by
    ext x; exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  simp only [ofPred_forall]
  exact (MeasurableSet.iInter fun i => .iInter fun _ => .iInter fun _ => measurableSet_le (by fun_prop) measurable_const).inter
    ((MeasurableSet.iInter fun k => .iInter fun _ => .iInter fun v => .iInter fun _ => .iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const).inter
      (MeasurableSet.iInter fun k => .iInter fun _ => .iInter fun v => .iInter fun _ => .iInter fun _ =>
        measurableSet_le (by fun_prop) measurable_const))

theorem tame_local {a b : ℕ} (hI : I0 ≤ I1) (ha : a + 2^k1*V0 ≤ I0) (hb : I1 + 2^k1*V0 ≤ b) :
    Local a b {x | Tame n V0 (Ico k0 k1) I0 I1 T θ y x} := by
  intro x x' c hx h
  have hk (k : ℕ) (hk : k ∈ Ico k0 k1) (v : ℕ) (hv : v ≤ 2^k*V0) : v ≤ 2^k1*V0 :=
    hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk.2.le))
  refine ⟨fun i i0 i1 => ?_, fun k hk' v hv hn => ?_, fun k hk' v hv hv0 => ?_⟩
  · rw [hx i (by omega) (by omega), hx I0 (by omega) (by omega), add_sub_add_right_eq_sub]
    exact h.shape i i0 i1
  · have := hk k hk' v hv
    rw [hx _ (by omega) (by omega), hx I1 (by omega) (by omega), add_sub_add_right_eq_sub]
    exact h.right k hk' v hv hn
  · have := hk k hk' v hv
    rw [hx _ (by omega) (by omega), hx I0 (by omega) (by omega), add_sub_add_right_eq_sub]
    exact h.left k hk' v hv hv0

/-- Many windows are tame. -/
def Many (n V0 k0 W : ℕ) (T θ : ℝ) (y : ℕ → ℝ) (s : ℕ → ℕ) (m : ℕ) (z : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ F ⊆ Finset.range m, z ≤ F.card ∧ ∀ j ∈ F, Tame n V0 (Ici k0) (s j) (s j + W) T θ y x

/-- **Many of q m windows are tame.** Windows whose numbers agree modulo q are far apart. -/
theorem many_tame (h : IsPreBrownianReal X P) {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {s : ℕ → ℕ} {p ε : ℝ} (hp : 0 < p)
    (hs0 : ∀ j < m*q, 2^k1*V0 ≤ s j) (hs : ∀ i j, j < m*q → i+q ≤ j → s i + W + 2*(2^k1*V0) ≤ s j)
    (htame : ∀ j < m*q, p ≤ P.real {ω | Tame n V0 (Ici k0) (s j) (s j + W) T θ y (walk X ω)})
    (hfar : ∀ j < m*q, P.real {ω | Far V0 (Ici k1) (s j) (s j + W) T θ (walk X ω)} ≤ ε) :
    P.real {ω | ¬ Many n V0 k0 W T θ y s (m*q) (p*(m*q:ℕ)/4) (walk X ω)} ≤ q*(4/(p*m)) + 4*ε/p := by
  classical
  have hprob := h.isGaussianProcess.isProbabilityMeasure
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let G (j : ℕ) : Set (ℕ → ℝ) := {x | Tame n V0 (Ico k0 k1) (s j) (s j + W) T θ y x}
  let E (r i : ℕ) : Set Ω := {ω | walk X ω ∈ G (i*q+r)}
  have lt (r : ℕ) (hr : r < q) (i : ℕ) (hi : i < m) : i*q+r < m*q := by
    have : (i+1)*q ≤ m*q := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at this; omega
  have cls (r : ℕ) (hr : r < q) : P.real {ω | (hits (E r) m ω : ℝ) ≤ p*m/2} ≤ 4/(p*m) := by
    refine many_true hp hm (fun i _ => (walk_aemeasurable h).nullMeasurableSet_preimage tame_measurable) (fun i hi j hj hij => ?_) fun i hi => ?_
    · refine local_indep h tame_measurable tame_measurable
        (tame_local (a := s (i*q+r) - 2^k1*V0) (b := s (i*q+r) + W + 2^k1*V0) (by omega) (by have := hs0 _ (lt r hr i hi); omega) le_rfl)
        (tame_local (a := s (j*q+r) - 2^k1*V0) (b := s (j*q+r) + W + 2^k1*V0) (by omega) (by have := hs0 _ (lt r hr j hj); omega) le_rfl) ?_
      have h1 : (i+1)*q ≤ j*q := Nat.mul_le_mul_right _ hij
      rw [add_mul, one_mul] at h1
      have := hs (i*q+r) (j*q+r) (lt r hr j hj) (by omega)
      omega
    · exact (htame _ (lt r hr i hi)).trans (measureReal_mono fun ω hω =>
        ⟨hω.shape, fun k hk => hω.right k hk.1, fun k hk => hω.left k hk.1⟩)
  let B (j : ℕ) : Set Ω := {ω | Far V0 (Ici k1) (s j) (s j + W) T θ (walk X ω)}
  have hz : 0 < p*(m*q:ℕ)/4 := by push_cast; positivity
  have far := many_events B (m*q) hz hfar
  have hsub : {ω | ¬ Many n V0 k0 W T θ y s (m*q) (p*(m*q:ℕ)/4) (walk X ω)} ⊆
      (⋃ r ∈ Finset.range q, {ω | (hits (E r) m ω : ℝ) ≤ p*m/2}) ∪
        {ω | ∃ F ⊆ Finset.range (m*q), p*(m*q:ℕ)/4 < F.card ∧ ∀ j ∈ F, ω ∈ B j} := by
    intro ω hω
    by_contra hno
    simp only [mem_union, mem_iUnion, Finset.mem_range, not_or, not_exists, mem_ofPred_eq, not_le] at hno
    obtain ⟨n1, n2⟩ := hno
    let F := (Finset.range (m*q)).filter fun j => walk X ω ∈ G j
    let F' := (Finset.range (m*q)).filter fun j => ω ∈ B j
    have hF' : (F'.card:ℝ) ≤ p*(m*q:ℕ)/4 := by
      by_contra hlt
      exact n2 F' ⟨Finset.filter_subset _ _, not_le.mp hlt, fun j hj => (Finset.mem_filter.mp hj).2⟩
    have hF : p*(m*q:ℕ)/2 ≤ F.card := by
      have e : ∑ r ∈ Finset.range q, hits (E r) m ω ≤ F.card := by
        have hdis : (Finset.range q : Set ℕ).PairwiseDisjoint fun r =>
            ((Finset.range m).filter fun i => ω ∈ E r i).image fun i => i*q+r := by
          intro r hr r' hr' hne
          refine Finset.disjoint_left.mpr fun j hj hj' => hne ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨i', _, h2⟩ := Finset.mem_image.mp hj'
          have := congrArg (· % q) h2
          simp only [mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hr)),
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hr'))] at this
          exact this.symm
        have hc (r : ℕ) : hits (E r) m ω = (((Finset.range m).filter fun i => ω ∈ E r i).image fun i => i*q+r).card := by
          rw [Finset.card_image_of_injective _ fun i i' hii => Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel hii)]; rfl
        rw [Finset.sum_congr rfl fun r _ => hc r, ← Finset.card_biUnion hdis]
        refine Finset.card_le_card fun j hj => ?_
        obtain ⟨r, hr, hj⟩ := Finset.mem_biUnion.mp hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt r (Finset.mem_range.mp hr) i (Finset.mem_range.mp hi)), hi'⟩
      have e2 : ∑ r ∈ Finset.range q, p*m/2 ≤ ∑ r ∈ Finset.range q, (hits (E r) m ω : ℝ) :=
        Finset.sum_le_sum fun r hr => (n1 r (Finset.mem_range.mp hr)).le
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e2
      have e3 : ∑ r ∈ Finset.range q, (hits (E r) m ω : ℝ) ≤ F.card := by exact_mod_cast e
      push_cast; linarith
    refine hω ⟨F \ F', Finset.sdiff_subset.trans (Finset.filter_subset _ _), ?_, fun j hj => ?_⟩
    · have : (F.card:ℝ) ≤ (F \ F').card + F'.card := by exact_mod_cast Finset.card_le_card_sdiff_add_card
      linarith
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
      have h5 : ¬ Far V0 (Ici k1) (s j) (s j + W) T θ (walk X ω) := fun h => h2 (Finset.mem_filter.mpr ⟨h3, h⟩)
      refine ⟨h4.shape, fun k hk v hv hvn => ?_, fun k hk v hv hv0 => ?_⟩
      · rcases lt_or_ge k k1 with h6 | h6
        · exact h4.right k ⟨hk, h6⟩ v hv hvn
        · by_contra hlt; exact h5 (Or.inl ⟨k, h6, v, hv, not_le.mp hlt⟩)
      · rcases lt_or_ge k k1 with h6 | h6
        · exact h4.left k ⟨hk, h6⟩ v hv hv0
        · by_contra hlt; exact h5 (Or.inr ⟨k, h6, v, hv, hv0, not_le.mp hlt⟩)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add ?_ (far.trans_eq ?_)))
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r hr => cls r (Finset.mem_range.mp hr)).trans_eq ?_)
    simp
  · push_cast; field_simp

end GreedyFew
