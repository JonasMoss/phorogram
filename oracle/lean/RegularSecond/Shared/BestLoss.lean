module

public import RegularSecond.Shared.Risk

/-! # The best loss is measurable

The loss is continuous in the grid as long as no observation changes bin. A grid can be moved a
little so that no observation is on an edge, hence rational grids do as well as all grids. With a
fixed origin this needs that no two observations have a rational ratio. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {G : ℝ × ℝ}

theorem mass_eq_sub (hf : Integrable f) {h : ℝ} (hh : 0 < h) (a : ℝ) (j : ℤ) :
    mass f h a j = (∫ x in (0:ℝ)..(a + (j + 1) * h), f x) - ∫ x in (0:ℝ)..(a + j * h), f x := by
  rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable,
    intervalIntegral.integral_of_le (by nlinarith)]
  rfl

theorem tendsto_mass (hf : Integrable f) (hG : 0 < G.1) (j : ℤ) :
    Tendsto (fun H : ℝ × ℝ => mass f H.1 H.2 j) (𝓝 G) (𝓝 (mass f G.1 G.2 j)) := by
  have hc : Continuous fun y => ∫ x in (0:ℝ)..y, f x :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0
  rw [mass_eq_sub hf hG]
  have h1 : Tendsto (fun H : ℝ × ℝ => (∫ x in (0:ℝ)..(H.2 + (j + 1) * H.1), f x) -
      ∫ x in (0:ℝ)..(H.2 + j * H.1), f x) (𝓝 G) (𝓝 ((∫ x in (0:ℝ)..(G.2 + (j + 1) * G.1), f x) -
      ∫ x in (0:ℝ)..(G.2 + j * G.1), f x)) :=
    Continuous.tendsto (by fun_prop) G
  refine h1.congr' ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hG] with H hH
  exact (mass_eq_sub hf hH _ _).symm

/-- The loss is continuous along grids that keep every observation in its bin. -/
theorem tendsto_loss_weak (hf : WeakDensity f) {l : Filter (ℝ × ℝ)} (hl : l ≤ 𝓝 G) (hG : 0 < G.1)
    (hb : ∀ i, ∀ᶠ H : ℝ × ℝ in l, bin H.1 H.2 (X i) = bin G.1 G.2 (X i)) :
    Tendsto (fun H : ℝ × ℝ => loss f H.1 H.2 X) l (𝓝 (loss f G.1 G.2 X)) := by
  rw [loss_eq_sum hG hf.sq]
  have t1 : Tendsto (fun H : ℝ × ℝ => H.1) l (𝓝 G.1) := (continuous_fst.tendsto G).mono_left hl
  have h1 : Tendsto (fun H : ℝ × ℝ => (∫ x, f x ^ 2) +
      ((∑ i, ∑ k, if bin G.1 G.2 (X k) = bin G.1 G.2 (X i) then (1:ℝ) else 0) / (n ^ 2 * H.1) -
        2 * (∑ i, mass f H.1 H.2 (bin G.1 G.2 (X i))) / (n * H.1))) l
      (𝓝 ((∫ x, f x ^ 2) +
      ((∑ i, ∑ k, if bin G.1 G.2 (X k) = bin G.1 G.2 (X i) then (1:ℝ) else 0) / (n ^ 2 * G.1) -
        2 * (∑ i, mass f G.1 G.2 (bin G.1 G.2 (X i))) / (n * G.1)))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using tendsto_const_nhds
    · have hn' : (n:ℝ) ≠ 0 := by positivity
      exact tendsto_const_nhds.add ((tendsto_const_nhds.div (t1.const_mul _) (by positivity)).sub
        (((tendsto_finsetSum _ fun i _ => (tendsto_mass hf.integrable hG _).mono_left hl).const_mul
          2).div (t1.const_mul _) (by positivity)))
  refine h1.congr' ?_
  filter_upwards [eventually_all.mpr hb,
    hl ((isOpen_lt continuous_const continuous_fst).mem_nhds hG)] with H hH hH0
  rw [loss_eq_sum hH0 hf.sq]
  simp only [hH]

theorem tendsto_loss (hf : Density f f') {l : Filter (ℝ × ℝ)} (hl : l ≤ 𝓝 G) (hG : 0 < G.1)
    (hb : ∀ i, ∀ᶠ H : ℝ × ℝ in l, bin H.1 H.2 (X i) = bin G.1 G.2 (X i)) :
    Tendsto (fun H : ℝ × ℝ => loss f H.1 H.2 X) l (𝓝 (loss f G.1 G.2 X)) :=
  tendsto_loss_weak hf.weak hl hG hb

/-- If every grid is a limit of grids in a countable set, only those matter. -/
theorem bestLoss_eq_weak (hf : WeakDensity f) {𝒢 D : Set (ℝ × ℝ)} (hD : D ⊆ 𝒢) (hp : ∀ G ∈ 𝒢, 0 < G.1)
    (hne : D.Nonempty) (h : ∀ G ∈ 𝒢, ∃ U : Set (ℝ × ℝ), G ∈ closure (D ∩ U) ∧
      ∀ H ∈ U, ∀ i, bin H.1 H.2 (X i) = bin G.1 G.2 (X i)) :
    bestLoss 𝒢 f X = bestLoss D f X := by
  obtain ⟨G₀, hG₀⟩ := hne
  have : Nonempty D := ⟨⟨G₀, hG₀⟩⟩
  have : Nonempty 𝒢 := ⟨⟨G₀, hD hG₀⟩⟩
  apply le_antisymm
  · exact le_ciInf fun H => bestLoss_le f X (hD H.2)
  · refine le_ciInf fun G => ?_
    obtain ⟨U, hc, hU⟩ := h G.1 G.2
    have : NeBot (𝓝[D ∩ U] G.1) := mem_closure_iff_nhdsWithin_neBot.mp hc
    refine ge_of_tendsto (tendsto_loss_weak hf (l := 𝓝[D ∩ U] G.1) nhdsWithin_le_nhds (hp G.1 G.2)
      fun i => ?_) ?_
    · filter_upwards [self_mem_nhdsWithin] with H hH using hU H hH.2 i
    · filter_upwards [self_mem_nhdsWithin] with H hH using bestLoss_le f X hH.1

theorem bestLoss_eq (hf : Density f f') {𝒢 D : Set (ℝ × ℝ)} (hD : D ⊆ 𝒢) (hp : ∀ G ∈ 𝒢, 0 < G.1)
    (hne : D.Nonempty) (h : ∀ G ∈ 𝒢, ∃ U : Set (ℝ × ℝ), G ∈ closure (D ∩ U) ∧
      ∀ H ∈ U, ∀ i, bin H.1 H.2 (X i) = bin G.1 G.2 (X i)) :
    bestLoss 𝒢 f X = bestLoss D f X :=
  bestLoss_eq_weak hf.weak hD hp hne h

theorem measurable_bestLoss_weak (hf : WeakDensity f) {D : Set (ℝ × ℝ)} (hc : D.Countable)
    (hp : ∀ G ∈ D, 0 < G.1) (n : ℕ) : Measurable fun X : Fin n → ℝ => bestLoss D f X := by
  have : Countable D := hc
  exact Measurable.iInf fun G : D => measurable_loss (hp G.1 G.2) hf.sq n

theorem measurable_bestLoss (hf : Density f f') {D : Set (ℝ × ℝ)} (hc : D.Countable)
    (hp : ∀ G ∈ D, 0 < G.1) (n : ℕ) : Measurable fun X : Fin n → ℝ => bestLoss D f X :=
  measurable_bestLoss_weak hf.weak hc hp n

theorem bin_bounds {h : ℝ} (hh : 0 < h) (a x : ℝ) :
    a + bin h a x * h < x ∧ x ≤ a + (bin h a x + 1) * h := (bin_eq_iff hh).mp rfl

theorem free_closure (X : Fin n → ℝ) (hG : 0 < G.1) :
    ∃ U : Set (ℝ × ℝ), G ∈ closure ((range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) ∩ freeGrids) ∩ U) ∧
      ∀ H ∈ U, ∀ i, bin H.1 H.2 (X i) = bin G.1 G.2 (X i) := by
  let U : Set (ℝ × ℝ) := {H | 0 < H.1} ∩ ⋂ i, {H | H.2 + bin G.1 G.2 (X i) * H.1 < X i} ∩
    {H | X i < H.2 + (bin G.1 G.2 (X i) + 1) * H.1}
  have hU : IsOpen U := (isOpen_lt (by fun_prop) (by fun_prop)).inter <| isOpen_iInter_of_finite
    fun i => (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  refine ⟨U, ?_, fun H hH i => ?_⟩
  · have hd : Dense (range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h1 : G ∈ closure U := by
      have ht : Tendsto (fun ε : ℝ => (G.1, G.2 + ε)) (𝓝[>] 0) (𝓝 G) := by
        have : Tendsto (fun ε : ℝ => (G.1, G.2 + ε)) (𝓝 0) (𝓝 (G.1, G.2 + 0)) :=
          Continuous.tendsto (by fun_prop) 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, G.2 + ε + bin G.1 G.2 (X i) * G.1 < X i := by
        refine eventually_all.mpr fun i => nhdsWithin_le_nhds ?_
        refine (isOpen_lt (f := fun ε : ℝ => G.2 + ε + bin G.1 G.2 (X i) * G.1) (by fun_prop)
          continuous_const).mem_nhds ?_
        simpa using (bin_bounds hG G.2 (X i)).1
      filter_upwards [h2, self_mem_nhdsWithin] with ε h3 h4
      refine ⟨hG, mem_iInter.mpr fun i => ⟨h3 i, ?_⟩⟩
      have := (bin_bounds hG G.2 (X i)).2
      have h5 : (0:ℝ) < ε := h4
      change X i < G.2 + ε + _
      linarith
    refine closure_minimal ((hd.open_subset_closure_inter hU).trans (closure_mono ?_))
      isClosed_closure h1
    exact fun H hH => ⟨⟨hH.2, hH.1.1⟩, hH.1⟩
  · have := mem_iInter.mp hH.2 i
    exact (bin_eq_iff hH.1).mpr ⟨this.1, this.2.le⟩

/-- No two observations of opposite sign have a rational ratio. -/
def Generic (X : Fin n → ℝ) : Prop :=
  ∀ i k, ∀ p q : ℕ, 0 < p → 0 < q → X i ≠ 0 → (p:ℝ) * X i + q * X k ≠ 0

theorem ae_generic_weak (hf : WeakDensity f) (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, Generic X := by
  have hp := hf.isProbability
  have hs := hf.isProbability_sample n
  set μ := volume.withDensity fun x => ENNReal.ofReal (f x) with hμ
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ae_all_iff.mpr fun p =>
    ae_all_iff.mpr fun q => ?_
  by_cases hpq : 0 < p ∧ 0 < q
  swap
  · exact .of_forall fun X h1 h2 => absurd ⟨h1, h2⟩ hpq
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpq.1
  have hq0 : (0:ℝ) < q := by exact_mod_cast hpq.2
  by_cases hik : i = k
  · subst hik
    refine .of_forall fun X _ _ h0 h => h0 ?_
    have : ((p:ℝ) + q) * X i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hind : IndepFun (fun X : Fin n → ℝ => X i) (fun X => X k) (sampleLaw f n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ x => x)
      fun _ => aemeasurable_id).indepFun hik
  have hm : (sampleLaw f n).map (fun X => (X i, X k)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply k).aemeasurable).mp hind]
    congr 1
    · exact (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
    · exact (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
  have hS : MeasurableSet {z : ℝ × ℝ | (p:ℝ) * z.1 + q * z.2 = 0} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h0 : μ.prod μ {z : ℝ × ℝ | (p:ℝ) * z.1 + q * z.2 = 0} = 0 := by
    rw [Measure.measure_prod_null hS]
    refine .of_forall fun x => ?_
    refine measure_mono_null (t := {-(p * x / q)}) (fun y hy => ?_) ?_
    · have : (p:ℝ) * x + q * y = 0 := hy
      rw [mem_singleton_iff]; field_simp; linarith
    · exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  rw [← hm, Measure.map_apply (by fun_prop) hS] at h0
  have : ∀ᵐ X ∂sampleLaw f n, ¬ ((p:ℝ) * X i + q * X k = 0) := by
    rw [ae_iff]; simpa using h0
  filter_upwards [this] with X hX _ _ _ using hX

theorem ae_generic (hf : Density f f') (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, Generic X :=
  ae_generic_weak hf.weak n

theorem fixed_closure (hX : Generic X) (hG : G ∈ fixedGrids) :
    ∃ U : Set (ℝ × ℝ), G ∈ closure ((range (fun q : ℚ => ((q:ℝ), (0:ℝ))) ∩ fixedGrids) ∩ U) ∧
      ∀ H ∈ U, ∀ i, bin H.1 H.2 (X i) = bin G.1 G.2 (X i) := by
  obtain ⟨h, a⟩ := G
  obtain ⟨hh, ha⟩ := hG
  change 0 < h at hh
  change a = 0 at ha
  subst ha
  have hb (i : Fin n) := bin_bounds hh 0 (X i)
  simp only [zero_add] at hb
  let V : Set ℝ := {t | 0 < t} ∩ ⋂ i, {t | X i ≠ 0 → bin h 0 (X i) * t < X i ∧
    X i < (bin h 0 (X i) + 1) * t}
  have hV : IsOpen V := by
    refine (isOpen_lt (by fun_prop) (by fun_prop)).inter <| isOpen_iInter_of_finite fun i => ?_
    by_cases hi : X i = 0
    · simp [hi]
    · have : {t : ℝ | X i ≠ 0 → bin h 0 (X i) * t < X i ∧ X i < (bin h 0 (X i) + 1) * t} =
          {t | bin h 0 (X i) * t < X i} ∩ {t | X i < (bin h 0 (X i) + 1) * t} := by
        ext t; simp [hi]
      rw [this]
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hz (i : Fin n) (hi : X i = 0) (t : ℝ) (_ : 0 < t) : bin t 0 (X i) = -1 := by
    simp [bin, hi]
  refine ⟨(fun t : ℝ => (t, (0:ℝ))) '' V, ?_, ?_⟩
  · have e1 : ∀ᶠ t in 𝓝 h, 0 < t := lt_mem_nhds hh
    have e2 : ∀ᶠ t in 𝓝 h, ∀ i, bin h 0 (X i) * t < X i :=
      eventually_all.mpr fun i => (isOpen_lt (f := fun t : ℝ => bin h 0 (X i) * t)
        (by fun_prop) continuous_const).mem_nhds (hb i).1
    have h1 : h ∈ closure V := by
      by_cases hc : ∃ i, 0 < X i ∧ X i = (bin h 0 (X i) + 1) * h
      · obtain ⟨i, hi0, hi⟩ := hc
        have hneg (k : Fin n) (hk : X k < 0) : X k < (bin h 0 (X k) + 1) * h := by
          refine lt_of_le_of_ne (hb k).2 fun he => ?_
          have p1 : 0 < bin h 0 (X i) + 1 := by
            have : (0:ℝ) < (bin h 0 (X i) + 1 : ℤ) := by
              push_cast; by_contra hh'; nlinarith
            exact_mod_cast this
          have p2 : bin h 0 (X k) + 1 < 0 := by
            have : ((bin h 0 (X k) + 1 : ℤ) : ℝ) < 0 := by
              push_cast; by_contra hh'; nlinarith
            exact_mod_cast this
          obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le p1.le
          obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr p2).le
          have hp' : (bin h 0 (X i) : ℝ) + 1 = p := by exact_mod_cast hp
          have hq' : (bin h 0 (X k) : ℝ) + 1 = -q := by
            have : ((-(bin h 0 (X k) + 1) : ℤ) : ℝ) = q := by exact_mod_cast hq
            push_cast at this; linarith
          refine hX i k q p (by omega) (by omega) hi0.ne' ?_
          rw [he, hi, hq', hp']; ring
        refine mem_closure_of_tendsto (x := h) (b := 𝓝[>] h) (f := id) nhdsWithin_le_nhds ?_
        have e3 : ∀ᶠ t in 𝓝 h, ∀ k, X k < 0 → X k < (bin h 0 (X k) + 1) * t :=
          eventually_all.mpr fun k => by
            by_cases hk : X k < 0
            · filter_upwards [(isOpen_lt (g := fun t : ℝ => (bin h 0 (X k) + 1) * t)
              continuous_const (by fun_prop)).mem_nhds (hneg k hk)]
                with t ht _ using ht
            · exact .of_forall fun t h' => absurd h' hk
        filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
          self_mem_nhdsWithin] with t t1 t2 t3 t4
        refine ⟨t1, mem_iInter.mpr fun k hk => ⟨t2 k, ?_⟩⟩
        rcases lt_or_gt_of_ne hk with h' | h'
        · exact t3 k h'
        · have h5 := (hb k).2
          have h6 : (0:ℝ) < bin h 0 (X k) + 1 := by by_contra hh'; nlinarith
          have h7 : h < t := t4
          exact h5.trans_lt (by simpa using mul_lt_mul_of_pos_left h7 h6)
      · push Not at hc
        refine mem_closure_of_tendsto (x := h) (b := 𝓝[<] h) (f := id) nhdsWithin_le_nhds ?_
        have e3 : ∀ᶠ t in 𝓝 h, ∀ k, 0 < X k → X k < (bin h 0 (X k) + 1) * t :=
          eventually_all.mpr fun k => by
            by_cases hk : 0 < X k
            · filter_upwards [(isOpen_lt (g := fun t : ℝ => (bin h 0 (X k) + 1) * t)
              continuous_const (by fun_prop)).mem_nhds
                (lt_of_le_of_ne (hb k).2 (hc k hk))] with t ht _ using ht
            · exact .of_forall fun t h' => absurd h' hk
        filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
          self_mem_nhdsWithin] with t t1 t2 t3 t4
        refine ⟨t1, mem_iInter.mpr fun k hk => ⟨t2 k, ?_⟩⟩
        rcases lt_or_gt_of_ne hk with h' | h'
        · have h5 := (hb k).2
          have h6 : bin h 0 (X k) + 1 ≤ 0 := by
            have h8 : ((bin h 0 (X k) : ℤ) : ℝ) < 0 := by
              have := (hb k).1; by_contra hh'; nlinarith
            have : bin h 0 (X k) < 0 := by exact_mod_cast h8
            omega
          have h7 : t < h := t4
          rcases h6.eq_or_lt with h9 | h9
          · have : (bin h 0 (X k) : ℝ) + 1 = 0 := by exact_mod_cast h9
            change X k < (bin h 0 (X k) + 1) * t
            rw [this, zero_mul]; exact h'
          · have : (bin h 0 (X k) : ℝ) + 1 < 0 := by exact_mod_cast h9
            exact h5.trans_lt (mul_lt_mul_of_neg_left h7 this)
        · exact t3 k h'
    have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    have h2 := closure_minimal (hd.open_subset_closure_inter hV) isClosed_closure h1
    have h3 := image_closure_subset_closure_image (f := fun t : ℝ => (t, (0:ℝ)))
      (s := V ∩ range ((↑) : ℚ → ℝ)) (by fun_prop) (mem_image_of_mem _ h2)
    refine closure_mono ?_ h3
    rintro _ ⟨t, ⟨ht, q, rfl⟩, rfl⟩
    exact ⟨⟨⟨q, rfl⟩, ht.1, rfl⟩, mem_image_of_mem _ ht⟩
  · rintro _ ⟨t, ht, rfl⟩ i
    change bin t 0 (X i) = bin h 0 (X i)
    by_cases hi : X i = 0
    · rw [hz i hi t ht.1, hz i hi h hh]
    · have := mem_iInter.mp ht.2 i hi
      exact (bin_eq_iff ht.1).mpr ⟨by simpa using this.1, by simpa using this.2.le⟩

/-- **The best loss is measurable**, with a free and with a fixed origin. -/
theorem aemeasurable_bestLoss_weak (hf : WeakDensity f) {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) (n : ℕ) :
    AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n) := by
  rcases h𝒢 with rfl | rfl
  · refine (measurable_bestLoss_weak hf (D := range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) ∩ freeGrids)
      ((countable_range _).mono inter_subset_left) (fun G hG => hG.2) n).aemeasurable.congr
      (.of_forall fun X => (bestLoss_eq_weak hf (𝒢 := freeGrids)
        (D := range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) ∩ freeGrids)
        inter_subset_right (fun _ h => h)
        ⟨((1:ℝ), (1:ℝ)), ⟨(1, 1), by simp⟩, one_pos (α := ℝ)⟩ fun G hG => free_closure X hG).symm)
  · refine (measurable_bestLoss_weak hf (D := range (fun q : ℚ => ((q:ℝ), (0:ℝ))) ∩ fixedGrids)
      ((countable_range _).mono inter_subset_left) (fun G hG => hG.2.1) n).aemeasurable.congr ?_
    filter_upwards [ae_generic_weak hf n] with X hX
    exact (bestLoss_eq_weak hf (𝒢 := fixedGrids)
      (D := range (fun q : ℚ => ((q:ℝ), (0:ℝ))) ∩ fixedGrids)
      inter_subset_right (fun _ h => h.1)
      ⟨((1:ℝ), (0:ℝ)), ⟨1, by simp⟩, one_pos (α := ℝ), rfl⟩ fun G hG => fixed_closure hX hG).symm

theorem aemeasurable_bestLoss (hf : Density f f') {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) (n : ℕ) :
    AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n) :=
  aemeasurable_bestLoss_weak hf.weak h𝒢 n

theorem one_mem_grids {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) {h : ℝ} (hh : 0 < h) :
    ((h, 0) : ℝ × ℝ) ∈ 𝒢 := by
  rcases h𝒢 with h1 | h1
  · rw [h1]; exact hh
  · rw [mem_singleton_iff.mp h1]; exact ⟨hh, rfl⟩

theorem integrable_bestLoss_weak (hf : WeakDensity f) {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n) := by
  have h2 := integrable_loss_weak hf (h := 1) (a := 0) zero_lt_one n
  refine h2.mono' (aemeasurable_bestLoss_weak hf h𝒢 n).aestronglyMeasurable (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (bestLoss_nonneg _ _ _)]
  have h3 := bestLoss_le f X (G := (1, 0)) (one_mem_grids h𝒢 zero_lt_one)
  exact h3

theorem integrable_bestLoss (hf : Density f f') {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n) :=
  integrable_bestLoss_weak hf.weak h𝒢 n

end OracleCount.RegularSecond
