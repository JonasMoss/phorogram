module

public import GridH1.RareTube

/-! # From finite unions of intervals to all sets

An open set is an increasing union of finite unions of open intervals. The events of these finite
unions are not nested. The event that infinitely many of them hold has the same probability bound,
and there the bound passes to the open set. An arbitrary set of measure at most μ lies in an open
set of measure at most 2 μ. This avoids an extension of the martingale bounds to general weights. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic
open scoped Topology Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem weight_empty : Weight (ind (∅ : Set ℝ)) := by
  refine ⟨fun t => by simp [ind], ?_⟩
  have : {t | ¬ ContinuousAt (ind (∅ : Set ℝ)) t} = ∅ := by
    ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not, ind, indicator_empty]
    exact continuousAt_const
  rw [this]; exact countable_empty

theorem ind_bound (D : Set ℝ) (t : ℝ) : |ind D t| ≤ 1 := by
  by_cases h : t ∈ D <;> simp [ind, h]

theorem weight_union {A B : Set ℝ} (hA : Weight (ind A)) (hB : Weight (ind B)) :
    Weight (ind (A ∪ B)) := by
  refine ⟨ind_bound _, (hA.breaks.union hB.breaks).mono fun t ht => ?_⟩
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  refine ht ?_
  have he : ind (A ∪ B) = fun t => max (ind A t) (ind B t) := by
    funext t
    by_cases h1 : t ∈ A <;> by_cases h2 : t ∈ B <;> simp [ind, h1, h2]
  rw [he]
  exact hn.1.max hn.2

theorem weight_Ioo (a b : ℝ) : Weight (ind (Ioo a b)) := by
  refine ⟨ind_bound _, (Set.toFinite {a, b}).countable.mono fun t ht => ?_⟩
  by_contra hn
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
  refine ht ?_
  by_cases h : t ∈ Ioo a b
  · refine (continuousAt_const (y := (1:ℝ))).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds h] with x hx
    simp [ind, indicator_of_mem hx]
  · have hc : t ∉ Icc a b := fun hc => h ⟨lt_of_le_of_ne hc.1 (Ne.symm hn.1),
      lt_of_le_of_ne hc.2 hn.2⟩
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with x hx
    exact (indicator_of_notMem (fun h => hx (Ioo_subset_Icc_self h)) _).symm

/-- An open set is an increasing union of sets that are allowed as weights. -/
theorem open_exhaustion {U : Set ℝ} (hU : IsOpen U) :
    ∃ D : ℕ → Set ℝ, Monotone D ∧ (∀ n, MeasurableSet (D n)) ∧ (∀ n, Weight (ind (D n))) ∧
      ⋃ n, D n = U := by
  obtain ⟨q, hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let f (i : ℕ) : Set ℝ := if Ioo ((q i).1:ℝ) (q i).2 ⊆ U then Ioo ((q i).1:ℝ) (q i).2 else ∅
  have hfU (i : ℕ) : f i ⊆ U := by
    unfold f; split
    · assumption
    · exact empty_subset _
  have hfm (i : ℕ) : MeasurableSet (f i) := by
    unfold f; split
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hfw (i : ℕ) : Weight (ind (f i)) := by
    unfold f; split
    · exact weight_Ioo _ _
    · exact weight_empty
  refine ⟨accumulate f, monotone_accumulate,
    fun n => MeasurableSet.biUnion (to_countable _) fun i _ => hfm i, fun n => ?_,
    ?_⟩
  · induction n with
    | zero => rw [accumulate_zero_nat]; exact hfw 0
    | succ n ih => rw [accumulate_succ]; exact weight_union ih (hfw _)
  · rw [iUnion_accumulate]
    refine Subset.antisymm (iUnion_subset hfU) fun x hx => ?_
    obtain ⟨l, u, hx', hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hx'.1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hx'.2
    obtain ⟨i, hi⟩ := hq (a, b)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have h1 : Ioo ((q i).1:ℝ) (q i).2 ⊆ U := by
      rw [hi]; exact (Ioo_subset_Ioo ha1.le hb2.le).trans hs
    have h2 : f i = Ioo ((q i).1:ℝ) (q i).2 := ite_eq_left h1
    rw [h2, hi]
    exact ⟨ha2, hb1⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If every event fails with probability at most p, then so does the event that infinitely many of
them hold. -/
theorem infinitely_often {G : ℕ → Set Ω} {p : ℝ} (hm : ∀ n, MeasurableSet (G n))
    (hp : ∀ n, P.real (G n)ᶜ ≤ p) :
    ∃ H : Set Ω, MeasurableSet H ∧ P.real Hᶜ ≤ p ∧ ∀ w ∈ H, ∃ᶠ n in atTop, w ∈ G n := by
  let F (N : ℕ) : Set Ω := ⋂ n ≥ N, (G n)ᶜ
  have hF : Monotone F := fun a b hab w hw => mem_iInter₂.mpr fun n hn =>
    mem_iInter₂.mp hw n (hab.trans hn)
  have hFm (N : ℕ) : MeasurableSet (F N) :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (hm n).compl
  refine ⟨(⋃ N, F N)ᶜ, (MeasurableSet.iUnion hFm).compl, ?_, fun w hw => ?_⟩
  · rw [compl_compl]
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ N, F N))).comp
      (tendsto_measure_iUnion_atTop (μ := P) hF)
    exact le_of_tendsto' h1 fun N => (measureReal_mono
      (show F N ⊆ (G N)ᶜ from fun w hw => mem_iInter₂.mp hw N le_rfl)).trans (hp N)
  · rw [frequently_atTop]
    intro N
    by_contra! hn
    exact hw (mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n h => hn n h⟩)

variable {ε y μ β : ℝ} {τ : Ω → Finset ℝ} {S : Set ℝ}

/-- An open set that contains the part of S in [0,1] and has at most twice the measure. -/
theorem open_cover (hμ : 0 < μ) (hS : volume.real (S ∩ Icc 0 1) ≤ μ) :
    ∃ U : Set ℝ, IsOpen U ∧ S ∩ Icc 0 1 ⊆ U ∧ volume U ≤ ENNReal.ofReal (2*μ) := by
  have hfin : volume (S ∩ Icc (0:ℝ) 1) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
  obtain ⟨U, h1, h2, h3⟩ := Set.exists_isOpen_le_add (S ∩ Icc (0:ℝ) 1) volume
    (ENNReal.ofReal_pos.mpr hμ).ne'
  refine ⟨U, h2, h1, h3.trans ?_⟩
  rw [two_mul, ENNReal.ofReal_add hμ.le hμ.le]
  exact add_le_add_left ((ENNReal.le_ofReal_iff_toReal_le hfin hμ.le).mpr hS) _

/-- The bound for an arbitrary fixed set S, on one event. -/
theorem rare_set_event (h : MeshLaws P ε τ) (hS : volume.real (S ∩ Icc 0 1) ≤ μ)
    (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β) (hβ' : β < 1/6) (hy : 1 ≤ y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 50 * exp (-y) ∧
      ∀ w ∈ G, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤ rareFactor β * y^12 * (a*μ^β) := by
  have he := h.positive
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hεμ
  obtain ⟨U, hU, hSU, hUμ⟩ := open_cover hμ hS
  obtain ⟨D, hDm, hDme, hDw, hDU⟩ := open_exhaustion hU
  let ν := min (2*μ) 1
  have hν (n : ℕ) : volume.real (D n ∩ Ico 0 1) ≤ ν := by
    refine le_min ?_ ?_
    · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) hUμ)
      exact inter_subset_left.trans ((subset_iUnion D n).trans hDU.le)
    · refine (measureReal_mono inter_subset_right measure_Ico_lt_top.ne).trans ?_
      simp
  have hν0 : ε^2 ≤ ν := le_min (by linarith) (hεμ.trans hμ1)
  choose G hG hp hs using fun n => rare_tube_event h (hDme n) (hDw n) (hν n) hν0 (min_le_right _ _)
    hβ hβ' hy
  obtain ⟨H, hH, hpH, hsH⟩ := infinitely_often hG hp
  refine ⟨H, hH, hpH, fun w hw u hu a ha => ?_⟩
  let T := timeTubeSet (preState ε (τ w)) u a
  have hT : volume T < ⊤ := timeTubeSet_finite _ _ _
  have hfin : volume (⋃ n, D n ∩ T) ≠ ⊤ :=
    ((measure_mono (iUnion_subset fun n => inter_subset_right)).trans_lt hT).ne
  have hlim := (ENNReal.tendsto_toReal hfin).comp (tendsto_measure_iUnion_atTop (μ := volume)
    (s := fun n => D n ∩ T) fun m n hmn => inter_subset_inter_left _ (hDm hmn))
  have hbound := le_of_tendsto_of_frequently hlim
    ((hsH w hw).mono fun n hn => hs n w hn u hu a ha)
  have hsub : S ∩ T ⊆ ⋃ n, D n ∩ T := by
    rw [← iUnion_inter, hDU]
    exact fun t ht => ⟨hSU ⟨ht.1, Ioc_subset_Icc_self ht.2.1⟩, ht.2⟩
  have hrate : ν^β ≤ 2*μ^β := by
    calc ν^β ≤ (2*μ)^β :=
          rpow_le_rpow ((by positivity : (0:ℝ) ≤ ε^2).trans hν0) (min_le_left _ _) hβ
      _ = 2^β*μ^β := mul_rpow (by norm_num) hμ.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_self' (by norm_num) (by linarith))
        (rpow_nonneg hμ.le _)
  refine (measureReal_mono hsub hfin).trans (hbound.trans ?_)
  have hK := testFactor_nonneg hβ'
  have ha0 : 0 < a := he.trans_le ha.1
  have hy0 : 0 < y := by linarith
  calc 17*(3 + 2*testFactor β) * y^12 * a * ν^β ≤
      17*(3 + 2*testFactor β) * y^12 * a * (2*μ^β) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = _ := by unfold rareFactor; ring

/-- Lemma 1 of `oracle/notes/grid-law.md`, with every exponent β < 1/6. The variable R depends on
the set S, on μ, on ε and on β, but all its moments have bounds that depend on β only. On one event
of probability one the bound holds for all curves of energy one and all radii between ε and 1. -/
theorem _root_.OracleCount.MeshLaws.rare_envelope (h : MeshLaws P ε τ) (hβ : 0 ≤ β)
    (hβ' : β < 1/6) (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1) (hS : volume.real (S ∩ Icc 0 1) ≤ μ) :
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ w, 1 ≤ R w) ∧
      (∀ k : ℕ, Integrable (fun w => R w ^ k) P ∧
        (∫ w, R w ^ k ∂P) ≤ Tube.momentBound 50 (rareFactor β) k) ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤ R w * a * μ^β := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  choose G hm hp hs using fun n => rare_set_event h hS hεμ hμ1 hβ hβ' (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  have hK := rareFactor_ge hβ'
  refine ⟨Tube.envelope bad (rareFactor β), Tube.envelope_measurable bad hm' _,
    Tube.envelope_ge_one bad hK,
    Tube.envelope_moment bad (by norm_num) (zero_le_one.trans hK) hm' hp, ?_⟩
  filter_upwards [Tube.firstGood_success bad hp] with w hw u hu a ha
  exact (hs (Tube.firstGood bad w) w (not_not.mp hw) u hu a ha).trans_eq (mul_assoc _ _ _).symm

/-- The statement in the form of the note, with exponent 1/7 and the measure written out. The curves
are absolutely continuous with ∫ u'^2 ≤ 1. -/
theorem _root_.OracleCount.MeshLaws.rare_time (h : MeshLaws P ε τ) (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1)
    (hS : volume.real (S ∩ Icc 0 1) ≤ μ) :
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ w, 0 ≤ R w) ∧
      (∀ k : ℕ, Integrable (fun w => R w ^ k) P ∧
        (∫ w, R w ^ k ∂P) ≤ Tube.momentBound 50 (rareFactor (1/7)) k) ∧
      ∀ᵐ w ∂P, ∀ u : ℝ → ℝ, AbsolutelyContinuousOnInterval u 0 1 →
        IntervalIntegrable (fun t => deriv u t ^ 2) volume 0 1 →
        (∫ t in (0:ℝ)..1, deriv u t ^ 2) ≤ 1 → ∀ a ∈ Icc ε 1,
        volume.real {t | t ∈ S ∩ Icc 0 1 ∧ |preState ε (τ w) t - u t| ≤ a} ≤
          R w * a * μ^(1/7:ℝ) := by
  obtain ⟨R, h1, h2, h3, h4⟩ := h.rare_envelope (β := 1/7) (by norm_num) (by norm_num) hεμ hμ1 hS
  refine ⟨R, h1, fun w => zero_le_one.trans (h2 w), h3, ?_⟩
  filter_upwards [h4] with w hw u hu hi hE a ha
  refine le_of_eq_of_le ?_ (hw u (HasEnergyOn.of_absolute zero_le_one hu hi hE) a ha)
  -- the two sets differ at most in the point 0
  refine measureReal_congr ?_
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with t ht
  refine ⟨fun hx => ⟨hx.1.1, ⟨lt_of_le_of_ne hx.1.2.1 (Ne.symm ht), hx.1.2.2⟩, hx.2⟩,
    fun hx => ⟨⟨hx.1, Ioc_subset_Icc_self hx.2.1⟩, hx.2.2⟩⟩

end OracleCount.GridH1
