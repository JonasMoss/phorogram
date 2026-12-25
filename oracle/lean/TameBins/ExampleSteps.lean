module

public import TameBins.ExampleEnds

/-!
# Step functions are in the class, and what `Flats` says

`inClass_of_step`: every step density is in the class. The uniform density on [0,1] has one flat
interval, a density with two steps has two. `Flats.range_eq` confirms the comment on `Flats`: the
sets `J k` are exactly the maximal flat intervals, without repetition.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ} {S : Set ℝ} {K : ℕ} {J : Fin K → Set ℝ}

/-- **Step functions.** A density that is locally constant off a finite set is in the class. -/
theorem inClass_of_step (hf : Density f) (Z : Finset ℝ)
    (h : ∀ x ∉ Z, ∃ c, ∀ᶠ y in 𝓝 x, f y = c) : Shape f ∧ LogShape f ∧ GapEnds f := by
  have hd : ∀ x ∉ Z, deriv f x = 0 := fun x hx => by
    obtain ⟨c, hc⟩ := h x hx
    exact ((hasDerivAt_const x c).congr_of_eventuallyEq hc).deriv
  have far : ∀ l : Filter ℝ, l = atTop ∨ l = atBot → GoodEnd f l fun x => |x| := by
    intro l hl
    have h1 : ∀ᶠ x in l, deriv f x = 0 := by
      have h2 : ∀ᶠ x in l, x ∉ Z := by
        rcases hl with rfl | rfl
        · obtain ⟨b, hb⟩ := Z.bddAbove
          exact (eventually_gt_atTop b).mono fun x hx hZ => (hb hZ).not_gt hx
        · obtain ⟨b, hb⟩ := Z.bddBelow
          exact (eventually_lt_atBot b).mono fun x hx hZ => (hb hZ).not_gt hx
      exact h2.mono hd
    exact .of_order (Or.inl ⟨hl, rfl⟩) zero_ne_one
      (tendsto_const_nhds.congr' (h1.mono fun x hx => by simp [TameBins.order, hx]))
      (integrableAt_of_decay (C := 0) hl (h1.mono fun x hx => by simp [hx]))
  refine inClass hf Z (fun x hx => Or.inl (h x hx)) (far _ (Or.inl rfl)) (far _ (Or.inr rfl)) ?_
  intro z _
  have h1 : ∀ᶠ x in 𝓝[≠] z, deriv f x = 0 := by
    have h2 : ∀ᶠ x in 𝓝 z, x ∉ (Z.erase z : Finset ℝ) :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x a b
    exact hd x fun hZ => a (Finset.mem_erase.2 ⟨b, hZ⟩)
  have side : ∀ l : Filter ℝ, l = 𝓝[>] z ∨ l = 𝓝[<] z → l ≤ 𝓝[≠] z →
      GoodEnd f l fun x => |x - z| := fun l hl hle =>
    .quiet (K := 0) (C := 0) hl le_rfl ((h1.filter_mono hle).mono fun x hx => by simp [hx])
      ((h1.filter_mono hle).mono fun x hx => by simp [hx])
  exact ⟨side _ (Or.inl rfl) (nhdsWithin_mono z fun y (hy : z < y) => hy.ne'),
    side _ (Or.inr rfl) (nhdsWithin_mono z fun y (hy : y < z) => hy.ne)⟩

/-! ## Flat intervals -/

/-- A flat interval has one height, and `f` has it on both sides near each point. -/
theorem IsFlat.sides (h : IsFlat f S) : ∃ c, 0 < c ∧ ∀ x ∈ S,
    (∀ᶠ y in 𝓝[<] x, f y = c) ∧ ∀ᶠ y in 𝓝[>] x, f y = c := by
  obtain ⟨c, hc, hfin⟩ := h.const
  refine ⟨c, hc, fun x hx => ?_⟩
  have h1 : ∀ᶠ y in 𝓝[≠] x, f y = c := by
    have h2 : ∀ᶠ y in 𝓝 x, y ∉ {y ∈ S | f y ≠ c} \ {x} :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hx)] with y a b d
    by_contra h3
    exact a ⟨⟨d, h3⟩, b⟩
  exact ⟨h1.filter_mono (nhdsLT_le_nhdsNE x), h1.filter_mono (nhdsGT_le_nhdsNE x)⟩

theorem eq_of_near {l : Filter ℝ} [l.NeBot] {c d : ℝ} (h : ∀ᶠ y in l, f y = c)
    (h' : ∀ᶠ y in l, f y = d) : c = d := by
  obtain ⟨y, h1, h2⟩ := (h.and h').exists
  rw [← h1, h2]

/-- An open interval on which `f` is a positive constant is flat. -/
theorem isFlat_Ioo {a b c : ℝ} (hab : a < b) (hc : 0 < c) (h : ∀ x ∈ Ioo a b, f x = c) :
    IsFlat f (Ioo a b) := by
  refine ⟨isOpen_Ioo, nonempty_Ioo.2 hab, ordConnected_Ioo, c, hc, ?_⟩
  rw [show {x ∈ Ioo a b | f x ≠ c} = ∅ from eq_empty_of_forall_notMem fun x hx => hx.2 (h x hx.1)]
  exact finite_empty

theorem Flats.eq_of_subset (h : Flats f J) (hS : IsFlat f S) {k : Fin K} (hk : J k ⊆ S) :
    S = J k := by
  obtain ⟨i, hi, _⟩ := h.all S hS
  obtain ⟨j, _, hj⟩ := h.all (J k) (h.flat k)
  have : i = k := (hj i (hk.trans hi)).trans (hj k le_rfl).symm
  exact (this ▸ hi).antisymm hk

/-- No flat interval is listed twice. -/
theorem Flats.injective (h : Flats f J) : Function.Injective J := fun i k hik => by
  obtain ⟨j, _, hj⟩ := h.all (J k) (h.flat k)
  exact (hj i hik.ge).trans (hj k le_rfl).symm

/-- The sets `J k` are exactly the maximal flat intervals. -/
theorem Flats.range_eq (h : Flats f J) :
    range J = {S | IsFlat f S ∧ ∀ S', IsFlat f S' → S ⊆ S' → S' = S} := by
  ext S
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨h.flat k, fun S' h1 h2 => h.eq_of_subset h1 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk, _⟩ := h.all S h1
    exact ⟨k, h2 _ (h.flat k) hk⟩

/-- No flat intervals if `f' ≠ 0` off a finite set. -/
theorem flats_of_slope (Z : Finset ℝ) (h : ∀ x ∉ Z, deriv f x ≠ 0 ∨ f x = 0)
    (J : Fin 0 → Set ℝ) : Flats f J := by
  refine ⟨fun k => k.elim0, fun S hS => ?_⟩
  exfalso
  obtain ⟨c, hc, hS'⟩ := hS.const
  have hinf : S.Infinite := by
    obtain ⟨x, hx⟩ := hS.nonempty
    exact infinite_of_mem_nhds x (hS.isOpen.mem_nhds hx)
  obtain ⟨x, hx, hx'⟩ := (hinf.sdiff (Z.finite_toSet.union hS')).nonempty
  simp only [mem_union, Finset.mem_coe, not_or] at hx'
  have hxc : f x = c := by_contra fun h1 => hx'.2 ⟨hx, h1⟩
  have h2 : ∀ᶠ y in 𝓝 x, f y = c := by
    filter_upwards [hS.isOpen.mem_nhds hx, hS'.isClosed.isOpen_compl.mem_nhds hx'.2] with y a b
    exact by_contra fun h1 => b ⟨a, h1⟩
  rcases h x hx'.1 with h3 | h3
  · exact h3 ((hasDerivAt_const x c).congr_of_eventuallyEq h2).deriv
  · exact hc.ne' (hxc.symm.trans h3)

/-! ## Example 1: the uniform density -/

/-- The uniform density on [0,1]. -/
def uniform01 : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ => 1

theorem uniform_out {x : ℝ} (h : x ∉ Icc (0 : ℝ) 1) : uniform01 x = 0 := indicator_of_notMem h _

theorem uniform_density : Density uniform01 := by
  refine ⟨measurable_const.indicator measurableSet_Icc, indicator_nonneg fun _ _ => zero_le_one,
    ?_, ?_⟩
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  · rw [uniform01, integral_indicator measurableSet_Icc]; simp

theorem uniform_local {x : ℝ} (hx : x ∉ ({0, 1} : Finset ℝ)) :
    ∃ c, ∀ᶠ y in 𝓝 x, uniform01 y = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rcases lt_or_gt_of_ne hx.1 with h | h
  · exact ⟨0, (eventually_lt_nhds h).mono fun y hy => uniform_out fun h => hy.not_ge h.1⟩
  rcases lt_or_gt_of_ne hx.2 with h' | h'
  · refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_nhds h, eventually_lt_nhds h'] with y a b
    exact indicator_of_mem (⟨a.le, b.le⟩ : y ∈ Icc (0 : ℝ) 1) _
  · exact ⟨0, (eventually_gt_nhds h').mono fun y hy => uniform_out fun h => hy.not_ge h.2⟩

/-- **Example 1.** The uniform density on [0,1] is in the class. -/
theorem uniform_inClass : Shape uniform01 ∧ LogShape uniform01 ∧ GapEnds uniform01 ∧
    IsDomain uniform01 (Icc 0 1) := by
  obtain ⟨h1, h2, h3⟩ := inClass_of_step uniform_density {0, 1} fun x hx => uniform_local hx
  exact ⟨h1, h2, h3, isDomain_indicator isClosed_Icc ordConnected_Icc le_rfl⟩

/-- Its only maximal flat interval is (0,1). -/
theorem uniform_flats : Flats uniform01 ![Ioo (0 : ℝ) 1] := by
  have h1 : IsFlat uniform01 (Ioo 0 1) :=
    isFlat_Ioo one_pos one_pos fun x hx => indicator_of_mem (Ioo_subset_Icc_self hx) _
  refine ⟨fun k => by simpa using h1, fun S hS => ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨c, hc, h⟩ := hS.sides
  intro x hx
  constructor
  · by_contra h0
    refine hc.ne' (eq_of_near (h x hx).1 ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    exact uniform_out fun h' => h0 (h'.1.trans_lt hy)
  · by_contra h0
    refine hc.ne' (eq_of_near (h x hx).2 ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    exact uniform_out fun h' => h0 (hy.trans_le h'.2)

/-! ## Example 6: two steps -/

/-- Height 1/2 on [0,1) and height 1/4 on [1,3]. -/
def twoStep : ℝ → ℝ := fun x =>
  (Ico (0 : ℝ) 1).indicator (fun _ => 1 / 2) x + (Icc (1 : ℝ) 3).indicator (fun _ => 1 / 4) x

theorem twoStep_left {x : ℝ} (h : x ∈ Ico (0 : ℝ) 1) : twoStep x = 1 / 2 := by
  have : x ∉ Icc (1 : ℝ) 3 := fun h' => h.2.not_ge h'.1
  simp [twoStep, h, this]

theorem twoStep_right {x : ℝ} (h : x ∈ Icc (1 : ℝ) 3) : twoStep x = 1 / 4 := by
  have : x ∉ Ico (0 : ℝ) 1 := fun h' => h'.2.not_ge h.1
  simp [twoStep, h, this]

theorem twoStep_out {x : ℝ} (h : x ∉ Icc (0 : ℝ) 3) : twoStep x = 0 := by
  have h1 : x ∉ Icc (1 : ℝ) 3 := fun h' => h ⟨zero_le_one.trans h'.1, h'.2⟩
  have h2 : x ∉ Ico (0 : ℝ) 1 := fun h' => h ⟨h'.1, h'.2.le.trans (by norm_num)⟩
  simp [twoStep, h1, h2]

theorem twoStep_density : Density twoStep := by
  have i1 : Integrable ((Ico (0 : ℝ) 1).indicator fun _ => (1 / 2 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  have i2 : Integrable ((Icc (1 : ℝ) 3).indicator fun _ => (1 / 4 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine ⟨(measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator measurableSet_Icc), fun x => add_nonneg
      (indicator_nonneg (fun _ _ => by norm_num) x) (indicator_nonneg (fun _ _ => by norm_num) x),
    i1.add i2, ?_⟩
  simp only [twoStep]
  rw [integral_add i1 i2, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Icc]
  simp
  norm_num

theorem twoStep_local {x : ℝ} (hx : x ∉ ({0, 1, 3} : Finset ℝ)) :
    ∃ c, ∀ᶠ y in 𝓝 x, twoStep y = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rcases lt_or_gt_of_ne hx.1 with h | h
  · exact ⟨0, (eventually_lt_nhds h).mono fun y hy => twoStep_out fun h => hy.not_ge h.1⟩
  rcases lt_or_gt_of_ne hx.2.1 with h' | h'
  · refine ⟨1 / 2, ?_⟩
    filter_upwards [eventually_gt_nhds h, eventually_lt_nhds h'] with y a b
    exact twoStep_left ⟨a.le, b⟩
  rcases lt_or_gt_of_ne hx.2.2 with h'' | h''
  · refine ⟨1 / 4, ?_⟩
    filter_upwards [eventually_gt_nhds h', eventually_lt_nhds h''] with y a b
    exact twoStep_right ⟨a.le, b.le⟩
  · exact ⟨0, (eventually_gt_nhds h'').mono fun y hy => twoStep_out fun h => hy.not_ge h.2⟩

/-- **Example 6.** A density with a jump between two flat pieces is in the class. -/
theorem twoStep_inClass : Shape twoStep ∧ LogShape twoStep ∧ GapEnds twoStep ∧
    IsDomain twoStep (Icc 0 3) := by
  obtain ⟨h1, h2, h3⟩ := inClass_of_step twoStep_density {0, 1, 3} fun x hx => twoStep_local hx
  exact ⟨h1, h2, h3, isClosed_Icc, ordConnected_Icc, fun x hx => twoStep_out hx⟩

/-- Its maximal flat intervals are (0,1) and (1,3). -/
theorem twoStep_flats : Flats twoStep ![Ioo (0 : ℝ) 1, Ioo (1 : ℝ) 3] := by
  have f1 : IsFlat twoStep (Ioo 0 1) := isFlat_Ioo one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    fun x hx => twoStep_left (Ioo_subset_Ico_self hx)
  have f2 : IsFlat twoStep (Ioo 1 3) := isFlat_Ioo (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
    fun x hx => twoStep_right (Ioo_subset_Icc_self hx)
  refine ⟨fun k => by fin_cases k <;> assumption, fun S hS => ?_⟩
  obtain ⟨c, hc, h⟩ := hS.sides
  have h0 : ∀ x ∈ S, 0 < x := fun x hx => by
    by_contra h0
    refine hc.ne' (eq_of_near (h x hx).1 ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    exact twoStep_out fun h' => h0 (h'.1.trans_lt hy)
  have h3 : ∀ x ∈ S, x < 3 := fun x hx => by
    by_contra h0
    refine hc.ne' (eq_of_near (h x hx).2 ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    exact twoStep_out fun h' => h0 (hy.trans_le h'.2)
  have left : ∀ x ∈ S, x ≤ 1 → c = 1 / 2 := fun x hx h1 => by
    refine eq_of_near (h x hx).1 ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (h0 x hx)).filter_mono nhdsWithin_le_nhds] with y (hy : y < x) hy'
    exact twoStep_left ⟨hy'.le, hy.trans_le h1⟩
  have right : ∀ x ∈ S, 1 ≤ x → c = 1 / 4 := fun x hx h1 => by
    refine eq_of_near (h x hx).2 ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (h3 x hx)).filter_mono nhdsWithin_le_nhds] with y (hy : x < y) hy'
    exact twoStep_right ⟨h1.trans hy.le, hy'.le⟩
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  rcases le_or_gt x₀ 1 with h1 | h1
  · have e := left x₀ hx₀ h1
    have hlt : ∀ x ∈ S, x < 1 := fun x hx => by
      by_contra h2
      have := right x hx (not_lt.1 h2)
      rw [e] at this; norm_num at this
    refine ⟨0, fun x hx => ⟨h0 x hx, hlt x hx⟩, fun k hk => ?_⟩
    fin_cases k
    · rfl
    · exact absurd (show x₀ ∈ Ioo (1 : ℝ) 3 from hk hx₀).1 (not_lt.2 h1)
  · have e := right x₀ hx₀ h1.le
    have hgt : ∀ x ∈ S, 1 < x := fun x hx => by
      by_contra h2
      have := left x hx (not_lt.1 h2)
      rw [e] at this; norm_num at this
    refine ⟨1, fun x hx => ⟨hgt x hx, h3 x hx⟩, fun k hk => ?_⟩
    fin_cases k
    · exact absurd (show x₀ ∈ Ioo (0 : ℝ) 1 from hk hx₀).2 (not_lt.2 h1.le)
    · rfl

end TameBins
