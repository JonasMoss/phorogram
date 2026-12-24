module

public import FreeCuts.TiltAuxCut
public import FreeCuts.Interface
public import FreeCuts.Exists

/-!
# An arbitrarily small tilt removes the ambiguity

`fixedCounts X` is the number of `0 < i < n` such that exactly `i` observations lie below `i/n`. For
the uniform density the best histograms have between 1 and `1 + fixedCounts X` occupied bins. For
`f x = 1 + κ (2x - 1)` with small `κ > 0` all of them have `1 + fixedCounts X`.
-/

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot} {ε : ℝ}

/-- The numbers `0 < i < n` such that exactly `i` observations are below `i/n`. -/
def fixedSet (X : Fin n → ℝ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter fun i : ℕ => below X ((i : ℝ) / n) = i

/-- How many numbers `0 < i < n` have exactly `i` observations below `i/n`. -/
def fixedCounts (X : Fin n → ℝ) : ℕ := (fixedSet X).card

/-- The uniform density on [0,1]. -/
def flat : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ => 1

/-- The density `1 + κ (2x - 1)` on [0,1]. -/
def tilt (κ : ℝ) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x => 1 + κ * (2 * x - 1)

/-! ## Samples in general position -/

/-- All observations are in [0,1] and farther than `2ε` from all points `k/n`. -/
def Clear (ε : ℝ) (X : Fin n → ℝ) : Prop :=
  ∀ i, X i ∈ Icc (0 : ℝ) 1 ∧ ∀ k ≤ n, 2 * ε < |X i - (k : ℝ) / n|

theorem Clear.near (h : Clear ε X) {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : |t - (k : ℝ) / n| ≤ 2 * ε) :
    below X t = below X ((k : ℝ) / n) ∧ upto X t = below X ((k : ℝ) / n) :=
  count_near fun i => ht.trans_lt ((h i).2 k hk)

theorem ae_clear (hn : 0 < n) : ∀ᵐ X ∂(unif n), ∃ ε > 0, Clear ε X := by
  have h1 : ∀ i : Fin n, ∀ᵐ X ∂(unif n),
      X i ∈ Icc (0 : ℝ) 1 ∧ ∀ k ∈ Finset.range (n + 1), X i ≠ (k : ℝ) / n := by
    intro i
    have h2 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
        x ∈ Icc (0 : ℝ) 1 ∧ ∀ k ∈ Finset.range (n + 1), x ≠ (k : ℝ) / n := by
      refine (ae_restrict_mem measurableSet_Icc).and ?_
      rw [Finset.eventually_all]
      exact fun k _ => Measure.ae_ne _ _
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
      i).ae h2
  filter_upwards [ae_all_iff.2 h1] with X hX
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, _, ha⟩ := (Finset.univ ×ˢ Finset.range (n + 1) : Finset (Fin n × ℕ)).exists_min_image
    (fun a => |X a.1 - (a.2 : ℝ) / n|) ⟨(⟨0, hn⟩, 0), by simp⟩
  have ha0 : 0 < |X a.1 - (a.2 : ℝ) / n| := by
    rename_i hm
    exact abs_pos.2 (sub_ne_zero.2 ((hX a.1).2 a.2 (Finset.mem_product.1 hm).2))
  refine ⟨|X a.1 - (a.2 : ℝ) / n| / 4, by positivity, fun i => ⟨(hX i).1, fun k hk => ?_⟩⟩
  have := ha (i, k) (by simp; omega)
  simp only at this
  linarith

/-! ## Densities close to 1 -/

section close
variable (hn : 0 < n) (hf : IsDensity f) (hX : Clear ε X)
  (hε : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ ε)
include hn hf hX hε

theorem counts_subset (h : IsOptimal f X s) :
    counts s ⊆ insert 0 (insert n (fixedSet X)) := by
  intro i hi
  obtain ⟨z, hz, rfl⟩ := mem_counts.1 hi
  have hd := h.dev_le hn hf (fun i => (hX i).1) hε hz
  have hc := h.1.count z hz
  have hz2 : z.2 ≤ n := hc.2.trans (upto_le X _)
  have := hX.near hz2 (t := z.1) (by rw [abs_sub_comm]; exact hd)
  simp only [Finset.mem_insert, fixedSet, Finset.mem_filter, Finset.mem_Ioo]
  by_cases h0 : z.2 = 0
  · exact Or.inl h0
  by_cases h1 : z.2 = n
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)

omit hf hX hε in
theorem card_target : (insert 0 (insert n (fixedSet X))).card = fixedCounts X + 2 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]; · rfl
  · simp [fixedSet]
  · simp [fixedSet, hn.ne]

theorem bins_le_fixed (h : IsOptimal f X s) : bins s ≤ 1 + fixedCounts X := by
  have h1 := Finset.card_le_card (counts_subset hn hf hX hε h)
  rw [card_target hn] at h1
  obtain ⟨t, rfl, hc, -⟩ := h.1.shape
  have := bins_succ _ _ hc; omega

omit hf hX hε in
theorem fixed_le_bins (h : IsPartition X s) (hA : fixedSet X ⊆ counts s) :
    1 + fixedCounts X ≤ bins s := by
  obtain ⟨t, rfl, hc, hl⟩ := h.shape
  have h1 : insert 0 (insert n (fixedSet X)) ⊆ counts ((0, 0) :: t) := by
    refine Finset.insert_subset (mem_counts.2 ⟨(0, 0), by simp, rfl⟩)
      (Finset.insert_subset (mem_counts.2 ⟨(1, n), ?_, rfl⟩) hA)
    rw [← hl]; exact List.getLast_mem _
  have h1 := Finset.card_le_card h1
  rw [card_target hn] at h1
  have := bins_succ _ _ hc; omega

/-- A fixed count that is missing at the knots gives a meeting that is no observation. -/
theorem exists_meeting (h : IsOptimal f X s) {i : ℕ} (hi : i ∈ fixedSet X) (hs : i ∉ counts s) :
    ∃ u p q v, s = u ++ p :: q :: v ∧ p.2 < i ∧ i < q.2 ∧
      ∀ᶠ t in 𝓝 (meet p q i), below X t ≤ i ∧ i ≤ upto X t := by
  simp only [fixedSet, Finset.mem_filter, Finset.mem_Ioo] at hi
  obtain ⟨t, rfl, hc, hl⟩ := h.1.shape
  obtain ⟨u, p, q, v, e, h1, h2⟩ := exists_bin_of_missing _ _ hc (i := i) hi.1.1
    (by rw [hl]; exact hi.1.2) hs
  refine ⟨u, p, q, v, e, h1, h2, ?_⟩
  have hd : ∀ z ∈ ((0, 0) :: t : List Knot), |dev n z| ≤ 2 * ε := fun z hz =>
    h.dev_le hn hf (fun i => (hX i).1) hε hz
  have hm := meet_dev hn h1 h2 (hd p (by rw [e]; simp)) (hd q (by rw [e]; simp))
  have h3 : ∀ j, ∀ᶠ t in 𝓝 (meet p q i), |t - (i : ℝ) / n| < |X j - (i : ℝ) / n| := by
    intro j
    have : ContinuousAt (fun t => |t - (i : ℝ) / n|) (meet p q i) := by fun_prop
    exact this.eventually_lt_const (hm.trans_lt ((hX j).2 i hi.1.2.le))
  filter_upwards [eventually_all.2 h3] with t ht
  have := count_near ht
  omega

/-- For every density close to 1 the greatest number of bins is `1 + fixedCounts X`. -/
theorem mMax_eq : mMax f X = 1 + fixedCounts X := by
  obtain ⟨s₀, h0⟩ := exists_optimal hf hn fun i => (hX i).1
  obtain ⟨s, hs, hb⟩ := h0.exists_mMax
  refine le_antisymm (hb ▸ bins_le_fixed hn hf hX hε hs) (hb ▸ fixed_le_bins hn hs.1 fun i hi => ?_)
  by_contra hc
  obtain ⟨u, p, q, v, rfl, h1, h2, h3⟩ := exists_meeting hn hf hX hε hs hi hc
  obtain ⟨h4, h5⟩ := hs.cut_free hn hf h1 h2 h3.self_of_nhds
  have := h4.le_mMax
  omega

/-- For every strictly monotone density close to 1 all best histograms have `1 + fixedCounts X`
bins. -/
theorem mMin_eq (hm : StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1)) :
    mMin f X = 1 + fixedCounts X := by
  obtain ⟨s₀, h0⟩ := exists_optimal hf hn fun i => (hX i).1
  obtain ⟨s, hs, hb⟩ := h0.exists_mMin
  refine le_antisymm (hb ▸ bins_le_fixed hn hf hX hε hs) (hb ▸ fixed_le_bins hn hs.1 fun i hi => ?_)
  by_contra hc
  obtain ⟨u, p, q, v, rfl, h1, h2, h3⟩ := exists_meeting hn hf hX hε hs hi hc
  have hpq : p.1 < q.1 := by
    have hc := hs.1.chain
    rw [List.isChain_append] at hc
    exact (List.isChain_cons_cons.1 hc.2.1).1.1
  obtain ⟨m1, m2, -⟩ := meet_spec hn hpq h1 h2
  exact mean_ne hf hm (hs.1.knot_bounds (z := p) (by simp)).1 m1 m2
    (hs.1.knot_bounds (z := q) (by simp)).2 (hs.balance hn hf h1 h2 h3)

end close

/-! ## The two densities -/

theorem isDensity_tilt {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : IsDensity (tilt κ) where
  meas := Measurable.indicator (by fun_prop) measurableSet_Icc
  nonneg x := indicator_nonneg (fun x hx => by nlinarith [hx.1, hx.2]) x
  outside x hx := indicator_of_notMem hx _
  integrable := (integrable_indicator_iff measurableSet_Icc).2
    (Continuous.integrableOn_Icc (by fun_prop))
  total := by
    have : ∫ x in (0 : ℝ)..1, tilt κ x = ∫ x in (0 : ℝ)..1, (1 + κ * (2 * x - 1)) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; exact indicator_of_mem hx _
    rw [this, intervalIntegral.integral_add (by simp)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
      intervalIntegral.integral_const_mul, integral_id]
    norm_num

theorem flat_eq : flat = tilt 0 := by simp [flat, tilt]

theorem tilt_close {κ : ℝ} (h0 : 0 ≤ κ) : ∀ x ∈ Icc (0 : ℝ) 1, |tilt κ x - 1| ≤ κ := by
  intro x hx
  rw [tilt, indicator_of_mem hx, abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

theorem tilt_strictMono {κ : ℝ} (h0 : 0 < κ) : StrictMonoOn (tilt κ) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [tilt, indicator_of_mem hx, indicator_of_mem hy]
  nlinarith

/-! ## Main theorems -/

/-- **The greatest number of bins is stable.** For almost every sample there is `ε > 0` such that
for every density within `ε` of the uniform density the best histogram with the most bins has
`1 + fixedCounts X` of them. If the density is strictly monotone, every best histogram has this
number of bins. -/
theorem ae_near_uniform (hn : 0 < n) : ∀ᵐ X ∂(unif n), ∃ ε > 0, ∀ f, IsDensity f →
    (∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ ε) → mMax f X = 1 + fixedCounts X ∧
      (StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1) → mMin f X = 1 + fixedCounts X) := by
  filter_upwards [ae_clear hn] with X ⟨ε, h0, hX⟩
  exact ⟨ε, h0, fun f hf hε => ⟨mMax_eq hn hf hX hε, mMin_eq hn hf hX hε⟩⟩

/-- For the uniform density one bin is best, and so are `1 + fixedCounts X` bins. -/
theorem uniform_ambiguous (hn : 0 < n) :
    ∀ᵐ X ∂(unif n), mMin flat X = 1 ∧ mMax flat X = 1 + fixedCounts X := by
  filter_upwards [ae_clear hn] with X ⟨ε, h0, hX⟩
  have hf : IsDensity flat := flat_eq ▸ isDensity_tilt le_rfl zero_le_one
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, |flat x - 1| ≤ 0 := flat_eq ▸ tilt_close le_rfl
  have hI : ∀ i, X i ∈ Icc (0 : ℝ) 1 := fun i => (hX i).1
  refine ⟨le_antisymm ?_ ?_, mMax_eq hn hf hX fun x hx => (h1 x hx).trans h0.le⟩
  · have h2 : IsOptimal flat X [(0, 0), (1, n)] := by
      refine ⟨isPartition_single hI, fun s hs => ?_⟩
      rw [(isPartition_single hI).loss_eq hn hf, hs.loss_eq hn hf, excess_single hn]
      obtain ⟨t, rfl, hc, hl⟩ := hs.shape
      have h3 := excess_ge (n := n) hf h1 t _ hc le_rfl (by rw [hl])
      have h4 := energy_nonneg (n := n) t _ hc
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        sub_zero] at h3
      linarith
    have := h2.mMin_le
    simpa [bins, hn] using this
  · obtain ⟨s₀, h2⟩ := exists_optimal hf hn hI
    obtain ⟨s, hs, hb⟩ := h2.exists_mMin
    obtain ⟨t, rfl, hc, hl⟩ := hs.1.shape
    have h3 := bins_succ _ _ hc
    have h4 : ({0, n} : Finset ℕ) ⊆ counts ((0, 0) :: t) := by
      refine Finset.insert_subset (mem_counts.2 ⟨(0, 0), by simp, rfl⟩)
        (Finset.singleton_subset_iff.2 (mem_counts.2 ⟨(1, n), ?_, rfl⟩))
      rw [← hl]; exact List.getLast_mem _
    have h5 := Finset.card_le_card h4
    rw [Finset.card_pair hn.ne] at h5
    omega

/-- **An arbitrarily small tilt removes the ambiguity.** Tilt the uniform density to
`1 + κ (2x - 1)`. For almost every sample and all small `κ > 0`, all best histograms have the same
number of bins: `1 + fixedCounts X`, the greatest number for the uniform density. -/
theorem tilt_unambiguous (hn : 0 < n) :
    ∀ᵐ X ∂(unif n), ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      mMin (tilt κ) X = 1 + fixedCounts X ∧ mMax (tilt κ) X = 1 + fixedCounts X := by
  filter_upwards [ae_near_uniform hn] with X ⟨ε, h0, hX⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min h0 one_pos)] with κ hκ
  have h1 : κ ≤ ε := hκ.2.le.trans (min_le_left _ _)
  have h2 : κ ≤ 1 := hκ.2.le.trans (min_le_right _ _)
  have := hX _ (isDensity_tilt hκ.1.le h2) fun x hx => (tilt_close hκ.1.le x hx).trans h1
  exact ⟨this.2 (Or.inl (tilt_strictMono hκ.1)), this.1⟩

end FreeCuts
