module

public import Count.Energy
public import Count.Tube

/-!
# Active time cells at one depth

The support of the rule difference controls the variance directly. To count
cells, enlarge the same tube by the oscillations of the process and the
unit-energy curve. All comparisons are deterministic on the observed path.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount

def timeTubeSet (Z u : ℝ → ℝ) (r : ℝ) : Set ℝ :=
  Ioc (0 : ℝ) 1 ∩ {x | |Z x - u x| ≤ r}

/-- A deterministic bound on the time component at every radius ≥ a. -/
def TimeTube (Z u : ℝ → ℝ) (a Q : ℝ) : Prop :=
  ∀ r ≥ a, volume.real (timeTubeSet Z u r) ≤ Q * r

/-- Support along one path, with no predictability assumption on H. -/
def SupportedDiff (Z u : ℝ → ℝ) (a B : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, |H x| ≤ 1 ∧ (H x ≠ 0 → |Z x - u x| ≤ B * a)

variable {Z u H : ℝ → ℝ} {a B Q r w D y : ℝ}

lemma timeTubeSet_finite (Z u : ℝ → ℝ) (r : ℝ) : volume (timeTubeSet Z u r) < ⊤ :=
  lt_of_le_of_lt (measure_mono (show timeTubeSet Z u r ⊆ Ioc 0 1 from inter_subset_left))
    (by finiteness)

lemma timeTubeSet_mono {p : ℝ} (h : r ≤ p) :
    volume.real (timeTubeSet Z u r) ≤ volume.real (timeTubeSet Z u p) :=
  measureReal_mono (fun _ hx => ⟨hx.1, le_trans hx.2 h⟩) (timeTubeSet_finite _ _ _).ne

/-- Round a radius upwards to the next tested dyadic radius. Above one use
the full length of the time window. -/
theorem TimeTube.of_dyadic {J : ℕ} (hQ : 1 ≤ Q) (ha : (1/2:ℝ)^J ≤ a)
    (ht : ∀ j ≤ J, volume.real (timeTubeSet Z u ((1/2:ℝ)^j)) ≤ Q * (1/2:ℝ)^j) :
    TimeTube Z u a (2 * Q) := by
  intro r hr
  have hr' := ha.trans hr
  clear ha hr
  have hpos : 0 ≤ Q := zero_le_one.trans hQ
  induction J with
  | zero =>
    rw [pow_zero] at hr'
    have H := measureReal_mono (μ := volume)
      (show timeTubeSet Z u r ⊆ Ioc 0 1 from inter_subset_left)
    rw [volume_real_Ioc, sub_zero, max_eq_left zero_le_one] at H
    exact H.trans (one_le_mul_of_one_le_of_one_le (by linarith) hr')
  | succ J ih =>
    by_cases h : (1/2:ℝ)^J ≤ r
    · exact ih (fun j hj => ht j (by omega)) h
    · rw [pow_succ] at hr'
      have hp : (1/2:ℝ)^J ≤ 2 * r := by linarith
      refine (timeTubeSet_mono (le_of_not_ge h)).trans ((ht J (by omega)).trans ?_)
      exact (mul_le_mul_of_nonneg_left hp hpos).trans_eq (by ring)

/-- Enlarging the constant additionally covers finer scales by using the
smallest already controlled radius. -/
theorem TimeTube.finer {c p : ℝ} (ht : TimeTube Z u p Q)
    (ha : 0 ≤ a) (hc : 1 ≤ c) (hp : p ≤ c * a) : TimeTube Z u a (c * Q) := by
  intro r hr
  have h := le_mul_of_one_le_left (ha.trans hr) hc
  have hr' := hp.trans (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hc))
  exact (timeTubeSet_mono h).trans ((ht _ hr').trans_eq (by ring))

/-- The variance uses the narrow tube itself, even if the deterministic
list retains much larger cells. -/
theorem TimeTube.variance (ht : TimeTube Z u a Q) (ha : 0 ≤ a) (hB : 1 ≤ B)
    (hH : SupportedDiff Z u a B H) :
    (∫ x in (0:ℝ)..1, H x ^ 2) ≤ Q * (B * a) := by
  have hs : timeTubeSet Z u (B*a) ⊆ Ioc (0:ℝ) 1 := inter_subset_left
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hs (by
      intro x hx
      have z : H x = 0 := by
        by_contra hn
        exact hx.2 ⟨hx.1, (hH x (Ioc_subset_Icc_self hx.1)).2 hn⟩
      rw [z, zero_pow (by decide : 2 ≠ 0)])]
  have h (x) (hx : x ∈ timeTubeSet Z u (B * a)) : ‖H x ^ 2‖ ≤ 1 := by
    rw [norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hH x (Ioc_subset_Icc_self hx.1)).1
  have h' := norm_setIntegral_le_of_norm_le_const (timeTubeSet_finite Z u (B*a)) h
  rw [norm_eq_abs, one_mul] at h'
  exact (le_abs_self _).trans (h'.trans (ht _ (le_mul_of_one_le_left ha hB)))

/-- The narrow tube at a witness can be enlarged by the oscillation of the
count process and the square-root modulus of the comparison curve. -/
theorem SupportedDiff.cell {s t d : ℝ} (hH : SupportedDiff Z u a B H)
    (hu : HasEnergyOn u 0 1 1) (hs : 0 ≤ s) (ht : t ≤ 1) (hw : t - s ≤ w)
    (hZ : ∀ x ∈ Icc s t, ∀ z ∈ Icc s t, |Z z - Z x| ≤ d)
    (hit : ∃ x ∈ Icc s t, H x ≠ 0) :
    ∀ z ∈ Icc s t, |Z z - u z| ≤ B*a + d + √w := by
  obtain ⟨x, hx, hne⟩ := hit
  intro z hz
  have sub : Icc s t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs ht
  have hdelta : |x - z| ≤ w := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
  have hosc : |u x - u z| ≤ √w := by
    apply Real.le_sqrt_of_sq_le
    exact (hu.oscillation_sq (sub hz) (sub hx)).trans (by simpa)
  linarith only [(hH x (sub hx)).2 hne, hZ x hx z hz, hosc,
    abs_sub_le (Z z) (Z x) (u z), abs_sub_le (Z x) (u x) (u z)]

variable {ι : Type} [Fintype ι] {s t : ι → ℝ}

/-- Time spent in a tube bounds the sum of the widths of any disjoint
subfamily inside it, including intervals chosen after seeing the path. -/
theorem TimeTube.charge (ht : TimeTube Z u a Q) (hr : a ≤ r)
    (h : DisjointIntervals 0 1 s t)
    (hin : ∀ i, ∀ z ∈ Icc (s i) (t i), |Z z - u z| ≤ r) :
    ∑ i, (t i - s i) ≤ Q * r := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι))
      (fun i => Ioc (s i) (t i)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases h.sep hij with h | h
    · exact (not_lt_of_ge (hi.2.trans h)) hj.1
    · exact (not_lt_of_ge (hj.2.trans h)) hi.1
  have hsub : (⋃ i ∈ Finset.univ, Ioc (s i) (t i)) ⊆ timeTubeSet Z u r := by
    refine iUnion₂_subset fun i _ z hz => ?_
    exact ⟨Ioc_subset_Ioc (h.left i) (h.right i) hz, hin i z (Ioc_subset_Icc_self hz)⟩
  have hmass := measureReal_mono hsub (timeTubeSet_finite _ _ _).ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_Ioc)] at hmass
  exact le_trans (Finset.sum_le_sum fun i _ => by
    rw [volume_real_Ioc]; exact le_max_left _ _) (hmass.trans (ht r hr))

/-- Simultaneous active-cell estimate at a single width and approximation
level j. The count applies only to intervals on which H has a witness. -/
theorem TimeTube.active_count {j : ℕ}
    (ht : TimeTube Z u a Q) (hH : SupportedDiff Z u a B H) (hu : HasEnergyOn u 0 1 1)
    (ha : 0 ≤ a) (hB : 1 ≤ B) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hy : 1 ≤ y)
    (hw : 0 < w) (hsize : a ^ 2 / 32 ≤ w)
    (h : DisjointIntervals 0 1 s t) (hwidth : ∀ i, t i - s i = w)
    (hZ : ∀ i, ∀ x ∈ Icc (s i) (t i), ∀ z ∈ Icc (s i) (t i),
      |Z z - Z x| ≤ D*y*((j:ℝ)+1)*√w)
    (hit : ∀ i, ∃ x ∈ Icc (s i) (t i), H x ≠ 0) :
    (Fintype.card ι : ℝ) ≤ (6*B+1+D)*Q*y*((j:ℝ)+1)/√w := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hsmall : a ≤ 6 * √w := by
    have hsq : a ^ 2 ≤ (6 * √w) ^ 2 := by
      rw [mul_pow, sq_sqrt hw.le]
      linarith
    nlinarith [sqrt_nonneg w]
  have hmass := ht.charge (r := B*a + D*y*((j:ℝ)+1)*√w + √w)
    ((le_mul_of_one_le_left ha hB).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))) h
    (fun i => hH.cell hu (h.left i) (h.right i) (hwidth i).le (hZ i) (hit i))
  simp_rw [hwidth, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmass
  have hj : 1 ≤ y*((j:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le hy (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hh : B*a + D*y*((j:ℝ)+1)*√w + √w ≤ (6*B+1+D)*y*((j:ℝ)+1)*√w := by
    linarith only [mul_le_mul_of_nonneg_left hsmall hB0.le,
      le_mul_of_one_le_right (show 0 ≤ (6*B+1)*√w by positivity) hj]
  have hs := Real.sqrt_pos.mpr hw
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc, Real.mul_self_sqrt hw.le]
  exact hmass.trans ((mul_le_mul_of_nonneg_left hh hQ).trans_eq (by ring))

/-- Tests with values in [0,1] agreeing with the sign rule off a band. -/
def RuleBand (g : ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ (∀ x, r < |x| → g x = if 0 < x then 1 else 0)

theorem RuleBand.smooth {ε : ℝ} (he : 0 < ε) (ha : ε ≤ a) :
    RuleBand (Tube.test a ε) (5 * a) :=
  ⟨Tube.test_mem he ha, fun _ h => Tube.test_outside he ha h.le⟩

theorem RuleBand.sign : RuleBand (fun x => if 0 < x then 1 else 0) 0 := by
  constructor
  · intro x
    dsimp only
    split <;> simp
  · exact fun _ _ => rfl

theorem RuleBand.at_distance {g : ℝ → ℝ} {z p v b : ℝ} (hg : RuleBand g r)
    (hr : 0 ≤ r) (hv : |v - p| ≤ b) (hd : r + b < |z - p|) :
    g (z - v) = if 0 < z - p then 1 else 0 := by
  have hs : r < |z - v| := by linarith only [abs_sub_le z v p, hv, hd]
  rw [hg.2 _ hs]
  rw [abs_sub_le_iff] at hv
  split_ifs with h h' h'
  · rfl
  · rw [abs_of_nonpos (le_of_not_gt h')] at hd
    linarith [hv.2]
  · rw [abs_of_pos h'] at hd
    linarith [hv.1]
  · rfl

/-- Two consecutive quantized approximations need only attain accuracy
a and 2a. They need not have been chosen independently of the path. -/
theorem SupportedDiff.of_rules {L : ℝ} {v v' g g' : ℝ → ℝ}
    (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hg : RuleBand g (L*a)) (hg' : RuleBand g' (L*(2*a)))
    (hv : ∀ x ∈ Icc (0:ℝ) 1, |v x - u x| ≤ a)
    (hv' : ∀ x ∈ Icc (0:ℝ) 1, |v' x - u x| ≤ 2*a) :
    SupportedDiff Z u a (2*(L+1)) (fun x => g (Z x - v x) - g' (Z x - v' x)) := by
  intro x hx
  constructor
  · obtain ⟨h₁, h₂⟩ := hg.1 (Z x - v x)
    obtain ⟨h₃, h₄⟩ := hg'.1 (Z x - v' x)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · intro h
    by_contra! hd
    dsimp only at h
    rw [hg.at_distance (by positivity) (hv x hx) (z := Z x) (by nlinarith),
        hg'.at_distance (by positivity) (hv' x hx) (z := Z x) (by linarith),
        sub_self] at h
    exact h rfl

theorem RuleBand.mono {g : ℝ → ℝ} {p : ℝ} (hg : RuleBand g r) (hr : r ≤ p) :
    RuleBand g p :=
  ⟨hg.1, fun x h => hg.2 x (hr.trans_lt h)⟩

/-- A displaced sign test, also valid for negative shifts. -/
theorem RuleBand.shifted (b : ℝ) : RuleBand (fun x => if b < x then 1 else 0) |b| := by
  constructor
  · intro x
    dsimp only
    split <;> simp
  · intro x hx
    dsimp only
    rcases lt_abs.mp hx with h | h
    · rw [ite_eq_left ((le_abs_self b).trans_lt h), ite_eq_left ((abs_nonneg b).trans_lt h)]
    · have hx' : x ≤ b := by linarith [neg_le_abs b]
      have hx0 : x ≤ 0 := by linarith [abs_nonneg b]
      rw [ite_eq_right (not_lt.mpr hx'), ite_eq_right (not_lt.mpr hx0)]


end OracleCount
