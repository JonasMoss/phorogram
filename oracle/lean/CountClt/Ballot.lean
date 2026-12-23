module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # The ballot lemmas for uniform points

Take k uniform points on a circle of length one and a rate κ. For every configuration, the starting
points from which the count stays below the line of slope κ have measure at least 1 - k/κ. And at
least k - κ of the points are such that the count from there stays above this line. The law of the
points does not change under rotations. So both statements give bounds for a probability, also on
an event that the rotations preserve. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- k uniform points on [0,1). -/
abbrev points (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ => volume.restrict (Ico (0:ℝ) 1)

/-- All arcs [u,v) have a count error of at most r, for the rate κ. -/
def Calm (k : ℕ) (κ r : ℝ) (x : Fin k → ℝ) : Prop :=
  ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → |(Nat.card {i // x i ∈ Ico u v} : ℝ) - κ*(v-u)| ≤ r

/-- The number of points before t, on two turns. -/
def before {k : ℕ} (x : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ((if x i < t then (1:ℝ) else 0) + if x i + 1 < t then 1 else 0)

/-- The number of points up to t, on two turns. -/
def upto {k : ℕ} (x : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ((if x i ≤ t then (1:ℝ) else 0) + if x i + 1 ≤ t then 1 else 0)

variable {k : ℕ} {κ r : ℝ} {x : Fin k → ℝ}

open scoped Classical in
theorem card_eq (p : Fin k → Prop) : (Nat.card {i // p i} : ℝ) = ∑ i, if p i then (1:ℝ) else 0 := by
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem fract_turn {a θ : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hθ : θ ∈ Ico (0:ℝ) 1) :
    Int.fract (a - θ) = if θ ≤ a then a - θ else a - θ + 1 := by
  split_ifs with h
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [ha.2, hθ.1]⟩
  · rw [← Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨by linarith [ha.1, hθ.2], by linarith⟩

theorem arc_count (hx : ∀ i, x i ∈ Ico (0:ℝ) 1) {θ u v : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) :
    (Nat.card {i // Int.fract (x i - θ) ∈ Ico u v} : ℝ) =
      before x (θ+v) - before x (θ+u) := by
  classical
  rw [card_eq, before, before, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h0, h1⟩ := hx i
  obtain ⟨h2, h3⟩ := hθ
  rw [fract_turn (hx i) ⟨h2, h3⟩, mem_Ico]
  split_ifs <;> first | (norm_num; done) | (exfalso; grind)

theorem before_mono (x : Fin k → ℝ) : Monotone (before x) := fun s t h =>
  Finset.sum_le_sum fun i _ => by
    split_ifs <;> first | (norm_num; done) | (exfalso; linarith)

theorem before_le_upto (x : Fin k → ℝ) (t : ℝ) : before x t ≤ upto x t :=
  Finset.sum_le_sum fun i _ => by
    split_ifs <;> first | (norm_num; done) | (exfalso; linarith)

theorem upto_nonneg (x : Fin k → ℝ) (t : ℝ) : 0 ≤ upto x t :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem before_le (x : Fin k → ℝ) (t : ℝ) : before x t ≤ 2*k :=
  (Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun i _ => by split_ifs <;> norm_num).trans_eq
    (by simp [mul_comm])

theorem before_turn (hx : ∀ i, x i ∈ Ico (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    before x (t+1) = before x t + k := by
  have h : (k:ℝ) = ∑ i : Fin k, (1:ℝ) := by simp
  rw [h, before, before, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h0, h1⟩ := hx i
  obtain ⟨h2, h3⟩ := ht
  split_ifs <;> first | (norm_num; done) | (exfalso; linarith)

theorem upto_turn (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    upto x (t+1) = upto x t + k := by
  have h : (k:ℝ) = ∑ i : Fin k, (1:ℝ) := by simp
  rw [h, upto, upto, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h0, h1⟩ := hx i
  obtain ⟨h2, h3⟩ := ht
  split_ifs <;> first | (norm_num; done) | (exfalso; linarith)

/-- A rotation costs a factor three. -/
theorem Calm.turn (h : Calm k κ r x) (hx : ∀ i, x i ∈ Ico (0:ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ Ico (0:ℝ) 1) : Calm k κ (3*r) fun i => Int.fract (x i - θ) := by
  have h0 : 0 ≤ r := (abs_nonneg _).trans (h 0 0 le_rfl le_rfl zero_le_one)
  have h1 (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      |before x b - before x a - κ*(b-a)| ≤ r := by
    have := h a b ha hab hb
    have e := arc_count hx (θ := 0) ⟨le_rfl, one_pos⟩ ha hab hb
    have e' : (Nat.card {i // Int.fract (x i - 0) ∈ Ico a b}) = Nat.card {i // x i ∈ Ico a b} := by
      simp only [sub_zero, fun i => Int.fract_eq_self.mpr (hx i)]
    rw [e', zero_add, zero_add] at e
    rwa [e] at this
  intro u v hu huv hv
  rw [arc_count hx hθ hu huv hv]
  obtain ⟨h2, h3⟩ := hθ
  rcases le_total (θ+v) 1 with hv1 | hv1
  · have := h1 (θ+u) (θ+v) (by linarith) (by linarith) hv1
    rw [show κ*(v-u) = κ*(θ+v-(θ+u)) by ring]; linarith
  have e1 := before_turn hx (t := θ+v-1) ⟨by linarith, by linarith⟩
  rw [sub_add_cancel] at e1
  have e0 := before_turn hx (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [zero_add] at e0
  rcases le_total (θ+u) 1 with hu1 | hu1
  · have a1 := abs_le.mp (h1 (θ+u) 1 (by linarith) hu1 le_rfl)
    have a2 := abs_le.mp (h1 0 (θ+v-1) le_rfl (by linarith) (by linarith))
    rw [e1, abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  · have e2 := before_turn hx (t := θ+u-1) ⟨by linarith, by linarith⟩
    rw [sub_add_cancel] at e2
    have a1 := abs_le.mp (h1 (θ+u-1) (θ+v-1) (by linarith) (by linarith) (by linarith))
    rw [e1, e2, abs_le]
    constructor <;> nlinarith [a1.1, a1.2]

/-! ### One-sided limits of the counts -/

private theorem count_congr {F : Filter ℝ} {f g : (Fin k → ℝ) → ℝ → ℝ} {s : ℝ}
    {p q : ℝ → ℝ → Prop} (hp : ∀ c, ∀ᶠ t in F, (p c t ↔ q c s))
    (hf : ∀ t, (∀ i, (p (x i) t ↔ q (x i) s) ∧ (p (x i + 1) t ↔ q (x i + 1) s)) → f x t = g x s) :
    ∀ᶠ t in F, f x t = g x s := by
  filter_upwards [eventually_all.mpr fun i => (hp (x i)).and (hp (x i + 1))] with t ht
  exact hf t ht

theorem before_left (x : Fin k → ℝ) (s : ℝ) : ∀ᶠ t in 𝓝[≤] s, before x t = before x s := by
  refine count_congr (p := (· < ·)) (q := (· < ·)) (fun c => ?_)
    fun t h => by simp only [before, fun i => (h i).1, fun i => (h i).2]
  rcases lt_or_ge c s with h | h
  · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h)] with t ht
    exact iff_of_true ht h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_false (not_lt.mpr (le_trans ht h)) (not_lt.mpr h)

theorem before_right (x : Fin k → ℝ) (s : ℝ) : ∀ᶠ t in 𝓝[>] s, before x t = upto x s := by
  refine count_congr (p := (· < ·)) (q := (· ≤ ·)) (fun c => ?_)
    fun t h => by simp only [before, upto, fun i => (h i).1, fun i => (h i).2]
  rcases le_or_gt c s with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_true (lt_of_le_of_lt h ht) h
  · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h)] with t ht
    exact iff_of_false (not_lt.mpr ht.le) (not_le.mpr h)

theorem upto_left (x : Fin k → ℝ) (s : ℝ) : ∀ᶠ t in 𝓝[<] s, upto x t = before x s := by
  refine count_congr (p := (· ≤ ·)) (q := (· < ·)) (fun c => ?_)
    fun t h => by simp only [before, upto, fun i => (h i).1, fun i => (h i).2]
  rcases lt_or_ge c s with h | h
  · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h)] with t ht
    exact iff_of_true ht.le h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_false (not_le.mpr (lt_of_lt_of_le ht h)) (not_lt.mpr h)

theorem upto_right (x : Fin k → ℝ) (s : ℝ) : ∀ᶠ t in 𝓝[>] s, upto x t = upto x s := by
  refine count_congr (p := (· ≤ ·)) (q := (· ≤ ·)) (fun c => ?_)
    fun t h => by simp only [upto, fun i => (h i).1, fun i => (h i).2]
  rcases le_or_gt c s with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_true (h.trans (le_of_lt ht)) h
  · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h)] with t ht
    exact iff_of_false (not_le.mpr ht) (not_le.mpr h)

/-! ### Good starting points -/

/-- From θ the count stays below the line of slope κ, for one turn. -/
def LowFrom (κ : ℝ) (x : Fin k → ℝ) (θ : ℝ) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, before x (θ+u) - before x θ ≤ κ*u

/-- Each level between two turns has a last passage, and this is a good starting point. -/
theorem low_level (hx : ∀ i, x i ∈ Ico (0:ℝ) 1) {m y : ℝ}
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m ≤ κ*t - before x t) (hy : ∃ t ∈ Icc (0:ℝ) 1, κ*t - before x t < y)
    (hy' : y < m + (κ-k)) : ∃ θ ∈ Ico (0:ℝ) 1, LowFrom κ x θ ∧ κ*θ - before x θ = y := by
  let S : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ κ*t - before x t ≤ y}
  have hS : S.Nonempty := hy.imp fun t h => ⟨h.1, h.2.le⟩
  have hSb : BddAbove S := ⟨1, fun t h => h.1.2⟩
  let s := sSup S
  have hs0 : 0 ≤ s := by obtain ⟨t, ht⟩ := hS; exact ht.1.1.trans (le_csSup hSb ht)
  have hs1 : s ≤ 1 := csSup_le hS fun t h => h.1.2
  have after (t : ℝ) (h : s < t) (h2 : t ≤ 2) : y < κ*t - before x t := by
    rcases le_or_gt t 1 with h1 | h1
    · by_contra hc
      exact absurd (le_csSup hSb ⟨⟨hs0.trans h.le, h1⟩, not_lt.mp hc⟩) (not_le.mpr h)
    · have h3 : t - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have e := before_turn hx h3
      rw [sub_add_cancel] at e
      linarith [hm _ h3]
  have hc : Continuous fun t : ℝ => κ*t := by fun_prop
  have hle : κ*s - before x s ≤ y := by
    by_contra h
    have h1 : ∀ᶠ t in 𝓝[≤] s, y < κ*t - before x t := by
      have h2 : ∀ᶠ t in 𝓝 s, y + before x s < κ*t :=
        hc.continuousAt.eventually (lt_mem_nhds (by linarith))
      filter_upwards [before_left x s, nhdsWithin_le_nhds h2] with t e h3
      rw [e]; linarith
    obtain ⟨l, hl, h3⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp h1
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hS hl
    exact absurd (h3 ⟨hlt, le_csSup hSb ht⟩) (not_lt.mpr ht.2)
  have hs1' : s < 1 := by
    refine lt_of_le_of_ne hs1 fun e => ?_
    have e0 := before_turn hx (t := 0) ⟨le_rfl, zero_le_one⟩
    have h0 := hm 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_add] at e0
    rw [e, e0] at hle
    linarith
  have hge : y ≤ κ*s - before x s := by
    have h1 : Tendsto (fun t => κ*t - upto x s) (𝓝[>] s) (𝓝 (κ*s - upto x s)) :=
      ((hc.tendsto s).mono_left nhdsWithin_le_nhds).sub_const _
    have h2 : ∀ᶠ t in 𝓝[>] s, y ≤ κ*t - upto x s := by
      filter_upwards [before_right x s, Ioc_mem_nhdsGT (show s < 2 by linarith)] with t e ht
      rw [← e]; exact (after t ht.1 ht.2).le
    linarith [ge_of_tendsto h1 h2, before_le_upto x s]
  refine ⟨s, ⟨hs0, hs1'⟩, fun u hu => ?_, le_antisymm hle hge⟩
  rcases hu.1.eq_or_lt with h | h
  · simp [← h]
  · linarith [after (s+u) (by linarith) (by linarith [hu.2])]

/-- **Good starting points for the lower side.** This holds for every configuration. -/
theorem low_volume (hx : ∀ i, x i ∈ Ico (0:ℝ) 1) (hκ : 0 < κ) (hk : k < κ) :
    ENNReal.ofReal (1 - k/κ) ≤ volume {θ | θ ∈ Ico (0:ℝ) 1 ∧ LowFrom κ x θ} := by
  set G := {θ | θ ∈ Ico (0:ℝ) 1 ∧ LowFrom κ x θ} with hG
  let D (t : ℝ) := κ*t - before x t
  have hlip : LipschitzOnWith κ.toNNReal D G := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    have key (a : ℝ) (ha : a ∈ G) (b : ℝ) (hb : b ∈ G) (hab : a ≤ b) : |D a - D b| ≤ κ*(b-a) := by
      have h1 := ha.2 (b-a) ⟨by linarith, by linarith [ha.1.1, hb.1.2]⟩
      rw [add_sub_cancel] at h1
      have h2 := before_mono x hab
      rw [abs_le]; constructor <;> simp only [D] <;> linarith
    intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hκ.le]
    rcases le_total a b with h | h
    · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]; exact key a ha b hb h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact key b hb a ha h
  have hne : (D '' Icc 0 1).Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbd : BddBelow (D '' Icc 0 1) := by
    refine ⟨-(2*k), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have := before_le x t
    have := mul_nonneg hκ.le ht.1
    simp only [D]; linarith
  set m := sInf (D '' Icc 0 1)
  have hsub : Ioo m (m+(κ-k)) ⊆ D '' G := by
    intro y hy
    obtain ⟨_, ⟨t, ht, rfl⟩, hty⟩ := exists_lt_of_csInf_lt hne hy.1
    obtain ⟨θ, h1, h2, h3⟩ := low_level hx (m := m) (y := y)
      (fun t ht => csInf_le hbd ⟨t, ht, rfl⟩) ⟨t, ht, hty⟩ hy.2
    exact ⟨θ, ⟨h1, h2⟩, h3⟩
  have h1 := hlip.hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at h1
  have h2 := (measure_mono hsub).trans h1
  rw [Real.volume_Ioo, add_sub_cancel_left] at h2
  have h3 : ENNReal.ofReal (1 - k/κ) * ENNReal.ofReal κ = ENNReal.ofReal (κ-k) := by
    rw [← ENNReal.ofReal_mul (by rw [sub_nonneg, div_le_one hκ]; exact hk.le)]
    congr 1; field_simp
  rw [← h3, mul_comm] at h2
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hκ).ne' ENNReal.ofReal_ne_top).mp h2

/-- From θ the count, with the point at θ, stays above the line of slope κ, for one turn. -/
def HighFrom (κ : ℝ) (x : Fin k → ℝ) (θ : ℝ) : Prop :=
  ∀ u ∈ Ico (0:ℝ) 1, κ*u ≤ upto x (θ+u) - before x θ

theorem high_level (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) (hκ : 0 < κ) {m y : ℝ}
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m ≤ upto x t - κ*t) (hy : ∃ t ∈ Icc (0:ℝ) 1, upto x t - κ*t < y)
    (hy' : y < m + (k-κ)) : ∃ i, HighFrom κ x (x i) ∧
      y ∈ Icc (before x (x i) - κ * x i) (upto x (x i) - κ * x i) := by
  have hx' (i) : x i ∈ Ico (0:ℝ) 1 := ⟨(hx i).1.le, (hx i).2⟩
  let S : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ upto x t - κ*t ≤ y}
  have hS : S.Nonempty := hy.imp fun t h => ⟨h.1, h.2.le⟩
  have hSb : BddAbove S := ⟨1, fun t h => h.1.2⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sSup S := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by obtain ⟨t, ht⟩ := hS; exact ht.1.1.trans (hs ▸ le_csSup hSb ht)
  have hs1 : s ≤ 1 := hs ▸ csSup_le hS fun t h => h.1.2
  have after (t : ℝ) (h : s < t) (h2 : t ≤ 2) : y < upto x t - κ*t := by
    rcases le_or_gt t 1 with h1 | h1
    · by_contra hc
      exact absurd (le_csSup hSb ⟨⟨hs0.trans h.le, h1⟩, not_lt.mp hc⟩) (not_le.mpr (hs ▸ h))
    · have h3 : t - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have e := upto_turn hx h3
      rw [sub_add_cancel] at e
      linarith [hm _ h3]
  have hc : Continuous fun t : ℝ => κ*t := by fun_prop
  have hle : before x s - κ*s ≤ y := by
    by_cases hsS : s ∈ S
    · linarith [hsS.2, before_le_upto x s]
    by_contra h
    have h1 : ∀ᶠ t in 𝓝[<] s, y < upto x t - κ*t := by
      have h2 : ∀ᶠ t in 𝓝 s, κ*t < before x s - y :=
        hc.continuousAt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [upto_left x s, nhdsWithin_le_nhds h2] with t e h3
      rw [e]; linarith
    obtain ⟨l, hl, h3⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h1
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hS (hs ▸ hl)
    have hts : t < s := lt_of_le_of_ne (hs ▸ le_csSup hSb ht) fun e => hsS (e ▸ ht)
    exact absurd (h3 ⟨hlt, hts⟩) (not_lt.mpr ht.2)
  have hs1' : s < 1 := by
    refine lt_of_le_of_ne hs1 fun e => ?_
    have e0 := before_turn hx' (t := 0) ⟨le_rfl, zero_le_one⟩
    have e1 : before x 0 = upto x 0 := Finset.sum_congr rfl fun i _ => by
      have := (hx i).1
      split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
    have h0 := hm 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_add] at e0
    rw [e, e0] at hle
    linarith
  have hge : y ≤ upto x s - κ*s := by
    have h1 : Tendsto (fun t => upto x s - κ*t) (𝓝[>] s) (𝓝 (upto x s - κ*s)) :=
      ((hc.tendsto s).mono_left nhdsWithin_le_nhds).const_sub _
    refine ge_of_tendsto h1 ?_
    filter_upwards [upto_right x s, Ioc_mem_nhdsGT (show s < 2 by linarith)] with t e ht
    rw [← e]; exact (after t ht.1 ht.2).le
  obtain ⟨i, rfl⟩ : ∃ i, x i = s := by
    by_contra! hno
    have e : before x s = upto x s := Finset.sum_congr rfl fun i _ => by
      have h1 := hno i
      have h2 := (hx i).1
      have h3 : (x i < s) ↔ (x i ≤ s) := ⟨le_of_lt, fun h => lt_of_le_of_ne h h1⟩
      simp only [h3]
      split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
    obtain ⟨t, e', ht⟩ := ((upto_right x s).and
      (Ioc_mem_nhdsGT (show s < 2 by linarith))).exists
    have := after t ht.1 ht.2
    rw [e'] at this
    nlinarith [ht.1]
  refine ⟨i, fun u hu => ?_, hle, hge⟩
  rcases hu.1.eq_or_lt with h | h
  · simp [← h, before_le_upto]
  · linarith [after (x i+u) (by linarith) (by linarith [hu.2])]

open scoped Classical in
/-- **Good points for the upper side.** This holds for every configuration. -/
theorem high_card (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) (hκ : 0 < κ) :
    k - κ ≤ (Finset.univ.filter fun i => HighFrom κ x (x i)).card := by
  set G := Finset.univ.filter fun i => HighFrom κ x (x i) with hG
  let D (t : ℝ) := upto x t - κ*t
  have hne : (D '' Icc 0 1).Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbd : BddBelow (D '' Icc 0 1) := by
    refine ⟨-κ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have := upto_nonneg x t
    simp only [D]; nlinarith [ht.2]
  set m := sInf (D '' Icc 0 1)
  have hsub : Ioo m (m+(k-κ)) ⊆ ⋃ c ∈ G.image x, Icc (before x c - κ*c) (upto x c - κ*c) := by
    intro y hy
    obtain ⟨_, ⟨t, ht, rfl⟩, hty⟩ := exists_lt_of_csInf_lt hne hy.1
    obtain ⟨i, h1, h2⟩ := high_level hx hκ (m := m) (y := y)
      (fun t ht => csInf_le hbd ⟨t, ht, rfl⟩) ⟨t, ht, hty⟩ hy.2
    exact mem_biUnion (Finset.mem_image_of_mem x (by simp [hG, h1])) h2
  have h1 := (measure_mono hsub).trans (measure_biUnion_finset_le (μ := volume) _ _)
  have h2 (c) (hc : c ∈ G.image x) : volume (Icc (before x c - κ*c) (upto x c - κ*c)) =
      ((G.filter fun i => x i = c).card : ℝ≥0∞) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    have e : upto x (x j) - before x (x j) = (G.filter fun i => x i = x j).card := by
      have : (G.filter fun i => x i = x j) = Finset.univ.filter fun i => x i = x j := by
        ext i
        simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h; rw [h]; simpa [hG] using hj
      rw [this, upto, before, ← Finset.sum_sub_distrib, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hx i).1
      have := (hx j).2
      split_ifs <;> first | (norm_num; done) | (exfalso; grind)
    rw [Real.volume_Icc, sub_sub_sub_cancel_right, e, ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl h2, Real.volume_Ioo, add_sub_cancel_left, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_image, ← ENNReal.ofReal_natCast] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp h1

/-! ### The law does not change under rotations -/

theorem fract_preserving (θ : ℝ) : MeasurePreserving (fun a : ℝ => Int.fract (a - θ))
    (volume.restrict (Ico (0:ℝ) 1)) (volume.restrict (Ico (0:ℝ) 1)) := by
  have hmk : MeasurePreserving ((↑) : ℝ → AddCircle (1:ℝ)) (volume.restrict (Ico (0:ℝ) 1))
      volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using AddCircle.measurePreserving_mk (1:ℝ) 0
  let q (c : AddCircle (1:ℝ)) : ℝ := AddCircle.equivIco (1:ℝ) 0 c
  have hq : Measurable q :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable
  have hqm (a : ℝ) : q (a : AddCircle (1:ℝ)) = Int.fract a := by
    have h := AddCircle.coe_equivIco_mk_apply (1:ℝ) a
    rw [div_one, mul_one] at h
    exact h
  have hq' : MeasurePreserving q volume (volume.restrict (Ico (0:ℝ) 1)) := by
    refine ⟨hq, ?_⟩
    rw [← hmk.map_eq, Measure.map_map hq hmk.measurable]
    conv_rhs => rw [← Measure.map_id (μ := volume.restrict (Ico (0:ℝ) 1))]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with a ha
    exact (hqm a).trans (Int.fract_eq_self.mpr ha)
  have h := (hq'.comp (measurePreserving_sub_right volume (θ : AddCircle (1:ℝ)))).comp hmk
  have e : (fun a : ℝ => Int.fract (a - θ)) =
      (q ∘ fun c : AddCircle (1:ℝ) => c - (θ : AddCircle (1:ℝ))) ∘ ((↑) : ℝ → AddCircle (1:ℝ)) := by
    funext a
    exact (hqm (a-θ)).symm
  rw [e]; exact h

instance : IsProbabilityMeasure (volume.restrict (Ico (0:ℝ) 1)) := ⟨by simp⟩

theorem points_mem (k : ℕ) : ∀ᵐ x ∂points k, ∀ i, x i ∈ Ioo (0:ℝ) 1 := by
  refine eventually_all.mpr fun i => ?_
  have h : ∀ᵐ a ∂volume.restrict (Ico (0:ℝ) 1), a ∈ Ioo (0:ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]; exact ae_restrict_mem measurableSet_Ioo
  exact (measurePreserving_eval (fun _ : Fin k => volume.restrict (Ico (0:ℝ) 1))
    i).quasiMeasurePreserving.ae h

theorem turn_preserving (k : ℕ) (θ : ℝ) :
    MeasurePreserving (fun (x : Fin k → ℝ) i => Int.fract (x i - θ)) (points k) (points k) :=
  measurePreserving_pi _ _ fun _ => fract_preserving θ

/-- The other points, seen from the point j. -/
theorem others_preserving (k : ℕ) (j : Fin (k+1)) :
    MeasurePreserving (fun (x : Fin (k+1) → ℝ) i => Int.fract (x (j.succAbove i) - x j))
      (points (k+1)) (points k) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ => volume.restrict (Ico (0:ℝ) 1)) j
  have h2 := (MeasurePreserving.id (volume.restrict (Ico (0:ℝ) 1))).skew_product
    (g := fun (a : ℝ) (z : Fin k → ℝ) i => Int.fract (z i - a)) (μc := points k) (μd := points k)
    (Measurable.of_eval fun i =>
      measurable_fract.comp (((measurable_pi_apply i).comp measurable_snd).sub measurable_fst))
    (ae_of_all _ fun a => (turn_preserving k a).map_eq)
  exact measurePreserving_snd.comp (h2.comp h1)

/-! ### The two lemmas -/

/-- **The ballot lemma for the lower side.** -/
theorem ballot_low (k : ℕ) {κ r : ℝ} (hκ : 0 < κ) :
    (1 - k/κ) * (points k).real {x | Calm k κ r x} ≤ (points k).real
      {x | Calm k κ (3*r) x ∧ ∀ u ∈ Icc (0:ℝ) 1, (Nat.card {i // x i < u} : ℝ) ≤ κ*u} := by
  rcases le_or_gt κ k with hk | hk
  · refine (mul_nonpos_of_nonpos_of_nonneg ?_ measureReal_nonneg).trans measureReal_nonneg
    rw [sub_nonpos]; exact (one_le_div hκ).mpr hk
  set A := {x : Fin k → ℝ | Calm k κ r x}
  set B := {x : Fin k → ℝ | Calm k κ (3*r) x ∧
    ∀ u ∈ Icc (0:ℝ) 1, (Nat.card {i // x i < u} : ℝ) ≤ κ*u}
  let B' := toMeasurable (points k) B
  have hB' : MeasurableSet B' := measurableSet_toMeasurable _ _
  let Φ (p : ℝ × (Fin k → ℝ)) : Fin k → ℝ := fun i => Int.fract (p.2 i - p.1)
  have hΦ : Measurable Φ := Measurable.of_eval fun i =>
    measurable_fract.comp (((measurable_pi_apply i).comp measurable_snd).sub measurable_fst)
  let V := volume.restrict (Ico (0:ℝ) 1)
  have h1 : (V.prod (points k)) (Φ ⁻¹' B') = points k B := by
    rw [Measure.prod_apply (hΦ hB')]
    have (θ : ℝ) : points k (Prod.mk θ ⁻¹' (Φ ⁻¹' B')) = points k B :=
      ((turn_preserving k θ).measure_preimage hB'.nullMeasurableSet).trans (measure_toMeasurable _)
    simp only [this, lintegral_const]
    simp [V]
  rw [Measure.prod_apply_symm (hΦ hB')] at h1
  have h2 : points k A ≤ points k {x | ENNReal.ofReal (1 - k/κ) ≤
      V ((fun θ => (θ, x)) ⁻¹' (Φ ⁻¹' B'))} := by
    refine measure_mono_ae ?_
    filter_upwards [points_mem k] with x hx hA
    have hx' (i) : x i ∈ Ico (0:ℝ) 1 := ⟨(hx i).1.le, (hx i).2⟩
    refine (low_volume hx' hκ hk).trans ?_
    rw [Measure.restrict_apply' measurableSet_Ico]
    refine measure_mono fun θ hθ => ⟨subset_toMeasurable _ _ ⟨Calm.turn hA hx' hθ.1, ?_⟩, hθ.1⟩
    intro u hu
    have e := arc_count hx' hθ.1 le_rfl hu.1 hu.2
    simp only [mem_Ico, Int.fract_nonneg, true_and, add_zero] at e
    exact e.trans_le (hθ.2 u hu)
  have h3 := mul_meas_ge_le_lintegral₀ (μ := points k)
    (measurable_measure_prodMk_right (μ := V) (hΦ hB')).aemeasurable (ENNReal.ofReal (1 - k/κ))
  have h4 := (mul_le_mul_right h2 _).trans (h3.trans_eq h1)
  have h5 := ENNReal.toReal_mono (measure_ne_top _ _) h4
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by rw [sub_nonneg, div_le_one hκ]; exact hk.le)] at h5

/-- What a good point sees. -/
theorem others_mem {x : Fin (k+1) → ℝ} (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) (hk : κ < k+1)
    (hA : Calm (k+1) κ r x) {j : Fin (k+1)} (hj : HighFrom κ x (x j)) :
    Calm k κ (3*r+1) (fun i => Int.fract (x (j.succAbove i) - x j)) ∧ ∀ u ∈ Icc (0:ℝ) 1,
      κ*u ≤ 1 + (Nat.card {i // Int.fract (x (j.succAbove i) - x j) ≤ u} : ℝ) := by
  classical
  have hx' (i) : x i ∈ Ico (0:ℝ) 1 := ⟨(hx i).1.le, (hx i).2⟩
  have split (p : ℝ → Prop) : (Nat.card {i // p (Int.fract (x i - x j))} : ℝ) =
      (if p 0 then 1 else 0) + Nat.card {i // p (Int.fract (x (j.succAbove i) - x j))} := by
    rw [card_eq (fun i => p (Int.fract (x i - x j))),
      card_eq (fun i => p (Int.fract (x (j.succAbove i) - x j))), Fin.sum_univ_succAbove _ j]
    simp
  constructor
  · intro u v hu huv hv
    have h1 := abs_le.mp (Calm.turn hA hx' (hx' j) u v hu huv hv)
    rw [split (· ∈ Ico u v)] at h1
    rw [abs_le]
    split_ifs at h1 <;> constructor <;> linarith [h1.1, h1.2]
  · intro u hu
    have h1 := split (· ≤ u)
    rw [ite_eq_left hu.1] at h1
    rw [← h1, card_eq]
    rcases hu.2.eq_or_lt with h | h
    · simp only [h, (Int.fract_lt_one _).le, ite_true]
      simp; linarith
    · refine (hj u ⟨hu.1, h⟩).trans_eq ?_
      rw [upto, before, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨h0, h1⟩ := hx i
      obtain ⟨h2, h3⟩ := hx j
      have := hu.1
      rw [fract_turn (hx' i) (hx' j)]
      split_ifs <;> first | (norm_num; done) | (exfalso; grind)

/-- **The ballot lemma for the upper side.** One further point is at 0. -/
theorem ballot_high (k : ℕ) {κ r : ℝ} (hκ : 0 < κ) :
    (1 - κ/(k+1)) * (points (k+1)).real {x | Calm (k+1) κ r x} ≤ (points k).real
      {x | Calm k κ (3*r+1) x ∧ ∀ u ∈ Icc (0:ℝ) 1, κ*u ≤ 1 + (Nat.card {i // x i ≤ u} : ℝ)} := by
  classical
  have hk0 : (0:ℝ) < k+1 := by positivity
  rcases le_or_gt ((k:ℝ)+1) κ with hk | hk
  · refine (mul_nonpos_of_nonpos_of_nonneg ?_ measureReal_nonneg).trans measureReal_nonneg
    rw [sub_nonpos]; exact (one_le_div hk0).mpr hk
  set A := {x : Fin (k+1) → ℝ | Calm (k+1) κ r x}
  set B := {x : Fin k → ℝ | Calm k κ (3*r+1) x ∧
    ∀ u ∈ Icc (0:ℝ) 1, κ*u ≤ 1 + (Nat.card {i // x i ≤ u} : ℝ)}
  let B' := toMeasurable (points k) B
  have hB' : MeasurableSet B' := measurableSet_toMeasurable _ _
  let Ψ (j : Fin (k+1)) (x : Fin (k+1) → ℝ) : Fin k → ℝ :=
    fun i => Int.fract (x (j.succAbove i) - x j)
  have hΨ (j) := others_preserving k j
  let F (x : Fin (k+1) → ℝ) : ℝ≥0∞ := ∑ j, (Ψ j ⁻¹' B').indicator 1 x
  have hm (j) : Measurable ((Ψ j ⁻¹' B').indicator (1 : (Fin (k+1) → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator ((hΨ j).measurable hB')
  have h1 : ∫⁻ x, F x ∂points (k+1) = (k+1 : ℕ) * points k B := by
    rw [lintegral_finsetSum _ fun j _ => hm j]
    have e (j : Fin (k+1)) : ∫⁻ x, (Ψ j ⁻¹' B').indicator 1 x ∂points (k+1) = points k B := by
      rw [lintegral_indicator_one ((hΨ j).measurable hB')]
      exact ((hΨ j).measure_preimage hB'.nullMeasurableSet).trans (measure_toMeasurable _)
    simp [e]
  have h2 : points (k+1) A ≤ points (k+1) {x | ENNReal.ofReal (k+1-κ) ≤ F x} := by
    refine measure_mono_ae ?_
    filter_upwards [points_mem (k+1)] with x hx hA
    have h3 := high_card hx hκ
    have h4 : ((Finset.univ.filter fun j => HighFrom κ x (x j)).card : ℝ≥0∞) ≤ F x := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · have hmem : x ∈ Ψ j ⁻¹' B' := subset_toMeasurable _ B (others_mem hx hk hA h)
        rw [indicator_of_mem hmem]; rfl
      · exact zero_le
    refine le_trans ?_ h4
    rw [← ENNReal.ofReal_natCast]
    push_cast at h3
    exact ENNReal.ofReal_le_ofReal h3
  have hF : Measurable F := Finset.measurable_sum _ fun j _ => hm j
  have h3 := mul_meas_ge_le_lintegral₀ (μ := points (k+1)) hF.aemeasurable
    (ENNReal.ofReal (k+1-κ))
  have h4 := (mul_le_mul_right h2 _).trans (h3.trans_eq h1)
  have h5 := ENNReal.toReal_mono (by finiteness) h4
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h5
  push_cast [ENNReal.toReal_natCast] at h5
  rw [one_sub_div hk0.ne', div_mul_eq_mul_div, div_le_iff₀' hk0]
  exact h5

end OracleCount.CLT
